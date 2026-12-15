/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.ConfigTrack
import AutomatasProof.LBA.CountSpec
import AutomatasProof.Space.PassRun
import AutomatasProof.Space.Digits
import Mathlib.Basic.Finite.Sum

/-!
# Immerman–Szelepcsényi: context-sensitive languages are closed under complement

Given an NLBA `M`, we build a **pass program** that accepts exactly the words `M`
rejects. It runs the counting machine of `Counting.lean` on the graph of `M`'s
configurations:

* the vertices are all tracks `Fin (n + 2) → Γ × Option σ` (a configuration is the
  track `enc c`), numbered through a base-`B` reading of the track, `B = |Γ × Option σ|`;
* each work cell holds one digit (= one track cell) of each of the eight registers;
* each step of the counting machine is one pass: registers are kept, cleared, copied,
  incremented with carry, set to the start configuration, or guessed, and the tests
  ("largest value?", "different?", "edge?", "accepting?") are left-to-right folds.

Then `PassRun.accepts_iff` (passes ↔ closed-form steps), `specStep_iff` (closed-form
steps ↔ counting steps) and `Counting.accept_iff` (counting ↔ non-reachability) give
`csl_compl`.
-/

namespace Automata.Complement

open Automata.LBA
open Automata.LBA.Track
open Automata.Counting
open Automata.Space
open Automata.Space.PassRun

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ]

/-- The content of one track cell. -/
abbrev Cl (Γ σ : Type) : Type := Γ × Option σ

/-- The base: the number of different track cells. -/
abbrev Bs (Γ σ : Type) [Fintype Γ] [Fintype σ] : ℕ := Fintype.card (Cl Γ σ)

/-- Track cells as digits. -/
noncomputable abbrev eqv : Cl Γ σ ≃ Fin (Bs Γ σ) := Fintype.equivFin _

theorem two_le (M : NLBA α Γ σ) : 2 ≤ Bs Γ σ := by
  have h1 : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨M.lmark⟩
  have h2 : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨M.start⟩
  simp only [Bs, Cl, Fintype.card_prod, Fintype.card_option]
  nlinarith

/-- The digit `0`. -/
noncomputable def d0 (M : NLBA α Γ σ) : Cl Γ σ := eqv.symm ⟨0, by have := two_le M; omega⟩

/-- The digit `1`. -/
noncomputable def d1 (M : NLBA α Γ σ) : Cl Γ σ := eqv.symm ⟨1, by have := two_le M; omega⟩

/-- The largest vertex number (there are `B ^ (n + 2)` tracks). -/
def NN (Γ σ : Type) [Fintype Γ] [Fintype σ] (n : ℕ) : ℕ := Bs Γ σ ^ (n + 2) - 1

theorem hN (M : NLBA α Γ σ) (n : ℕ) : NN Γ σ n + 1 = Bs Γ σ ^ (n + 2) := by
  have := pow_pos (show 0 < Bs Γ σ by have := two_le M; omega) (n + 2)
  unfold NN
  omega

/-- **Numbering the tracks**: a track is read as a base-`B` number. -/
noncomputable def encE (M : NLBA α Γ σ) (n : ℕ) : (Fin (n + 2) → Cl Γ σ) ≃ Fin (NN Γ σ n + 1) :=
  (Equiv.arrowCongr (Equiv.refl _) eqv).trans (finFunctionFinEquiv.trans (finCongr (hN M n).symm))

variable (M : NLBA α Γ σ) {n : ℕ}

theorem val_encE (t : Fin (n + 2) → Cl Γ σ) :
    (encE M n t : ℕ) = Digits.val (fun i => eqv (t i)) := rfl

/-! ## Digits on track cells -/

/-- Is this the largest digit? -/
noncomputable def isMaxB (d : Cl Γ σ) : Bool := decide ((eqv d).val + 1 = Bs Γ σ)

/-- Add one to a digit. -/
noncomputable def bumpD (d : Cl Γ σ) : Cl Γ σ := eqv.symm (Digits.bump (eqv d))

/-- One step of the carry fold: does a carry reach the next cell? -/
noncomputable def carryStep (b : Bool) (d : Cl Γ σ) : Bool := b && isMaxB d

theorem scan_carry (t : Fin (n + 2) → Cl Γ σ) :
    ∀ k ≤ n + 2, (scan carryStep true t k = true ↔ Digits.CarryTo (fun i => eqv (t i)) k) := by
  intro k
  induction k with
  | zero => intro _; simp only [scan, true_iff]; exact Digits.carryTo_zero _
  | succ k ih =>
    intro hk
    have hkm : k < n + 2 := by omega
    rw [scan_succ _ _ _ hkm, carryStep, Bool.and_eq_true, ih (by omega),
      Digits.carryTo_succ _ hkm]
    simp [isMaxB, Digits.IsMax]

theorem encE_last (t : Fin (n + 2) → Cl Γ σ) :
    encE M n t = Fin.last _ ↔ Digits.CarryTo (fun i => eqv (t i)) (n + 2) := by
  rw [Digits.allMax_iff, Fin.ext_iff, val_encE, Fin.val_last]
  have := hN M n
  omega

open Classical in
theorem encE_inc (t t' : Fin (n + 2) → Cl Γ σ)
    (h : ∀ i, t' i = if Digits.CarryTo (fun i => eqv (t i)) i then bumpD (t i) else t i) :
    encE M n t' = encE M n t + 1 := by
  have ht : (fun i => eqv (t' i)) = Digits.incT (fun i => eqv (t i)) := by
    funext i
    rw [h i, Digits.incT]
    split_ifs <;> simp [bumpD]
  rw [Fin.ext_iff, val_encE, Fin.val_add, val_encE, Fin.val_one', Nat.add_mod_mod, ht,
    Digits.val_incT, hN M n]

theorem encE_zero : encE M n (fun _ => d0 M) = 0 := by
  rw [Fin.ext_iff, val_encE]
  simp [d0]

theorem encE_one : encE M n (fun i => if (i : ℕ) = 0 then d1 M else d0 M) = 1 := by
  have hB := two_le M
  have h4 : 4 ≤ Bs Γ σ ^ (n + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ Bs Γ σ ^ (n + 2) := Nat.pow_le_pow_left hB _
  rw [Fin.ext_iff, val_encE, Fin.val_one', hN M n, Nat.mod_eq_of_lt (by omega),
    Digits.val, finFunctionFinEquiv_apply, Finset.sum_eq_single (0 : Fin (n + 2))]
  · simp [d1]
  · intro i _ hi
    have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [this, d0]
  · simp

/-! ## The pass program -/

/-- The fold state of a pass. Every test runs in every pass; `finR` picks what it needs. -/
structure PS (Γ σ : Type) where
  /-- a carry reaches this cell, for each register -/
  cy : Reg → Bool
  /-- registers `r` and `r'` differed in some cell so far -/
  ne : Reg → Reg → Bool
  /-- the edge checker for `x → guess` -/
  e1 : EdSt Γ σ
  /-- the edge checker for `u → v` -/
  e2 : EdSt Γ σ
  /-- the acceptance checker for `u` -/
  ac : Fin 3 × Bool

omit [Fintype Γ] [Fintype σ] in
instance [Finite Γ] [Finite σ] : Finite (PS Γ σ) :=
  Finite.of_injective (fun p : PS Γ σ => (p.cy, p.ne, p.e1, p.e2, p.ac)) (by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl)

instance {Ctl Ch S : Type} [Finite Ctl] [Finite Ch] [Finite S] : Finite (Q Ctl Ch S) :=
  Finite.of_injective (fun q : Q Ctl Ch S => match q with
    | .bd c => (Sum.inl c : Ctl ⊕ (Ctl × Ch × S))
    | .md c ch s => Sum.inr (c, ch, s)) (by
    rintro (_ | ⟨_, _, _⟩) (_ | ⟨_, _, _⟩) h <;> simp_all)

open Classical in
/-- Do two cells differ? -/
noncomputable def neB (p : Cl Γ σ × Cl Γ σ) : Bool := !decide (p.1 = p.2)

/-- One cell of a pass: every fold takes one step. -/
noncomputable def psStep (s : PS Γ σ) (cell : Reg → Cl Γ σ) (g : Cl Γ σ) : PS Γ σ where
  cy r := carryStep (s.cy r) (cell r)
  ne r r' := anyStep neB (s.ne r r') (cell r, cell r')
  e1 := edStep M s.e1 (cell .x, g)
  e2 := edStep M s.e2 (cell .u, cell .v)
  ac := acStep M s.ac (cell .u)

/-- The fold state at the start of a pass. -/
def psInit : PS Γ σ := ⟨fun _ => true, fun _ _ => false, edInit, edInit, (0, false)⟩

/-- The test results read off the final fold state. -/
noncomputable def resP (s : PS Γ σ) : Res := ⟨s.cy, s.ne, edOk M s.e1, edOk M s.e2, acOk s.ac⟩

/-- The cell of the start configuration's track, from the input symbol. -/
def sDig : InSym α → Cl Γ σ
  | .lend => (M.lmark, some M.start)
  | .sym a => (M.embed a, none)
  | .rend => (M.rmark, none)

/-- The new digit of register `r` under an operation. -/
noncomputable def opCell (s : PS Γ σ) (x : InSym α) (cell : Reg → Cl Γ σ) (g : Cl Γ σ)
    (r : Reg) : Op → Cl Γ σ
  | .keep => cell r
  | .zero => d0 M
  | .inc => if s.cy r then bumpD (cell r) else cell r
  | .copy r' => cell r'
  | .init => sDig M x
  | .guess => g

/-- **The pass program** running the counting machine on `M`'s configuration graph. -/
noncomputable def prog : Prog α (Reg → Cl Γ σ) (PC × Bool) Bool (PS Γ σ) (Cl Γ σ) where
  init _ _ := psInit
  f c ch s x cell g :=
    (psStep M s cell g, fun r => opCell M s x cell g r (Counting.wr c.1 c.2 ch r))
  fin c ch s := finR c.1 c.2 ch (resP M s)
  start := (.head, false)
  accept := {c | c.1 = .acc}
  blank := fun _ => d0 M
  wl := fun r => if r = .c then d1 M else d0 M
  wr := fun _ => d0 M

/-! ## A pass in closed form -/

/-- The value of register `r` on a tape. -/
noncomputable def rho (T : Fin (n + 2) → Reg → Cl Γ σ) (r : Reg) : Fin (NN Γ σ n + 1) :=
  encE M n (fun i => T i r)

/-- The counting-machine state a control state and a tape stand for. -/
noncomputable def absS (a : (PC × Bool) × (Fin (n + 2) → Reg → Cl Γ σ)) : St (NN Γ σ n) :=
  ⟨a.1.1, a.1.2, rho M a.2 .k, rho M a.2 .c, rho M a.2 .c2, rho M a.2 .v, rho M a.2 .u,
    rho M a.2 .m, rho M a.2 .x, rho M a.2 .j⟩

theorem absS_reg (a : (PC × Bool) × (Fin (n + 2) → Reg → Cl Γ σ)) (r : Reg) :
    (absS M a).reg r = rho M a.2 r := by
  cases r <;> rfl

/-- The configuration graph, on vertex numbers. -/
noncomputable def EE (n : ℕ) (i j : Fin (NN Γ σ n + 1)) : Prop :=
  EdgeT M ((encE M n).symm i) ((encE M n).symm j)

/-- Accepting vertices. -/
noncomputable def AccV (n : ℕ) (i : Fin (NN Γ σ n + 1)) : Prop := AccT M ((encE M n).symm i)

/-- The start vertex. -/
noncomputable def sV (w : List α) : Fin (NN Γ σ w.length + 1) :=
  encE M w.length (enc (M.init w))

variable (w : List α) (c : PC × Bool) (ch : Bool) (T : Fin (w.length + 2) → Reg → Cl Γ σ)
  (g : Fin (w.length + 2) → Cl Γ σ)

theorem stAt_eq (i : ℕ) : (prog M).stAt w c ch T g i =
    scan (fun s (y : InSym α × (Reg → Cl Γ σ) × Cl Γ σ) => psStep M s y.2.1 y.2.2) psInit
      (fun i => (inputAt w i, T i, g i)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases hi : i < w.length + 2
    · rw [Prog.stAt_succ hi, scan_succ _ _ _ hi, ← ih]
      rfl
    · simp only [Prog.stAt, scan, hi, dite_false]
      exact ih

theorem stAt_cy (r : Reg) (i : ℕ) (hi : i ≤ w.length + 2) :
    ((prog M).stAt w c ch T g i).cy r = true ↔ Digits.CarryTo (fun j => eqv (T j r)) i := by
  have h := scan_proj (fun s (y : InSym α × (Reg → Cl Γ σ) × Cl Γ σ) => psStep M s y.2.1 y.2.2)
    carryStep (fun s => s.cy r) (fun y => y.2.1 r) (fun _ _ => rfl) psInit
    (fun i => (inputAt w i, T i, g i)) i
  simp only at h
  rw [stAt_eq, h]
  exact scan_carry (fun j => T j r) i hi

theorem res_ne (r r' : Reg) :
    ((prog M).stAt w c ch T g (w.length + 2)).ne r r' = true ↔
      (fun j => T j r) ≠ (fun j => T j r') := by
  have h := scan_proj (fun s (y : InSym α × (Reg → Cl Γ σ) × Cl Γ σ) => psStep M s y.2.1 y.2.2)
    (anyStep neB) (fun s => s.ne r r') (fun y => (y.2.1 r, y.2.1 r')) (fun _ _ => rfl) psInit
    (fun i => (inputAt w i, T i, g i)) (w.length + 2)
  simp only at h
  rw [stAt_eq, h]
  simp only [psInit]
  rw [scan_any _ _ _ le_rfl]
  simp [neB, funext_iff]

theorem res_e1 :
    edOk M ((prog M).stAt w c ch T g (w.length + 2)).e1 = true ↔
      EdgeT M (fun j => T j .x) g := by
  have h := scan_proj (fun s (y : InSym α × (Reg → Cl Γ σ) × Cl Γ σ) => psStep M s y.2.1 y.2.2)
    (edStep M) (fun s => s.e1) (fun y => (y.2.1 .x, y.2.2)) (fun _ _ => rfl) psInit
    (fun i => (inputAt w i, T i, g i)) (w.length + 2)
  simp only at h
  rw [stAt_eq, h]
  exact scan_ed M _ _

theorem res_e2 :
    edOk M ((prog M).stAt w c ch T g (w.length + 2)).e2 = true ↔
      EdgeT M (fun j => T j .u) (fun j => T j .v) := by
  have h := scan_proj (fun s (y : InSym α × (Reg → Cl Γ σ) × Cl Γ σ) => psStep M s y.2.1 y.2.2)
    (edStep M) (fun s => s.e2) (fun y => (y.2.1 .u, y.2.1 .v)) (fun _ _ => rfl) psInit
    (fun i => (inputAt w i, T i, g i)) (w.length + 2)
  simp only at h
  rw [stAt_eq, h]
  exact scan_ed M _ _

theorem res_ac :
    acOk ((prog M).stAt w c ch T g (w.length + 2)).ac = true ↔ AccT M (fun j => T j .u) := by
  have h := scan_proj (fun s (y : InSym α × (Reg → Cl Γ σ) × Cl Γ σ) => psStep M s y.2.1 y.2.2)
    (acStep M) (fun s => s.ac) (fun y => y.2.1 .u) (fun _ _ => rfl) psInit
    (fun i => (inputAt w i, T i, g i)) (w.length + 2)
  simp only at h
  rw [stAt_eq, h]
  exact scan_ac M _

/-- **The tests of a pass are the counting machine's tests.** -/
theorem result_eq : (prog M).result w c ch T g =
    finR c.1 c.2 ch (resOf (EE M _) (AccV M _) (absS M (c, T)) (encE M _ g)) := by
  change finR c.1 c.2 ch (resP M ((prog M).stAt w c ch T g (w.length + 2))) = _
  congr 1
  unfold resP resOf
  congr 1
  · funext r
    rw [Bool.eq_iff_iff, stAt_cy M w c ch T g r _ le_rfl, decide_eq_true_eq, absS_reg, rho,
      encE_last]
  · funext r r'
    rw [Bool.eq_iff_iff, res_ne, decide_eq_true_eq, absS_reg, absS_reg, rho, rho,
      (encE M _).injective.ne_iff]
  · classical
    rw [Bool.eq_iff_iff, res_e1, decide_eq_true_eq]
    simp only [EE, absS, rho, Equiv.symm_apply_apply]
  · classical
    rw [Bool.eq_iff_iff, res_e2, decide_eq_true_eq]
    simp only [EE, absS, rho, Equiv.symm_apply_apply]
  · classical
    rw [Bool.eq_iff_iff, res_ac, decide_eq_true_eq]
    simp only [AccV, absS, rho, Equiv.symm_apply_apply]

omit [Fintype Γ] [Fintype σ] in
theorem sDig_eq (i : Fin (w.length + 2)) : sDig M (inputAt w i) = enc (M.init w) i := by
  simp only [enc, NLBA.init, NLBA.initTape, inputAt]
  by_cases h0 : (i : ℕ) = 0
  · have : i = 0 := Fin.ext h0
    simp [this, sDig]
  · have : i ≠ 0 := fun h => h0 (by simp [h])
    simp only [h0, this, ↓reduceIte]
    split_ifs <;> rfl

/-- **The registers after a pass.** -/
theorem rho_out (r : Reg) :
    rho M ((prog M).out w c ch T g) r =
      newVal (sV M w) (absS M (c, T)) (encE M _ g) r (Counting.wr c.1 c.2 ch r) := by
  generalize hop : Counting.wr c.1 c.2 ch r = op
  have hout : ∀ i, (prog M).out w c ch T g i r =
      opCell M ((prog M).stAt w c ch T g i) (inputAt w i) (T i) (g i) r op := by
    intro i; rw [← hop]; rfl
  simp only [rho, hout]
  cases op with
  | keep => rw [newVal, absS_reg]; rfl
  | zero => exact encE_zero M
  | inc =>
    rw [newVal, absS_reg, rho]
    apply encE_inc
    intro i
    simp only [opCell]
    by_cases hc : Digits.CarryTo (fun j => eqv (T j r)) i
    · simp only [(stAt_cy M w c ch T g r i (by omega)).mpr hc, hc, ↓reduceIte]
    · have : ¬ ((prog M).stAt w c ch T g i).cy r = true :=
        fun h => hc ((stAt_cy M w c ch T g r i (by omega)).mp h)
      simp only [this, hc, ↓reduceIte, Bool.false_eq_true]
  | copy r' => rw [newVal, absS_reg]; rfl
  | init =>
    rw [newVal, sV]
    congr 1
    funext i
    exact sDig_eq M w i
  | guess => rfl

/-! ## Passes are counting steps -/

/-- Writing a counting state on a tape. -/
noncomputable def unabs (st : St (NN Γ σ n)) : (PC × Bool) × (Fin (n + 2) → Reg → Cl Γ σ) :=
  ((st.pc, st.b), fun i r => (encE M n).symm (st.reg r) i)

theorem absS_unabs (st : St (NN Γ σ n)) : absS M (unabs M st) = st := by
  refine St.ext_reg rfl rfl fun r => ?_
  rw [absS_reg]
  simp [rho, unabs]

theorem unabs_absS (a : (PC × Bool) × (Fin (n + 2) → Reg → Cl Γ σ)) : unabs M (absS M a) = a := by
  obtain ⟨⟨pc, b⟩, T⟩ := a
  refine Prod.ext (Prod.ext rfl rfl) ?_
  funext i r
  change (encE M n).symm ((absS M ((pc, b), T)).reg r) i = T i r
  rw [absS_reg]
  simp [rho]

/-- **One pass is one step of the counting machine.** -/
theorem macro_iff (a b : (PC × Bool) × (Fin (w.length + 2) → Reg → Cl Γ σ)) :
    (prog M).Macro w a b ↔ Step (EE M _) (sV M w) (AccV M _) (absS M a) (absS M b) := by
  rw [← specStep_iff]
  obtain ⟨c, T⟩ := a
  obtain ⟨c', T'⟩ := b
  have hout : ∀ ch g, T' = (prog M).out w c ch T g ↔
      ∀ r, (absS M (c', T')).reg r =
        newVal (sV M w) (absS M (c, T)) (encE M _ g) r (Counting.wr c.1 c.2 ch r) := by
    intro ch g
    simp only [absS_reg, ← rho_out]
    constructor
    · rintro rfl r
      rfl
    · intro h
      funext i r
      have := congrArg (fun t => (encE M _).symm t i) (h r)
      simpa [rho] using this
  constructor
  · rintro ⟨ch, g, hr, hT⟩
    refine ⟨ch, encE M _ g, ?_, (hout ch g).mp hT⟩
    rw [result_eq] at hr
    exact hr
  · rintro ⟨ch, x', hr, hT⟩
    refine ⟨ch, (encE M _).symm x', ?_, (hout ch _).mpr ?_⟩
    · rw [result_eq, Equiv.apply_symm_apply]
      exact hr
    · rwa [Equiv.apply_symm_apply]

/-- The initial tape stands for the counting machine's initial state. -/
theorem absS_init : absS M ((prog M).start, (prog M).toPM.initTape w) = Counting.init := by
  have hz : ∀ r, r ≠ .c → (fun i => (prog M).toPM.initTape w i r) = fun _ => d0 M := by
    intro r hr
    funext i
    simp only [PM.initTape, prog, Prog.toPM]
    split_ifs <;> simp [hr]
  have hc : (fun i => (prog M).toPM.initTape w i .c) =
      fun i : Fin (w.length + 2) => if (i : ℕ) = 0 then d1 M else d0 M := by
    funext i
    simp only [PM.initTape, prog, Prog.toPM]
    split_ifs <;> simp_all
  refine St.ext_reg rfl rfl fun r => ?_
  rw [absS_reg]
  cases r with
  | c => simp only [rho, hc]; exact encE_one M
  | _ => simp only [rho]; rw [hz _ (by decide)]; exact encE_zero M

/-- **Runs of the pass program are runs of the counting machine.** -/
theorem reach_iff (a : (PC × Bool) × (Fin (w.length + 2) → Reg → Cl Γ σ)) :
    Relation.ReflTransGen ((prog M).Macro w) ((prog M).start, (prog M).toPM.initTape w) a ↔
      Reach (EE M _) (sV M w) (AccV M _) Counting.init (absS M a) := by
  constructor
  · intro h
    induction h with
    | refl => rw [absS_init]
    | tail _ hm ih => exact ih.tail ((macro_iff M w _ _).mp hm)
  · intro h
    suffices key : ∀ st, Reach (EE M _) (sV M w) (AccV M _) Counting.init st →
        Relation.ReflTransGen ((prog M).Macro w) ((prog M).start, (prog M).toPM.initTape w)
          (unabs M st) by
      simpa [unabs_absS] using key _ h
    intro st hst
    induction hst with
    | refl => rw [← absS_init M w, unabs_absS]
    | tail _ hs ih =>
      refine ih.tail ((macro_iff M w _ _).mpr ?_)
      rwa [absS_unabs, absS_unabs]

theorem prog_accepts : w ∈ (prog M).toPM.Accepts ↔
    ∃ st, Reach (EE M _) (sV M w) (AccV M _) Counting.init st ∧ st.pc = .acc := by
  rw [Prog.accepts_iff]
  constructor
  · rintro ⟨c, T, h, hc⟩
    exact ⟨_, (reach_iff M w _).mp h, hc⟩
  · rintro ⟨st, h, hpc⟩
    refine ⟨(unabs M st).1, (unabs M st).2, ?_, hpc⟩
    rw [reach_iff, absS_unabs]
    exact h

/-! ## The configuration graph -/

/-- The vertices reachable from the start vertex are exactly the reachable configurations. -/
theorem reach_graph (z : Fin (NN Γ σ w.length + 1)) :
    Relation.ReflTransGen (EE M w.length) (sV M w) z ↔
      ∃ cfg, z = encE M _ (enc cfg) ∧ Relation.ReflTransGen M.Next (M.init w) cfg := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨M.init w, rfl, .refl⟩
    | tail _ hyz ih =>
      obtain ⟨cfg, rfl, hr⟩ := ih
      obtain ⟨c1, c2, h1, h2, hn⟩ := hyz
      rw [Equiv.symm_apply_apply] at h1
      obtain rfl := enc_injective h1
      exact ⟨c2, by rw [← h2, Equiv.apply_symm_apply], hr.tail hn⟩
  · rintro ⟨cfg, rfl, h⟩
    induction h with
    | refl => rfl
    | tail _ hn ih =>
      refine ih.tail ⟨_, _, ?_, ?_, hn⟩ <;> rw [Equiv.symm_apply_apply]

theorem not_reach_blank :
    ¬ Relation.ReflTransGen (EE M w.length) (sV M w) (encE M _ (fun _ => (M.lmark, none))) := by
  rw [reach_graph]
  rintro ⟨cfg, h, -⟩
  have h' := congrFun ((encE M _).injective h) cfg.2.1
  simp [enc] at h'

/-- **The pass program accepts exactly the words `M` rejects.** -/
theorem accepts_prog : (prog M).toPM.Accepts = (M.accepts)ᶜ := by
  ext w
  rw [prog_accepts, accept_iff ⟨_, not_reach_blank M w⟩]
  change _ ↔ ¬ ∃ c, Relation.ReflTransGen M.Next (M.init w) c ∧ c.1 ∈ M.accept
  constructor
  · rintro h ⟨cfg, hr, hacc⟩
    exact h _ ((reach_graph M w _).mpr ⟨cfg, rfl, hr⟩)
      ⟨cfg, by rw [Equiv.symm_apply_apply], hacc⟩
  · intro h z hz hacc
    obtain ⟨cfg, rfl, hr⟩ := (reach_graph M w _).mp hz
    obtain ⟨c, hc, hacc⟩ := hacc
    rw [Equiv.symm_apply_apply] at hc
    obtain rfl := enc_injective hc
    exact h ⟨cfg, hr, hacc⟩

end Automata.Complement

namespace Automata.LBA

/-- **Immerman–Szelepcsényi (1987/88) for linear space: context-sensitive languages
are closed under complement.** Equivalently, `NSPACE(n) = co-NSPACE(n)`. -/
theorem csl_compl {α : Type} {L : Set (List α)} (h : L ∈ CSL α) : Lᶜ ∈ CSL α := by
  obtain ⟨Γ, σ, hΓ, hσ, M, rfl⟩ := h
  rw [← Complement.accepts_prog M]
  exact Space.PM.accepts_mem_csl _

end Automata.LBA
