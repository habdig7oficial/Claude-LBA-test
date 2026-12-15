/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.Savitch.Enc
import AutomatasProof.Space.Digits

/-!
# Savitch as a machine, part 2: the block program

Savitch's recursion `R₀(a,b) = (a = b ∨ a ⟶ b)`, `Rₗ₊₁(a,b) = ∃ m, Rₗ(a,m) ∧ Rₗ(m,b)` is run
with an explicit **stack of frames**, one frame per block. A frame holds, cell by cell:

* `A`, `B` – the two configurations `a`, `b` of the call `Rₗ(a, b)`;
* `Md` – the current midpoint `m`, a number in base `|Cel|` (one digit per cell);
* `ph` – which half is being checked (`false`: `Rₗ₋₁(a,m)`, `true`: `Rₗ₋₁(m,b)`);
* `rt` – is this the root frame?
* `lv` – the level `ℓ`, in unary: `ℓ` is the sum of the digits `lv` over the block.

The root frame (block `0`) enumerates the target configurations `t` with an accepting state
and calls `R_{L-1}(init, t)`.

## Instructions

```
init      write init into A, t := 0                          → rootTry
rootTry   accepting state in t?            yes → call, no → rootNext
rootNext  t := t + 1                       overflow → rej, else → rootTry
call      copy (A,Md) or (Md,B) into the next frame, level - 1  → callR
callR     move right                                          → enter
enter     level = 0?                       yes → base, no → setup
setup     m := 0, ph := false                                 → call
base      r := (A = B ∨ A ⟶ B)                                → up r
up r      move left                                           → ret r
ret r     root:   r → acc, else rootNext
          ph = 0: r → setR, else next
          ph = 1: r → up true, else next
setR      ph := true                                          → call
next      m := m + 1, ph := false          overflow → up false, else → call
```
-/

namespace Automata.Space.SavitchTM

open Automata.LBA (Dir move)
open Automata.Space.BlockProg
open Automata.Space.Digits

variable {α Γ σ : Type}

/-! ## Cells and transducer states -/

/-- The content of one work cell of the Savitch machine. -/
structure Cw (Γ σ : Type) (K : ℕ) where
  A : Cel Γ σ
  B : Cel Γ σ
  Md : Cel Γ σ
  ph : Bool
  rt : Bool
  lv : Fin (K + 1)
  deriving Fintype

/-- The state of a transducer: two flags, a set of guessed moves still alive, and the
previous pair of cells. -/
structure TS (Γ σ : Type) where
  b1 : Bool
  b2 : Bool
  al : Mv Γ σ → Bool
  pv : Option (Cel Γ σ × Cel Γ σ)

open Classical in
noncomputable instance [Fintype Γ] [Fintype σ] : Fintype (TS Γ σ) :=
  Fintype.ofEquiv (Bool × Bool × (Mv Γ σ → Bool) × Option (Cel Γ σ × Cel Γ σ))
    { toFun := fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩
      invFun := fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- The instructions. -/
inductive SI where
  | init
  | rootTry
  | rootNext
  | call
  | callR
  | enter
  | setup
  | base
  | up (r : Bool)
  | ret (r : Bool)
  | setR
  | next
  | acc
  | rej
  deriving Fintype, DecidableEq

/-! ## Digits -/

section Digit

variable [Fintype Γ] [Fintype σ]

/-- Cells as digits. -/
noncomputable def eC : Cel Γ σ ≃ Fin (Fintype.card (Cel Γ σ)) := Fintype.equivFin _

/-- A cell of `M`'s kind, to show that there are cells. -/
def c0 (M : NTM α Γ σ) : Cel Γ σ := ⟨M.blank, true, true, M.start⟩

theorem card_pos (M : NTM α Γ σ) : 0 < Fintype.card (Cel Γ σ) :=
  Fintype.card_pos_iff.2 ⟨c0 M⟩

/-- The digit `0`. -/
noncomputable def zeroC (M : NTM α Γ σ) : Cel Γ σ := eC.symm ⟨0, card_pos M⟩

/-- Add one to a digit. -/
noncomputable def incC (x : Cel Γ σ) : Cel Γ σ := eC.symm (bump (eC x))

/-- Is this the largest digit? -/
noncomputable def isMaxC (x : Cel Γ σ) : Bool := decide ((eC x).val + 1 = Fintype.card (Cel Γ σ))

end Digit

/-! ## The program -/

section Program

variable [Fintype Γ] [Fintype σ] (M : NTM α Γ σ) (K : ℕ)

/-- The default cell. -/
def dfltW : Cw Γ σ K := ⟨c0 M, c0 M, c0 M, false, false, 0⟩

/-- Initial transducer state; `b1 = true` (a carry, "no nonzero level digit yet", "equal so
far"); all guesses alive; no previous cell. -/
def ts1 : TS Γ σ := ⟨true, false, fun _ => true, none⟩

/-- The work-tape symbol of the initial configuration, by input symbol. -/
def initG (z : InSym α) : Γ := if z.isLend then M.wl else if z.isRend then M.wr else M.blank

/-- `init`: the initial configuration into `A`, `t := 0`, root flags, top level. -/
noncomputable def initD (s : TS Γ σ) (z : InSym α) (x : Cw Γ σ K) : TS Γ σ × Cw Γ σ K :=
  (s, { x with
    A := ⟨initG M z, true, true, M.start⟩
    Md := zeroC M
    rt := true
    ph := false
    lv := Fin.last K })

open Classical in
/-- `rootTry`: read the state of `t` (in cell `0`). -/
noncomputable def tryD (s : TS Γ σ) (z : InSym α) (x : Cw Γ σ K) : TS Γ σ × Cw Γ σ K :=
  (if z.isLend then { s with b1 := decide (x.Md.st ∈ M.accept) } else s, x)

/-- Increment the midpoint (with carry `b1`); `clr` also resets `ph`. -/
noncomputable def incD (clr : Bool) (s : TS Γ σ) (_ : InSym α) (x : Cw Γ σ K) :
    TS Γ σ × Cw Γ σ K :=
  ({ s with b1 := s.b1 && isMaxC x.Md },
    { x with Md := if s.b1 then incC x.Md else x.Md, ph := if clr then false else x.ph })

/-- Decrement a level digit. -/
def decL (l : Fin (K + 1)) : Fin (K + 1) := ⟨l.val - 1, by omega⟩

/-- `call`: pass the arguments to the next frame and decrement the level. -/
def callD (s : TS Γ σ) (x y : Cw Γ σ K) : TS Γ σ × Cw Γ σ K × Cw Γ σ K :=
  ({ s with b1 := s.b1 && decide (x.lv.val = 0) }, x,
    { y with
      A := if x.ph then x.Md else x.A
      B := if x.ph then x.B else x.Md
      rt := false
      lv := if s.b1 && decide (x.lv.val ≠ 0) then decL K x.lv else x.lv })

/-- `enter`: is the level `0`? -/
def enterD (s : TS Γ σ) (_ : InSym α) (x : Cw Γ σ K) : TS Γ σ × Cw Γ σ K :=
  ({ s with b1 := s.b1 && decide (x.lv.val = 0) }, x)

/-- `setup`: `m := 0`, first half. -/
noncomputable def setupD (s : TS Γ σ) (_ : InSym α) (x : Cw Γ σ K) : TS Γ σ × Cw Γ σ K :=
  (s, { x with Md := zeroC M, ph := false })

open Classical in
/-- `base`: check `A = B` and run the local step check for every guessed move. -/
noncomputable def baseD (s : TS Γ σ) (z : InSym α) (x : Cw Γ σ K) : TS Γ σ × Cw Γ σ K :=
  ({ b1 := s.b1 && decide (x.A = x.B), b2 := s.b2,
     al := fun π => s.al π && decide (loc M π z s.pv x.A x.B), pv := some (x.A, x.B) }, x)

/-- `ret`: read the flags of the frame. -/
def retD (s : TS Γ σ) (_ : InSym α) (x : Cw Γ σ K) : TS Γ σ × Cw Γ σ K :=
  ({ s with b1 := x.rt, b2 := x.ph }, x)

/-- `setR`: second half. -/
def setRD (s : TS Γ σ) (_ : InSym α) (x : Cw Γ σ K) : TS Γ σ × Cw Γ σ K :=
  (s, { x with ph := true })

/-- Where `ret r` goes. -/
def retK (r rt ph : Bool) : SI :=
  if rt then (if r then .acc else .rootNext)
  else if ph then (if r then .up true else .next) else (if r then .setR else .next)

open Classical in
/-- **The Savitch block program.** -/
noncomputable def prog : SI → Kind α (Cw Γ σ K) (TS Γ σ) SI
  | .init => .pass (ts1 (Γ := Γ) (σ := σ)) (initD M K) fun _ => .rootTry
  | .rootTry => .pass ts1 (tryD M K) fun s => if s.b1 then .call else .rootNext
  | .rootNext => .pass ts1 (incD K false) fun s => if s.b1 then .rej else .rootTry
  | .call => .copy ts1 (callD K) fun _ => .callR
  | .callR => .right .enter
  | .enter => .pass ts1 (enterD K) fun s => if s.b1 then .base else .setup
  | .setup => .pass ts1 (setupD M K) fun _ => .call
  | .base => .pass ts1 (baseD M K) fun s => .up (s.b1 || decide (∃ π, s.al π = true))
  | .up r => .left (.ret r)
  | .ret r => .pass ts1 (retD K) fun s => retK r s.b1 s.b2
  | .setR => .pass ts1 (setRD K) fun _ => .call
  | .next => .pass ts1 (incD K true) fun s => if s.b1 then .up false else .call
  | .acc => .stop
  | .rej => .stop

end Program

/-! ## Passes in closed form -/

section Closed

variable {TS' Cw' : Type}

theorem sc1_const {δ : TS' → InSym α → Cw' → TS' × Cw'} {s0 : TS'} {z : ℕ → InSym α}
    {b : ℕ → Cw'} (h : ∀ s z x, (δ s z x).1 = s) (k : ℕ) : sc1 δ s0 z b k = s0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sc1, h, ih]

theorem o1_ro {δ : TS' → InSym α → Cw' → TS' × Cw'} {s0 : TS'} {z : ℕ → InSym α}
    {b : ℕ → Cw'} (h : ∀ s z x, (δ s z x).2 = x) (i : ℕ) : o1 δ s0 z b i = b i := h _ _ _

theorem mix_ro {o b : ℕ → Cw'} (h : ∀ i, o i = b i) (k : ℕ) : mix o b k = b := by
  funext i; simp [mix, h]

theorem mix_lt {o b : ℕ → Cw'} {k i : ℕ} (h : i < k) : mix o b k i = o i := by
  simp [mix, h]

end Closed

/-- One step of a pass instruction. -/
theorem hr_pass {Cw' TS' Ins' : Type} {P : Ins' → Kind α Cw' TS' Ins'} {w : List α} {S : ℕ}
    {I : Ins'} {s0 : TS'} {δ : TS' → InSym α → Cw' → TS' × Cw'} {kk : TS' → Ins'} {j : ℕ}
    {F : ℕ → ℕ → Cw'} (hP : P I = .pass s0 δ kk) (hj : j < nb w.length S) :
    HR P w S ⟨I, j, F⟩ ⟨kk (sc1 δ s0 (zN w) (F j) (w.length + 2)), j,
      Function.update F j (mix (o1 δ s0 (zN w) (F j)) (F j) (w.length + 2))⟩ := by
  simp [HR, hstep, hP, hj]

/-- One step of a read-only pass: the blocks do not change. -/
theorem hr_ro {Cw' TS' Ins' : Type} {P : Ins' → Kind α Cw' TS' Ins'} {w : List α} {S : ℕ}
    {I : Ins'} {s0 : TS'} {δ : TS' → InSym α → Cw' → TS' × Cw'} {kk : TS' → Ins'} {j : ℕ}
    {F : ℕ → ℕ → Cw'} (hP : P I = .pass s0 δ kk) (hj : j < nb w.length S)
    (hro : ∀ s z x, (δ s z x).2 = x) :
    HR P w S ⟨I, j, F⟩ ⟨kk (sc1 δ s0 (zN w) (F j) (w.length + 2)), j, F⟩ := by
  have h := hr_pass (F := F) hP hj
  rwa [mix_ro (fun i => o1_ro hro i), Function.update_eq_self] at h

/-- One step of a copy instruction. -/
theorem hr_copy {Cw' TS' Ins' : Type} {P : Ins' → Kind α Cw' TS' Ins'} {w : List α} {S : ℕ}
    {I : Ins'} {s0 : TS'} {δ : TS' → Cw' → Cw' → TS' × Cw' × Cw'} {kk : TS' → Ins'} {j : ℕ}
    {F : ℕ → ℕ → Cw'} (hP : P I = .copy s0 δ kk) (hj : j + 1 < nb w.length S) :
    HR P w S ⟨I, j, F⟩ ⟨kk (sc2 δ s0 (F j) (F (j + 1)) (w.length + 2)), j,
      Function.update (Function.update F j
          (mix (oA δ s0 (F j) (F (j + 1))) (F j) (w.length + 2))) (j + 1)
          (mix (oB δ s0 (F j) (F (j + 1))) (F (j + 1)) (w.length + 2))⟩ := by
  simp [HR, hstep, hP, hj]

theorem hr_right {Cw' TS' Ins' : Type} {P : Ins' → Kind α Cw' TS' Ins'} {w : List α} {S : ℕ}
    {I J : Ins'} {j : ℕ} {F : ℕ → ℕ → Cw'} (hP : P I = .right J) (hj : j + 1 < nb w.length S) :
    HR P w S ⟨I, j, F⟩ ⟨J, j + 1, F⟩ := by
  simp [HR, hstep, hP, hj]

theorem hr_left {Cw' TS' Ins' : Type} {P : Ins' → Kind α Cw' TS' Ins'} {w : List α} {S : ℕ}
    {I J : Ins'} {j : ℕ} {F : ℕ → ℕ → Cw'} (hP : P I = .left J) (hj1 : 1 ≤ j)
    (hj : j < nb w.length S) :
    HR P w S ⟨I, j, F⟩ ⟨J, j - 1, F⟩ := by
  simp [HR, hstep, hP, hj, hj1]

/-! ## What each pass computes -/

section Effects

variable [Fintype Γ] [Fintype σ] (M : NTM α Γ σ) (K : ℕ) (w : List α)

/-- The tracks of a frame, as vertices of the Savitch graph. -/
def vA (b : ℕ → Cw Γ σ K) : V Γ σ w.length := fun i => (b i).A
def vB (b : ℕ → Cw Γ σ K) : V Γ σ w.length := fun i => (b i).B
def vM (b : ℕ → Cw Γ σ K) : V Γ σ w.length := fun i => (b i).Md

/-- The level of a frame: the sum of its level digits. -/
def lvs (b : ℕ → Cw Γ σ K) : ℕ := ∑ i ∈ Finset.range (w.length + 2), (b i).lv.val

/-- A vertex as digits. -/
noncomputable def dgV (m : V Γ σ w.length) : Fin (w.length + 2) → Fin (Fintype.card (Cel Γ σ)) :=
  fun i => eC (m i)

/-- The number of a vertex. -/
noncomputable def idx (m : V Γ σ w.length) : ℕ := Digits.val (dgV w m)

variable {M K w}

theorem incD_fst (clr : Bool) (b : ℕ → Cw Γ σ K) (k : ℕ) (hk : k ≤ w.length + 2) :
    (sc1 (incD K clr) ts1 (zN w) b k).b1 = true ↔ CarryTo (dgV w (vM K w b)) k := by
  induction k with
  | zero => simp [sc1, ts1, carryTo_zero]
  | succ k ih =>
    simp only [sc1, incD, Bool.and_eq_true, ih (by omega)]
    rw [carryTo_succ _ (show k < w.length + 2 by omega)]
    simp [isMaxC, Digits.IsMax, dgV, vM]

omit [Fintype Γ] [Fintype σ] in
theorem lvs_congr {b b' : ℕ → Cw Γ σ K} (h : ∀ i < w.length + 2, (b' i).lv = (b i).lv) :
    lvs K w b' = lvs K w b :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

theorem idx_zero {m : V Γ σ w.length} (h : ∀ i, m i = zeroC M) : idx w m = 0 := by
  have : dgV w m = fun _ => ⟨0, card_pos M⟩ := by
    funext i; simp [dgV, h, zeroC]
  simp only [idx, this]
  exact val_zero (card_pos M)

/-- **`init`.** -/
theorem init_eff (b : ℕ → Cw Γ σ K) :
    let b' := mix (o1 (initD M K) ts1 (zN w) b) b (w.length + 2)
    (∀ i < w.length + 2, (b' i).A = enc (M.init w w.length) i) ∧ idx w (vM K w b') = 0 ∧
    (∀ i < w.length + 2, (b' i).rt = true ∧ (b' i).ph = false) ∧
    lvs K w b' = (w.length + 2) * K := by
  intro b'
  have hb : ∀ i < w.length + 2, b' i = (initD M K ts1 (zN w i) (b i)).2 := fun i hi => by
    simp only [b', mix_lt hi, o1, sc1_const (δ := initD M K) (fun _ _ _ => rfl)]
  refine ⟨fun i hi => ?_, idx_zero (M := M) fun i => ?_, fun i hi => ?_, ?_⟩
  · rw [hb i hi]
    simp only [initD, enc, NTM.init, NTM.workInit, initG]
    have hl := zN_isLend w (show i ≤ w.length + 1 by omega)
    have hr := zN_isRend w (show i ≤ w.length + 1 by omega)
    rw [fn_val _ _ (by omega)]
    congr 1
    split_ifs <;> simp_all
  · simp only [vM]; rw [hb i i.isLt]; rfl
  · rw [hb i hi]; exact ⟨rfl, rfl⟩
  · rw [show (w.length + 2) * K = ∑ i ∈ Finset.range (w.length + 2), (Fin.last K).val by simp]
    exact Finset.sum_congr rfl fun i hi => by rw [hb i (Finset.mem_range.1 hi)]; rfl

omit [Fintype Γ] [Fintype σ] in
/-- **`rootTry`** reads the state of the target. -/
theorem try_b1 (b : ℕ → Cw Γ σ K) :
    (sc1 (tryD M K) ts1 (zN w) b (w.length + 2)).b1 = true ↔ (b 0).Md.st ∈ M.accept := by
  have key : ∀ k, 1 ≤ k → k ≤ w.length + 2 →
      ((sc1 (tryD M K) ts1 (zN w) b k).b1 = true ↔ (b 0).Md.st ∈ M.accept) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      by_cases hk0 : k = 0
      · subst hk0
        have hl : (zN w 0).isLend = true := (zN_isLend w (by omega)).2 rfl
        simp [sc1, tryD, hl, ts1]
      · have hl : (zN w k).isLend = false := zN_lend_f w (by omega) hk0
        simp only [sc1, tryD, hl, Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega) (by omega)
  exact key _ (by omega) le_rfl

/-- **`rootNext`/`next`: increment the midpoint.** -/
theorem inc_eff (clr : Bool) (b : ℕ → Cw Γ σ K) :
    let b' := mix (o1 (incD K clr) ts1 (zN w) b) b (w.length + 2)
    vA K w b' = vA K w b ∧ vB K w b' = vB K w b ∧ lvs K w b' = lvs K w b ∧
    (∀ i < w.length + 2, (b' i).rt = (b i).rt) ∧
    (∀ i < w.length + 2, (b' i).ph = if clr then false else (b i).ph) ∧
    idx w (vM K w b') = (idx w (vM K w b) + 1) % Fintype.card (Cel Γ σ) ^ (w.length + 2) ∧
    ((sc1 (incD K clr) ts1 (zN w) b (w.length + 2)).b1 = true ↔
      idx w (vM K w b) + 1 = Fintype.card (Cel Γ σ) ^ (w.length + 2)) := by
  intro b'
  have hb : ∀ i < w.length + 2, b' i = (incD K clr (sc1 (incD K clr) ts1 (zN w) b i)
      (zN w i) (b i)).2 := fun i hi => by simp only [b', mix_lt hi, o1]
  refine ⟨funext fun i => ?_, funext fun i => ?_, lvs_congr fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, ?_, ?_⟩
  · simp only [vA, hb i i.isLt]; rfl
  · simp only [vB, hb i i.isLt]; rfl
  · rw [hb i hi]; rfl
  · rw [hb i hi]; rfl
  · rw [hb i hi]; rfl
  · simp only [idx]
    rw [← val_incT]
    congr 1
    funext i
    simp only [dgV, vM, hb i i.isLt, incD, incT]
    have := incD_fst (w := w) clr b i (by omega)
    by_cases hc : CarryTo (dgV w (vM K w b)) i
    · simp only [this.2 hc, hc, ↓reduceIte, incC, Equiv.apply_symm_apply]
    · have hf : (sc1 (incD K clr) ts1 (zN w) b i).b1 = false := by simpa using mt this.1 hc
      simp only [hf, hc, Bool.false_eq_true, ↓reduceIte]
  · rw [incD_fst clr b _ le_rfl, idx, ← allMax_iff]

omit [Fintype Γ] [Fintype σ] in
/-- **`enter`: is the level `0`?** -/
theorem enter_b1 (b : ℕ → Cw Γ σ K) :
    (sc1 (enterD K) ts1 (zN w) b (w.length + 2)).b1 = true ↔ lvs K w b = 0 := by
  have key : ∀ k, (sc1 (enterD K) ts1 (zN w) b k).b1 = true ↔ ∀ i < k, (b i).lv.val = 0 := by
    intro k
    induction k with
    | zero => simp [sc1, ts1]
    | succ k ih =>
      simp only [sc1, enterD, Bool.and_eq_true, ih, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h1 i hi
        · exact h2
      · intro h
        exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
  rw [key, lvs, Finset.sum_eq_zero_iff]
  simp

/-- **`setup`.** -/
theorem setup_eff (b : ℕ → Cw Γ σ K) :
    let b' := mix (o1 (setupD M K) ts1 (zN w) b) b (w.length + 2)
    vA K w b' = vA K w b ∧ vB K w b' = vB K w b ∧ lvs K w b' = lvs K w b ∧
    (∀ i < w.length + 2, (b' i).rt = (b i).rt ∧ (b' i).ph = false) ∧ idx w (vM K w b') = 0 := by
  intro b'
  have hb : ∀ i < w.length + 2, b' i = (setupD M K ts1 (zN w i) (b i)).2 := fun i hi => by
    simp only [b', mix_lt hi, o1, sc1_const (δ := setupD M K) (fun _ _ _ => rfl)]
  refine ⟨funext fun i => ?_, funext fun i => ?_, lvs_congr fun i hi => ?_, fun i hi => ?_,
    idx_zero (M := M) fun i => ?_⟩
  · simp only [vA, hb i i.isLt]; rfl
  · simp only [vB, hb i i.isLt]; rfl
  · rw [hb i hi]; rfl
  · rw [hb i hi]; exact ⟨rfl, rfl⟩
  · simp only [vM]; rw [hb i i.isLt]; rfl

omit [Fintype Γ] [Fintype σ] in
/-- **`setR`.** -/
theorem setR_eff (b : ℕ → Cw Γ σ K) :
    let b' := mix (o1 (setRD K) ts1 (zN w) b) b (w.length + 2)
    vA K w b' = vA K w b ∧ vB K w b' = vB K w b ∧ vM K w b' = vM K w b ∧
    lvs K w b' = lvs K w b ∧ (∀ i < w.length + 2, (b' i).rt = (b i).rt ∧ (b' i).ph = true) := by
  intro b'
  have hb : ∀ i < w.length + 2, b' i = (setRD K ts1 (zN w i) (b i)).2 := fun i hi => by
    simp only [b', mix_lt hi, o1, sc1_const (δ := setRD K) (fun _ _ _ => rfl)]
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_, lvs_congr fun i hi => ?_,
    fun i hi => ?_⟩
  · simp only [vA, hb i i.isLt]; rfl
  · simp only [vB, hb i i.isLt]; rfl
  · simp only [vM, hb i i.isLt]; rfl
  · rw [hb i hi]; rfl
  · rw [hb i hi]; exact ⟨rfl, rfl⟩

omit [Fintype Γ] [Fintype σ] in
/-- **`ret`** reads the flags of the last cell. -/
theorem ret_eff (b : ℕ → Cw Γ σ K) :
    (sc1 (retD K) ts1 (zN w) b (w.length + 2)).b1 = (b (w.length + 1)).rt ∧
    (sc1 (retD K) ts1 (zN w) b (w.length + 2)).b2 = (b (w.length + 1)).ph := by
  exact ⟨rfl, rfl⟩

open Classical in
/-- **`base`: the base case of Savitch's recursion.** -/
theorem base_r (b : ℕ → Cw Γ σ K) :
    ((sc1 (baseD M K) ts1 (zN w) b (w.length + 2)).b1 ||
      decide (∃ π, (sc1 (baseD M K) ts1 (zN w) b (w.length + 2)).al π = true)) =
      Savitch.savitch (EV M w) 0 (vA K w b) (vB K w b) := by
  set tA : ℕ → Cel Γ σ := fun i => (b i).A
  set tB : ℕ → Cel Γ σ := fun i => (b i).B
  have key : ∀ k, ((sc1 (baseD M K) ts1 (zN w) b k).b1 = true ↔ ∀ i < k, tA i = tB i) ∧
      (∀ π, (sc1 (baseD M K) ts1 (zN w) b k).al π = true ↔
        ∀ i < k, loc M π (zN w i) (prv tA tB i) (tA i) (tB i)) ∧
      (sc1 (baseD M K) ts1 (zN w) b k).pv = prv tA tB k := by
    intro k
    induction k with
    | zero => exact ⟨by simp [sc1, ts1], fun π => by simp [sc1, ts1], rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨?_, fun π => ?_, by simp [sc1, baseD, prv, tA, tB]⟩
      · simp only [sc1, baseD, Bool.and_eq_true, h1, decide_eq_true_eq]
        constructor
        · rintro ⟨h, h'⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact h i hi
          · exact h'
        · intro h; exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
      · simp only [sc1, baseD, Bool.and_eq_true, h2, decide_eq_true_eq, h3]
        constructor
        · rintro ⟨h, h'⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact h i hi
          · exact h'
        · intro h; exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
  obtain ⟨h1, h2, -⟩ := key (w.length + 2)
  have heq : vA K w b = vB K w b ↔ ∀ i < w.length + 2, tA i = tB i := by
    constructor
    · intro h i hi; exact congrFun h ⟨i, hi⟩
    · intro h; funext i; exact h i i.isLt
  have hE : EV M w (vA K w b) (vB K w b) ↔ Ebl M w tA tB :=
    ebl_congr (ofV_toV tA) (ofV_toV tB)
  simp only [Savitch.savitch]
  apply Bool.eq_iff_iff.2
  simp only [Bool.or_eq_true, h1, decide_eq_true_eq, h2, heq, hE, Ebl]

omit [Fintype Γ] [Fintype σ] in
/-- **`call`: the arguments and the level of the callee.** -/
theorem call_eff (a y : ℕ → Cw Γ σ K) (p : Bool) (hph : ∀ i < w.length + 2, (a i).ph = p)
    (hl : 1 ≤ lvs K w a) :
    let c := mix (oB (callD K) ts1 a y) y (w.length + 2)
    mix (oA (callD K) ts1 a y) a (w.length + 2) = a ∧
    vA K w c = (if p then vM K w a else vA K w a) ∧
    vB K w c = (if p then vB K w a else vM K w a) ∧
    lvs K w c = lvs K w a - 1 ∧ (∀ i < w.length + 2, (c i).rt = false) := by
  intro c
  have hc : ∀ i < w.length + 2, c i = (callD K (sc2 (callD K) ts1 a y i) (a i) (y i)).2.2 :=
    fun i hi => by simp only [c, mix_lt hi, oB]
  have hs : ∀ k, (sc2 (callD K) ts1 a y k).b1 = true ↔ ∀ i < k, (a i).lv.val = 0 := by
    intro k
    induction k with
    | zero => simp [sc2, ts1]
    | succ k ih =>
      simp only [sc2, callD, Bool.and_eq_true, ih, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h1 i hi
        · exact h2
      · intro h; exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
  refine ⟨mix_ro (fun i => rfl) _, funext fun i => ?_, funext fun i => ?_, ?_, fun i hi => ?_⟩
  · simp only [vA, hc i i.isLt, callD, hph i i.isLt]
    cases p <;> rfl
  · simp only [vB, hc i i.isLt, callD, hph i i.isLt]
    cases p <;> rfl
  · -- the level goes down by one
    have key : ∀ k ≤ w.length + 2, (∑ i ∈ Finset.range k, (c i).lv.val) +
        (if (sc2 (callD K) ts1 a y k).b1 then 0 else 1) =
        ∑ i ∈ Finset.range k, (a i).lv.val := by
      intro k
      induction k with
      | zero => simp [sc2, ts1]
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih (by omega), hc k (by omega)]
        cases hb : (sc2 (callD K) ts1 a y k).b1
        · simp only [sc2, callD, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          omega
        · by_cases hz : (a k).lv.val = 0
          · simp only [sc2, callD, hb, hz, Bool.true_and, decide_true, ↓reduceIte, ne_eq,
              not_true_eq_false, decide_false, Bool.false_eq_true]
          · simp only [sc2, callD, hb, hz, Bool.true_and, decide_false, ↓reduceIte, ne_eq,
              not_false_eq_true, decide_true, Bool.false_eq_true, decL]
            omega
    have hne : (sc2 (callD K) ts1 a y (w.length + 2)).b1 = false := by
      have h1 : ¬ ∀ i < w.length + 2, (a i).lv.val = 0 := by
        intro h
        have : lvs K w a = 0 := Finset.sum_eq_zero fun i hi => h i (Finset.mem_range.1 hi)
        omega
      simpa using mt (hs _).1 h1
    have := key (w.length + 2) le_rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at this
    simp only [lvs]
    omega
  · rw [hc i hi]; rfl

end Effects

/-! ## Running the program -/

section Run

variable [Fintype Γ] [Fintype σ] (M : NTM α Γ σ) (K : ℕ) (w : List α) (S : ℕ)

theorem idx_lt (m : V Γ σ w.length) : idx w m < Fintype.card (Cel Γ σ) ^ (w.length + 2) :=
  (finFunctionFinEquiv (dgV w m)).isLt

variable {w} in
theorem idx_inj {m m' : V Γ σ w.length} (h : idx w m = idx w m') : m = m' := by
  have h1 : dgV w m = dgV w m' := finFunctionFinEquiv.injective (Fin.ext h)
  funext i
  exact eC.injective (congrFun h1 i)

omit [Fintype Γ] [Fintype σ] in
theorem agree_upd {F G : ℕ → ℕ → Cw Γ σ K} {j x : ℕ} {v : ℕ → Cw Γ σ K}
    (h : ∀ j' < j, G j' = F j') (hx : j ≤ x) : ∀ j' < j, Function.update G x v j' = F j' :=
  fun j' hj' => by rw [Function.update_of_ne (by omega)]; exact h j' hj'

open Classical in
/-- The statement of the procedure lemma at level `ℓ`. -/
def ProcAt (ℓ : ℕ) : Prop := ∀ (j : ℕ) (F : ℕ → ℕ → Cw Γ σ K), 1 ≤ j → j + ℓ < nb w.length S →
    (∀ i < w.length + 2, (F j i).rt = false) → lvs K w (F j) = ℓ →
    ∃ F', Relation.ReflTransGen (HR (prog M K) w S) ⟨.enter, j, F⟩
      ⟨.ret (Savitch.savitch (EV M w) ℓ (vA K w (F j)) (vB K w (F j))), j - 1, F'⟩ ∧
      ∀ j' < j, F' j' = F j'

open Classical in
/-- `call` and `callR`, then the callee: frame `j` gets the answer for its current half. -/
theorem call_child {ℓ : ℕ} (ih : ProcAt M K w S ℓ) (j : ℕ) (G : ℕ → ℕ → Cw Γ σ K) (p : Bool)
    (hjn : j + 1 + ℓ < nb w.length S) (hph : ∀ i < w.length + 2, (G j i).ph = p)
    (hl : lvs K w (G j) = ℓ + 1) :
    ∃ F3, Relation.ReflTransGen (HR (prog M K) w S) ⟨.call, j, G⟩
      ⟨.ret (Savitch.savitch (EV M w) ℓ (if p then vM K w (G j) else vA K w (G j))
        (if p then vB K w (G j) else vM K w (G j))), j, F3⟩ ∧ ∀ j' ≤ j, F3 j' = G j' := by
  obtain ⟨hsrc, hcA, hcB, hcL, hcR⟩ :=
    call_eff (K := K) (w := w) (G j) (G (j + 1)) p hph (by omega)
  have c1 := hr_copy (P := prog M K) (w := w) (S := S) (I := .call) (j := j) (F := G) rfl
    (by omega)
  rw [hsrc, Function.update_eq_self] at c1
  set c := mix (oB (callD K) ts1 (G j) (G (j + 1))) (G (j + 1)) (w.length + 2) with hc
  set G2 := Function.update G (j + 1) c with hG2
  have hG2j1 : G2 (j + 1) = c := Function.update_self _ _ _
  have c2 := hr_right (P := prog M K) (w := w) (S := S) (I := .callR) (J := .enter)
    (j := j) (F := G2) rfl (by omega)
  obtain ⟨F3, c3, hag3⟩ := ih (j + 1) G2 (by omega) (by omega)
    (by rw [hG2j1]; exact hcR) (by rw [hG2j1, hcL, hl]; rfl)
  rw [hG2j1, hcA, hcB, Nat.add_sub_cancel] at c3
  exact ⟨F3, .head c1 (.head c2 c3), fun j' hj' =>
    (hag3 j' (by omega)).trans (Function.update_of_ne (by omega) _ _)⟩

open Classical in
/-- **The procedure lemma.** Entering frame `j ≥ 1` at level `ℓ` returns `Savitch(ℓ, A, B)` to
frame `j - 1`, and leaves the frames below `j` alone. -/
theorem proc (ℓ : ℕ) : ProcAt M K w S ℓ := by
  induction ℓ with
  | zero =>
    intro j F hj1 hjn hrt hl
    have hb := (enter_b1 (K := K) (w := w) (F j)).2 hl
    have h1 := hr_ro (P := prog M K) (w := w) (S := S) (I := .enter) (j := j) (F := F) rfl
      (by omega) (fun _ _ _ => rfl)
    simp only [hb, ↓reduceIte] at h1
    have h2 := hr_ro (P := prog M K) (w := w) (S := S) (I := .base) (j := j) (F := F) rfl (by omega)
      (fun _ _ _ => rfl)
    rw [base_r] at h2
    have h3 := hr_left (P := prog M K) (w := w) (S := S)
      (I := .up (Savitch.savitch (EV M w) 0 (vA K w (F j)) (vB K w (F j)))) (j := j) (F := F)
      rfl hj1 (by omega)
    exact ⟨F, .head h1 (.head h2 (.single h3)), fun _ _ => rfl⟩
  | succ ℓ ih =>
    intro j F hj1 hjn hrt hl
    set a := vA K w (F j) with ha
    set b := vB K w (F j) with hbdef
    set N := Fintype.card (Cel Γ σ) ^ (w.length + 2) with hN
    -- the result of checking the midpoint `m`
    let ok : V Γ σ w.length → Prop := fun m =>
      Savitch.savitch (EV M w) ℓ a m = true ∧ Savitch.savitch (EV M w) ℓ m b = true
    -- `enter`: the level is not `0`
    have hb0 : (sc1 (enterD K) ts1 (zN w) (F j) (w.length + 2)).b1 = false := by
      have := (enter_b1 (K := K) (w := w) (F j)).not.2 (by omega)
      simpa using this
    have h1 := hr_ro (P := prog M K) (w := w) (S := S) (I := .enter) (j := j) (F := F) rfl
      (by omega) (fun _ _ _ => rfl)
    simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h1
    -- `setup`: `m := 0`
    have h2 := hr_pass (P := prog M K) (w := w) (S := S) (I := .setup) (j := j) (F := F) rfl
      (by omega)
    obtain ⟨sA, sB, sL, sRP, sI⟩ := setup_eff (M := M) (K := K) (w := w) (F j)
    -- the loop over the midpoints, from the midpoint with number `k` on
    have loop : ∀ d (G : ℕ → ℕ → Cw Γ σ K), N - idx w (vM K w (G j)) = d →
        vA K w (G j) = a → vB K w (G j) = b → lvs K w (G j) = ℓ + 1 →
        (∀ i < w.length + 2, (G j i).rt = false ∧ (G j i).ph = false) →
        (∀ j' < j, G j' = F j') →
        ∃ F', Relation.ReflTransGen (HR (prog M K) w S) ⟨.call, j, G⟩
          ⟨.ret (decide (∃ m, idx w (vM K w (G j)) ≤ idx w m ∧ ok m)), j - 1, F'⟩ ∧
          ∀ j' < j, F' j' = F j' := by
      intro d
      induction d with
      | zero =>
        intro G hd
        have := idx_lt w (vM K w (G j))
        omega
      | succ d ihd =>
        intro G hd hA hB hL hRP hG
        set m := vM K w (G j) with hm
        set k := idx w m with hk
        have hkN : k < N := idx_lt w m
        -- `next`, after the midpoint `m` failed
        have hnext : ∀ H : ℕ → ℕ → Cw Γ σ K, vA K w (H j) = a → vB K w (H j) = b →
            vM K w (H j) = m → lvs K w (H j) = ℓ + 1 →
            (∀ i < w.length + 2, (H j i).rt = false) → (∀ j' < j, H j' = F j') → ¬ ok m →
            ∃ F', Relation.ReflTransGen (HR (prog M K) w S) ⟨.next, j, H⟩
              ⟨.ret (decide (∃ m', k ≤ idx w m' ∧ ok m')), j - 1, F'⟩ ∧
              ∀ j' < j, F' j' = F j' := by
          intro H hA' hB' hM' hL' hR' hH' hfail
          have h7 := hr_pass (P := prog M K) (w := w) (S := S) (I := .next) (j := j) (F := H)
            rfl (by omega)
          obtain ⟨iA, iB, iL, iR, iP, iI, iO⟩ := inc_eff (K := K) (w := w) true (H j)
          set H7 := Function.update H j
            (mix (o1 (incD K true) ts1 (zN w) (H j)) (H j) (w.length + 2)) with hH7
          have hH7j : H7 j = mix (o1 (incD K true) ts1 (zN w) (H j)) (H j) (w.length + 2) :=
            Function.update_self _ _ _
          have hag7 : ∀ j' < j, H7 j' = F j' := agree_upd K hH' le_rfl
          rw [hM'] at iI iO
          by_cases hov : k + 1 = N
          · -- overflow: no midpoint is left, return `false`
            have hb1 : (sc1 (incD K true) ts1 (zN w) (H j) (w.length + 2)).b1 = true := iO.2 hov
            simp only [hb1, ↓reduceIte] at h7
            have h8 := hr_left (P := prog M K) (w := w) (S := S) (I := .up false) (j := j)
              (F := H7) rfl hj1 (by omega)
            have hres : decide (∃ m', k ≤ idx w m' ∧ ok m') = false := by
              rw [decide_eq_false_iff_not]
              rintro ⟨m', hm', hok⟩
              have := idx_lt w m'
              have : m' = m := idx_inj (by omega)
              exact hfail (this ▸ hok)
            rw [hres]
            exact ⟨H7, .head h7 (.single h8), hag7⟩
          · -- the next midpoint
            have hb1 : (sc1 (incD K true) ts1 (zN w) (H j) (w.length + 2)).b1 = false := by
              simpa using mt iO.1 hov
            simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h7
            have hidx : idx w (vM K w (H7 j)) = k + 1 := by
              rw [hH7j, iI, Nat.mod_eq_of_lt (by omega)]
            obtain ⟨F', hr, hag⟩ := ihd H7 (by rw [hidx]; omega) (by rw [hH7j, iA, hA'])
              (by rw [hH7j, iB, hB']) (by rw [hH7j, iL, hL'])
              (fun i hi => by rw [hH7j]; exact ⟨(iR i hi).trans (hR' i hi), iP i hi⟩) hag7
            have hres : decide (∃ m', idx w (vM K w (H7 j)) ≤ idx w m' ∧ ok m') =
                decide (∃ m', k ≤ idx w m' ∧ ok m') := by
              rw [hidx]
              apply Bool.eq_iff_iff.2
              simp only [decide_eq_true_eq]
              constructor
              · rintro ⟨m', h1, h2⟩; exact ⟨m', by omega, h2⟩
              · rintro ⟨m', h1, h2⟩
                refine ⟨m', ?_, h2⟩
                by_contra hc
                have : m' = m := idx_inj (by omega)
                exact hfail (this ▸ h2)
            rw [hres] at hr
            exact ⟨F', .head h7 hr, hag⟩
        -- `call`: pass `(a, m)` to the next frame
        obtain ⟨F3, c3, hag3⟩ := call_child M K w S ih j G false (by omega)
          (fun i hi => (hRP i hi).2) hL
        simp only [Bool.false_eq_true, ↓reduceIte] at c3
        rw [hA, ← hm] at c3
        have hF3j : F3 j = G j := hag3 j le_rfl
        have hag3' : ∀ j' < j, F3 j' = F j' := fun j' hj' =>
          (hag3 j' (by omega)).trans (hG j' hj')
        -- `ret`: we are in the first half
        have c4 := hr_ro (P := prog M K) (w := w) (S := S)
          (I := .ret (Savitch.savitch (EV M w) ℓ a m)) (j := j) (F := F3) rfl (by omega)
          (fun _ _ _ => rfl)
        rw [(ret_eff (K := K) (w := w) (F3 j)).1, (ret_eff (K := K) (w := w) (F3 j)).2, hF3j,
          (hRP _ (by omega)).1, (hRP _ (by omega)).2] at c4
        by_cases hr1 : Savitch.savitch (EV M w) ℓ a m = true
        · rw [hr1] at c3 c4
          simp only [retK, Bool.false_eq_true, ↓reduceIte] at c4
          -- `setR`
          have c5 := hr_pass (P := prog M K) (w := w) (S := S) (I := .setR) (j := j) (F := F3)
            rfl (by omega)
          obtain ⟨rA, rB, rM, rL, rRP⟩ := setR_eff (K := K) (w := w) (F3 j)
          set F4 := Function.update F3 j
            (mix (o1 (setRD K) ts1 (zN w) (F3 j)) (F3 j) (w.length + 2)) with hF4
          have hF4j : F4 j = mix (o1 (setRD K) ts1 (zN w) (F3 j)) (F3 j) (w.length + 2) :=
            Function.update_self _ _ _
          -- `call`: pass `(m, b)`
          have hL4 : lvs K w (F4 j) = ℓ + 1 := by rw [hF4j, rL, hF3j, hL]
          obtain ⟨F6, c8, hag6⟩ := call_child M K w S ih j F4 true (by omega)
            (fun i hi => by rw [hF4j]; exact (rRP i hi).2) hL4
          have hM4 : vM K w (F4 j) = m := by rw [hF4j, rM, hF3j]
          have hB4 : vB K w (F4 j) = b := by rw [hF4j, rB, hF3j, hB]
          simp only [↓reduceIte] at c8
          rw [hM4, hB4] at c8
          have hF6j : F6 j = F4 j := hag6 j le_rfl
          have hag6' : ∀ j' < j, F6 j' = F j' := fun j' hj' => by
            rw [hag6 j' (by omega), hF4, Function.update_of_ne (by omega)]
            exact hag3' j' hj'
          -- `ret`: we are in the second half
          have c9 := hr_ro (P := prog M K) (w := w) (S := S)
            (I := .ret (Savitch.savitch (EV M w) ℓ m b)) (j := j) (F := F6) rfl (by omega)
            (fun _ _ _ => rfl)
          rw [(ret_eff (K := K) (w := w) (F6 j)).1, (ret_eff (K := K) (w := w) (F6 j)).2, hF6j,
            hF4j, (rRP _ (by omega)).1, (rRP _ (by omega)).2, hF3j, (hRP _ (by omega)).1] at c9
          by_cases hr2 : Savitch.savitch (EV M w) ℓ m b = true
          · rw [hr2] at c8 c9
            simp only [retK, Bool.false_eq_true, ↓reduceIte] at c9
            have c10 := hr_left (P := prog M K) (w := w) (S := S) (I := .up true)
              (J := .ret true) (j := j) (F := F6) rfl hj1 (by omega)
            have hres : decide (∃ m', k ≤ idx w m' ∧ ok m') = true :=
              decide_eq_true ⟨m, le_rfl, hr1, hr2⟩
            rw [hres]
            exact ⟨F6, c3.trans (.head c4 (.head c5 (c8.trans (.head c9 (.single c10))))),
              hag6'⟩
          · have hr2' : Savitch.savitch (EV M w) ℓ m b = false := by simpa using hr2
            rw [hr2'] at c8 c9
            simp only [retK, Bool.false_eq_true, ↓reduceIte] at c9
            obtain ⟨F', hr, hag⟩ := hnext F6 (by rw [hF6j, hF4j, rA, hF3j, hA])
              (by rw [hF6j, hB4]) (by rw [hF6j, hM4]) (by rw [hF6j, hL4])
              (fun i hi => by
                rw [hF6j, hF4j]; exact (rRP i hi).1.trans (by rw [hF3j]; exact (hRP i hi).1))
              hag6' (fun h => hr2 h.2)
            exact ⟨F', c3.trans (.head c4 (.head c5 (c8.trans (.head c9 hr)))), hag⟩
        · have hr1' : Savitch.savitch (EV M w) ℓ a m = false := by simpa using hr1
          rw [hr1'] at c3 c4
          simp only [retK, Bool.false_eq_true, ↓reduceIte] at c4
          obtain ⟨F', hr, hag⟩ := hnext F3 (by rw [hF3j, hA]) (by rw [hF3j, hB]) (by rw [hF3j])
            (by rw [hF3j, hL]) (fun i hi => by rw [hF3j]; exact (hRP i hi).1) hag3'
            (fun h => hr1 h.1)
          exact ⟨F', c3.trans (.head c4 hr), hag⟩
    -- start the loop at the midpoint `0`
    set F1 := Function.update F j
      (mix (o1 (setupD M K) ts1 (zN w) (F j)) (F j) (w.length + 2)) with hF1
    have hF1j : F1 j = mix (o1 (setupD M K) ts1 (zN w) (F j)) (F j) (w.length + 2) :=
      Function.update_self _ _ _
    obtain ⟨F', hr, hag⟩ := loop _ F1 rfl (by rw [hF1j, sA]) (by rw [hF1j, sB])
      (by rw [hF1j, sL, hl]) (fun i hi => by
        rw [hF1j]; exact ⟨(sRP i hi).1.trans (hrt i hi), (sRP i hi).2⟩)
      (agree_upd K (fun _ _ => rfl) le_rfl)
    have hres : decide (∃ m, idx w (vM K w (F1 j)) ≤ idx w m ∧ ok m) =
        Savitch.savitch (EV M w) (ℓ + 1) a b := by
      rw [hF1j, sI]
      apply Bool.eq_iff_iff.2
      simp [Savitch.savitch, ok]
    rw [hres] at hr
    exact ⟨F', .head h1 (.head h2 hr), hag⟩

open Classical in
/-- **The root loop.** From the target with number `k` on, the root frame tries every target
`t` with an accepting state and asks `Savitch(L - 1, A, t)`; it stops in `acc` if one succeeds,
in `rej` otherwise. -/
theorem root (L : ℕ) (hL1 : 1 ≤ L) (hLn : L < nb w.length S) (a : V Γ σ w.length) :
    ∀ d (F : ℕ → ℕ → Cw Γ σ K),
    Fintype.card (Cel Γ σ) ^ (w.length + 2) - idx w (vM K w (F 0)) = d →
    vA K w (F 0) = a → lvs K w (F 0) = L →
    (∀ i < w.length + 2, (F 0 i).rt = true ∧ (F 0 i).ph = false) →
    ∃ F', Relation.ReflTransGen (HR (prog M K) w S) ⟨.rootTry, 0, F⟩
      ⟨if ∃ t, idx w (vM K w (F 0)) ≤ idx w t ∧ (t 0).st ∈ M.accept ∧
        Savitch.savitch (EV M w) (L - 1) a t = true then .acc else .rej, 0, F'⟩ := by
  set N := Fintype.card (Cel Γ σ) ^ (w.length + 2) with hN
  let good : V Γ σ w.length → Prop := fun t =>
    (t 0).st ∈ M.accept ∧ Savitch.savitch (EV M w) (L - 1) a t = true
  change ∀ d (F : ℕ → ℕ → Cw Γ σ K), N - idx w (vM K w (F 0)) = d → vA K w (F 0) = a →
    lvs K w (F 0) = L → (∀ i < w.length + 2, (F 0 i).rt = true ∧ (F 0 i).ph = false) →
    ∃ F', Relation.ReflTransGen (HR (prog M K) w S) ⟨.rootTry, 0, F⟩
      ⟨if ∃ t, idx w (vM K w (F 0)) ≤ idx w t ∧ good t then .acc else .rej, 0, F'⟩
  intro d
  induction d with
  | zero =>
    intro F hd
    have := idx_lt w (vM K w (F 0))
    omega
  | succ d ihd =>
    intro F hd hA hL hRP
    set m := vM K w (F 0) with hm
    set k := idx w m with hk
    have hkN : k < N := idx_lt w m
    -- `rootNext`, after the target `m` failed
    have hnext : ∀ H : ℕ → ℕ → Cw Γ σ K, vA K w (H 0) = a → vM K w (H 0) = m →
        lvs K w (H 0) = L → (∀ i < w.length + 2, (H 0 i).rt = true ∧ (H 0 i).ph = false) →
        ¬ good m →
        ∃ F', Relation.ReflTransGen (HR (prog M K) w S) ⟨.rootNext, 0, H⟩
          ⟨if ∃ t, k ≤ idx w t ∧ good t then .acc else .rej, 0, F'⟩ := by
      intro H hA' hM' hL' hR' hfail
      have h7 := hr_pass (P := prog M K) (w := w) (S := S) (I := .rootNext) (j := 0) (F := H)
        rfl (by omega)
      obtain ⟨iA, -, iL, iR, iP, iI, iO⟩ := inc_eff (K := K) (w := w) false (H 0)
      set H7 := Function.update H 0
        (mix (o1 (incD K false) ts1 (zN w) (H 0)) (H 0) (w.length + 2)) with hH7
      have hH7j : H7 0 = mix (o1 (incD K false) ts1 (zN w) (H 0)) (H 0) (w.length + 2) :=
        Function.update_self _ _ _
      rw [hM'] at iI iO
      by_cases hov : k + 1 = N
      · have hb1 : (sc1 (incD K false) ts1 (zN w) (H 0) (w.length + 2)).b1 = true := iO.2 hov
        simp only [hb1, ↓reduceIte] at h7
        have hres : ¬ ∃ t, k ≤ idx w t ∧ good t := by
          rintro ⟨t, ht, hok⟩
          have := idx_lt w t
          have : t = m := idx_inj (by omega)
          exact hfail (this ▸ hok)
        simp only [hres, ↓reduceIte]
        exact ⟨H7, .single h7⟩
      · have hb1 : (sc1 (incD K false) ts1 (zN w) (H 0) (w.length + 2)).b1 = false := by
          simpa using mt iO.1 hov
        simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h7
        have hidx : idx w (vM K w (H7 0)) = k + 1 := by
          rw [hH7j, iI, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨F', hr⟩ := ihd H7 (by rw [hidx]; omega) (by rw [hH7j, iA, hA'])
          (by rw [hH7j, iL, hL'])
          (fun i hi => by
            rw [hH7j]
            refine ⟨(iR i hi).trans (hR' i hi).1, ?_⟩
            rw [iP i hi]; exact (hR' i hi).2)
        have hres : (∃ t, idx w (vM K w (H7 0)) ≤ idx w t ∧ good t) ↔
            (∃ t, k ≤ idx w t ∧ good t) := by
          rw [hidx]
          constructor
          · rintro ⟨t, h1, h2⟩; exact ⟨t, by omega, h2⟩
          · rintro ⟨t, h1, h2⟩
            refine ⟨t, ?_, h2⟩
            by_contra hc
            have : t = m := idx_inj (by omega)
            exact hfail (this ▸ h2)
        simp only [hres] at hr
        exact ⟨F', .head h7 hr⟩
    -- `rootTry`
    have h1 := hr_ro (P := prog M K) (w := w) (S := S) (I := .rootTry) (j := 0) (F := F) rfl
      (by omega) (fun _ _ _ => rfl)
    have hst : (m 0).st = (F 0 0).Md.st := by simp [hm, vM]
    by_cases hacc : (m 0).st ∈ M.accept
    · have hb : (sc1 (tryD M K) ts1 (zN w) (F 0) (w.length + 2)).b1 = true :=
        (try_b1 (F 0)).2 (hst ▸ hacc)
      simp only [hb, ↓reduceIte] at h1
      -- `call`: ask for `Savitch(L - 1, a, m)`
      obtain ⟨F3, c3, hag3⟩ := call_child M K w S (proc M K w S (L - 1)) 0 F false
        (by omega) (fun i hi => (hRP i hi).2) (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at c3
      rw [hA] at c3
      have hF3j : F3 0 = F 0 := hag3 0 le_rfl
      -- `ret`
      have c4 := hr_ro (P := prog M K) (w := w) (S := S)
        (I := .ret (Savitch.savitch (EV M w) (L - 1) a m)) (j := 0) (F := F3) rfl (by omega)
        (fun _ _ _ => rfl)
      rw [(ret_eff (K := K) (w := w) (F3 0)).1, (ret_eff (K := K) (w := w) (F3 0)).2, hF3j,
        (hRP _ (by omega)).1, (hRP _ (by omega)).2] at c4
      by_cases hr1 : Savitch.savitch (EV M w) (L - 1) a m = true
      · rw [hr1] at c3 c4
        simp only [retK, ↓reduceIte] at c4
        have hres : ∃ t, k ≤ idx w t ∧ good t := ⟨m, le_rfl, hacc, hr1⟩
        simp only [hres, ↓reduceIte]
        exact ⟨F3, .head h1 (c3.trans (.single c4))⟩
      · have hr1' : Savitch.savitch (EV M w) (L - 1) a m = false := by simpa using hr1
        rw [hr1'] at c3 c4
        simp only [retK, Bool.false_eq_true, ↓reduceIte] at c4
        obtain ⟨F', hr⟩ := hnext F3 (by rw [hF3j, hA]) (by rw [hF3j]) (by rw [hF3j, hL])
          (fun i hi => by rw [hF3j]; exact hRP i hi) (fun h => hr1 h.2)
        exact ⟨F', .head h1 (c3.trans (.head c4 hr))⟩
    · have hb : (sc1 (tryD M K) ts1 (zN w) (F 0) (w.length + 2)).b1 = false := by
        simpa using mt (try_b1 (F 0)).1 (hst ▸ hacc)
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨F', hr⟩ := hnext F hA rfl hL hRP (fun h => hacc h.1)
      exact ⟨F', .head h1 hr⟩

end Run

end Automata.Space.SavitchTM
