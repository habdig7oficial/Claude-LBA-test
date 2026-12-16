/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.BlockProg

/-!
# Block programs with branching

A block program (`Space/BlockProg.lean`) is deterministic. Here it may also **branch**: a map
`ch : Ins → Option Ins` lets the program, at an instruction `I` with `ch I = some J`, jump to
`J` instead of running `I`. Nothing else changes: same block, same tape.

The compiled machine `ntm` is the deterministic machine `dtm` with one more move at the
milestone `ms I`: to `ms J`, without moving or writing. So it guesses only at milestones, and
`DetSim.sound_nd` gives soundness at once.

`accepts_iff_n`: the machine accepts iff some run of the program, branching or not, reaches an
accepting instruction (for `n ≥ 1`, at least one block, and if the program only gets stuck
at `stop`).
-/

namespace Automata.Space.BlockProg

open Automata.LBA (Dir move)
open Automata.Space.DetSim

variable {α Cw TS Ins : Type}

variable (P : Ins → Kind α Cw TS Ins) (ch : Ins → Option Ins) (I0 : Ins) (acc0 : Bool)
  (dflt : Cw) (accI : Set Ins) (w : List α) (S : ℕ)

/-- **The compiled machine with branching.** As `dtm`; in addition, at a milestone `ms I`
with `ch I = some J`, it may jump to `ms J`. -/
def ntm : NTM α (W Cw) (Q Cw TS Ins) where
  blank := .c dflt false false
  wl := .lm
  wr := .rm
  step q z g := {y | step P I0 acc0 q z g = some y} ∪
    {y | ∃ I J, q = .ms I ∧ ch I = some J ∧ y = (.ms J, .stay, g, .stay)}
  start := .boot0
  accept := {q | q = .zacc ∨ ∃ I ∈ accI, q = .ms I}

/-- **The program's step relation, with branching.** -/
def HRn (d d' : HS Cw Ins) : Prop :=
  HR P w S d d' ∨ ∃ J, ch d.ins = some J ∧ d' = ⟨J, d.j, d.F⟩

/-- Its step relation. -/
abbrev Nn : Cfg Cw TS Ins w.length S → Cfg Cw TS Ins w.length S → Prop :=
  (ntm P ch I0 acc0 dflt accI).Next w

variable {P ch I0 acc0 dflt accI w S}

/-- A step of `dtm` is a step of `ntm`. -/
theorem nn_of_nx {a b : Cfg Cw TS Ins w.length S} (h : Nx P I0 acc0 dflt accI w S a b) :
    Nn P ch I0 acc0 dflt accI w S a b := by
  obtain ⟨q', di, g, dw, hm, rfl⟩ := h
  exact ⟨q', di, g, dw, Or.inl hm, rfl⟩

/-- A step of `ntm` is a step of `dtm`, or a jump at a milestone. -/
theorem nn_cases {a b : Cfg Cw TS Ins w.length S} (h : Nn P ch I0 acc0 dflt accI w S a b) :
    Nx P I0 acc0 dflt accI w S a b ∨
      ∃ I J, a.state = .ms I ∧ ch I = some J ∧ b = { a with state := .ms J } := by
  obtain ⟨q', di, g, dw, hm | ⟨I, J, hI, hJ, he⟩, rfl⟩ := h
  · exact Or.inl ⟨q', di, g, dw, hm, rfl⟩
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    refine Or.inr ⟨I, J, hI, hJ, ?_⟩
    simp only [move, Function.update_eq_self]

theorem via_mono {x z : Cfg Cw TS Ins w.length S}
    (h : Via (Nx P I0 acc0 dflt accI w S) (Mid w S) x z) :
    Via (Nn P ch I0 acc0 dflt accI w S) (Mid w S) x z := by
  induction h with
  | single h => exact .single (nn_of_nx h)
  | cons h hp _ ih => exact .cons (nn_of_nx h) hp ih

/-- The initial configuration is that of `dtm`. -/
theorem ntm_init :
    (ntm P ch I0 acc0 dflt accI).init w S = (dtm P I0 acc0 dflt accI).toNTM.init w S := rfl

/-- At a configuration that is not a milestone `ms I`, `ntm` moves as `dtm`. -/
theorem nn_det {a b c : Cfg Cw TS Ins w.length S} (ha : ∀ I, a.state ≠ .ms I)
    (h1 : Nn P ch I0 acc0 dflt accI w S a b) (h2 : Nn P ch I0 acc0 dflt accI w S a c) :
    b = c := by
  rcases nn_cases h1 with h1 | ⟨I, -, hI, -⟩
  · rcases nn_cases h2 with h2 | ⟨I, -, hI, -⟩
    · exact DTM.next_unique _ h1 h2
    · exact absurd hI (ha I)
  · exact absurd hI (ha I)

variable (P ch I0 acc0 dflt accI w S)

/-- **The machine with branching accepts iff some run of the program reaches an accepting
instruction** (for `n ≥ 1`, at least one block, and if the program only gets stuck at
`stop`). -/
theorem accepts_iff_n (hn : 1 ≤ w.length) (hS : 1 ≤ nb w.length S)
    (hstuck : ∀ d, Relation.ReflTransGen (HRn P ch w S) (d0 I0 dflt) d →
      hstep P w S d = none → P d.ins = .stop) :
    (ntm P ch I0 acc0 dflt accI).AcceptsIn w S ↔
      ∃ d, Relation.ReflTransGen (HRn P ch w S) (d0 I0 dflt) d ∧ d.ins ∈ accI := by
  have hle := pos_le hS (show 0 < w.length + 2 by omega)
  have hp0 : pos w.length 0 0 = 1 := by simp [pos]
  set T0 := tapeC w.length S (fun _ _ => dflt : ℕ → ℕ → Cw) 0 0
  -- the boot steps
  have hb1 : Nx P I0 acc0 dflt accI w S (mkc w S .boot0 0 0 T0) (mkc w S .boot1 1 1 T0) :=
    nx (w := w) (by omega) (by simp [step]) (mvR rfl) (mvR rfl) (Function.update_eq_self _ _).symm
  have hphi : phi (TS := TS) w S (d0 I0 dflt) = mkc w S (.ms I0) 0 1 T0 := by
    simp only [phi, d0, hp0]
    rfl
  have hb2 : Nx P I0 acc0 dflt accI w S (mkc w S .boot1 1 1 T0) (phi w S (d0 I0 dflt)) := by
    have hz : (zN w 1).isRend = false := zN_rend_f w (by omega) (by omega)
    rw [hphi]
    refine nx (w := w) (g := T0 (fn (S + 1) 1)) (di := .left) (dw := .stay) (by omega) ?_
      (mvL (by omega) rfl) (move_fn_stay _ _) (Function.update_eq_self _ _).symm
    simp [step, hz]
  have hnotms : ∀ (q : Q Cw TS Ins) a b T, (∀ I, q ≠ .ms I) →
      ∀ I, (mkc (TS := TS) w S q a b T).state ≠ .ms I := fun q _ _ _ hq I => hq I
  constructor
  · rintro ⟨c, hc, hacc⟩
    rw [ntm_init, init_eq] at hc
    rcases rtg_forced (fun z hz => nn_det (hnotms _ _ _ _ (fun I => by simp)) hz
      (nn_of_nx hb1)) hc with rfl | hc
    · simp [ntm, mkc] at hacc
    rcases rtg_forced (fun z hz => nn_det (hnotms _ _ _ _ (fun I => by simp)) hz
      (nn_of_nx hb2)) hc with rfl | hc
    · simp [ntm, mkc] at hacc
    -- the program states reachable from `d0`
    let D := {d : HS Cw Ins // Relation.ReflTransGen (HRn P ch w S) (d0 I0 dflt) d}
    have key := sound_nd (S := Nn P ch I0 acc0 dflt accI w S) (P := Mid w S)
      (T := fun (a b : D) => HRn P ch w S a.val b.val) (φ := fun a => phi w S a.val)
      (fun x y z hx h1 h2 => nn_det (fun I h => by simp [Mid, h, isMid] at hx) h1 h2)
      (fun a y hy => by
        rcases nn_cases hy with hy | ⟨I, J, hI, hJ, rfl⟩
        · -- a step of the program
          have hns : P a.val.ins ≠ .stop := fun h => phi_stuck (I0 := I0) (acc0 := acc0)
            (dflt := dflt) (accI := accI) h y hy
          obtain ⟨d', hd'⟩ : ∃ d', hstep P w S a.val = some d' := by
            cases hh : hstep P w S a.val with
            | none => exact absurd (hstuck a.val a.property hh) hns
            | some d' => exact ⟨d', rfl⟩
          refine ⟨⟨d', a.property.tail (Or.inl hd')⟩, Or.inl hd', ?_⟩
          rcases det_via_at (fun y z h1 h2 => DTM.next_unique _ h1 h2) (hstep_via hd') hy with
            rfl | ⟨hp, hv⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hp, via_mono hv⟩
        · -- a branch
          have hI' : a.val.ins = I := by
            simp only [phi, mkc] at hI
            exact Q.ms.inj hI
          subst hI'
          refine ⟨⟨⟨J, a.val.j, a.val.F⟩, a.property.tail (Or.inr ⟨J, hJ, rfl⟩)⟩,
            Or.inr ⟨J, hJ, rfl⟩, Or.inl rfl⟩)
      (d₀ := ⟨d0 I0 dflt, .refl⟩) hc (by
        rcases hacc with h | ⟨I, -, h⟩ <;> simp [Mid, h, isMid])
    obtain ⟨d, -, rfl⟩ := key
    refine ⟨d.val, d.property, ?_⟩
    rcases hacc with h | ⟨I, hI, h⟩
    · simp [phi, mkc] at h
    · simp only [phi, mkc, Q.ms.injEq] at h
      rwa [h]
  · rintro ⟨d, hd, hI⟩
    have hc : Relation.ReflTransGen (Nn P ch I0 acc0 dflt accI w S) (phi w S (d0 I0 dflt))
        (phi w S d) := by
      clear hI
      induction hd with
      | refl => exact .refl
      | @tail b c _ hT ih =>
        rcases hT with hT | ⟨J, hJ, rfl⟩
        · exact ih.trans (via_mono (ch := ch) (hstep_via (I0 := I0) (acc0 := acc0)
            (dflt := dflt) (accI := accI) hT)).transGen.to_reflTransGen
        · refine ih.tail ⟨.ms J, .stay, _, .stay, Or.inr ⟨b.ins, J, rfl, hJ, rfl⟩, ?_⟩
          simp only [phi, mkc, move, Function.update_eq_self]
    refine ⟨phi w S d, ?_, Or.inr ⟨d.ins, hI, rfl⟩⟩
    rw [ntm_init, init_eq]
    exact .head (nn_of_nx hb1) (.head (nn_of_nx hb2) hc)

end Automata.Space.BlockProg
