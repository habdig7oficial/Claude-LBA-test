/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.PassMachine

/-!
# Pass programs: passes in closed form

Most passes we need are **deterministic**, except for a choice made at the start of
the pass and one guessed value per cell. This file describes such machines as
**pass programs** and computes a whole pass in closed form:

* the transducer state before cell `i` is a fold over cells `0, …, i - 1` (`stAt`);
* the new content of cell `i` depends only on that state, the input symbol, the old
  cell and the guess (`out`);
* the pass succeeds iff the final state, read by `fin`, gives a next control state.

`Prog.pass_iff` turns a `Pass` of the compiled pass machine into exactly this
description, so later proofs never need to reason about single cells.
-/

namespace Automata.Space.PassRun

open Automata.LBA (Dir)

/-- A **pass program**. Between passes the machine is in a control state `Ctl`. A pass
first chooses `ch : Ch`, then runs the transducer `f` with state `S`, reading one guess
`g : G` per cell. At the end, `fin` gives the next control state, or `none` (the pass fails). -/
structure Prog (α C Ctl Ch S G : Type) where
  init : Ctl → Ch → S
  f : Ctl → Ch → S → InSym α → C → G → S × C
  fin : Ctl → Ch → S → Option Ctl
  start : Ctl
  accept : Set Ctl
  blank : C
  wl : C
  wr : C

/-- Control states of the compiled pass machine: between passes (`bd`) or inside one (`md`). -/
inductive Q (Ctl Ch S : Type)
  | bd (c : Ctl)
  | md (c : Ctl) (ch : Ch) (s : S)

variable {α C Ctl Ch S G : Type} (P : Prog α C Ctl Ch S G)

namespace Prog

/-- The pass machine of a pass program. -/
def toPM : PM α C (Q Ctl Ch S) where
  blank := P.blank
  wl := P.wl
  wr := P.wr
  δ q x cell := match q with
    | .bd c => {y | ∃ ch g, y = (.md c ch (P.f c ch (P.init c ch) x cell g).1,
        (P.f c ch (P.init c ch) x cell g).2)}
    | .md c ch s => {y | ∃ g, y.2 = (P.f c ch s x cell g).2 ∧
        (if x.isRend then ∃ c', P.fin c ch (P.f c ch s x cell g).1 = some c' ∧ y.1 = .bd c'
          else y.1 = .md c ch (P.f c ch s x cell g).1)}
  start := .bd P.start
  accept := {q | ∃ c ∈ P.accept, q = .bd c}

variable (w : List α) (c : Ctl) (ch : Ch) (T : Fin (w.length + 2) → C)
  (g : Fin (w.length + 2) → G)

/-- The transducer state before cell `i`. -/
def stAt : ℕ → S
  | 0 => P.init c ch
  | i + 1 => if h : i < w.length + 2 then
      (P.f c ch (stAt i) (inputAt w ⟨i, h⟩) (T ⟨i, h⟩) (g ⟨i, h⟩)).1 else stAt i

/-- The new content of cell `i`. -/
def out (i : Fin (w.length + 2)) : C :=
  (P.f c ch (P.stAt w c ch T g i) (inputAt w i) (T i) (g i)).2

/-- The tape after the first `i` cells are processed. -/
def mix (i : ℕ) : Fin (w.length + 2) → C := fun j => if (j : ℕ) < i then P.out w c ch T g j else T j

/-- The result of a pass: the next control state, if the pass succeeds. -/
def result : Option Ctl := P.fin c ch (P.stAt w c ch T g (w.length + 2))

/-- **One pass, in closed form.** -/
def Macro (a b : Ctl × (Fin (w.length + 2) → C)) : Prop :=
  ∃ ch g, P.result w a.1 ch a.2 g = some b.1 ∧ b.2 = P.out w a.1 ch a.2 g

variable {P w c ch T g}

theorem stAt_succ {i : ℕ} (h : i < w.length + 2) :
    P.stAt w c ch T g (i + 1) =
      (P.f c ch (P.stAt w c ch T g i) (inputAt w ⟨i, h⟩) (T ⟨i, h⟩) (g ⟨i, h⟩)).1 := by
  simp [stAt, h]

/-- The state before cell `i` only depends on the guesses at cells `< i`. -/
theorem stAt_congr {g g' : Fin (w.length + 2) → G} :
    ∀ i, (∀ j : Fin (w.length + 2), (j : ℕ) < i → g j = g' j) →
      P.stAt w c ch T g i = P.stAt w c ch T g' i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    by_cases hi : i < w.length + 2
    · rw [stAt_succ hi, stAt_succ hi, ih (fun j hj => h j (by omega)), h ⟨i, hi⟩ (by simp)]
    · simp only [stAt, hi, dite_false]
      exact ih (fun j hj => h j (by omega))

theorem out_congr {g g' : Fin (w.length + 2) → G} (i : Fin (w.length + 2))
    (h : ∀ j : Fin (w.length + 2), (j : ℕ) ≤ i → g j = g' j) :
    P.out w c ch T g i = P.out w c ch T g' i := by
  simp only [out]
  rw [stAt_congr i (fun j hj => h j hj.le), h i le_rfl]

theorem mix_zero : P.mix w c ch T g 0 = T := by
  funext j; simp [mix]

theorem mix_succ (i : ℕ) (hi : i < w.length + 2) :
    Function.update (P.mix w c ch T g i) ⟨i, hi⟩ (P.out w c ch T g ⟨i, hi⟩) =
      P.mix w c ch T g (i + 1) := by
  funext j
  rw [Function.update_apply]
  split_ifs with hj
  · subst hj; simp [mix]
  · have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    simp only [mix]
    split_ifs <;> first | rfl | omega

theorem mix_at (i : ℕ) (hi : i < w.length + 2) : P.mix w c ch T g i ⟨i, hi⟩ = T ⟨i, hi⟩ := by
  simp [mix]

theorem mix_full : P.mix w c ch T g (w.length + 2) = P.out w c ch T g := by
  funext j; simp [mix, j.isLt]

/-! ## A pass is a `Macro` step -/

/-- **Soundness:** a partial pass of the compiled machine is described by `stAt` and `mix`. -/
theorem sweep_md {c : Ctl} {T₀ : Fin (w.length + 2) → C} :
    ∀ {i : ℕ} {q : Q Ctl Ch S} {T : Fin (w.length + 2) → C},
    P.toPM.Sweep w (.bd c) T₀ i q T → 1 ≤ i →
    ∃ ch g, (i ≤ w.length + 1 → q = .md c ch (P.stAt w c ch T₀ g i) ∧
        T = P.mix w c ch T₀ g i) ∧
      (i = w.length + 2 → ∃ c', P.result w c ch T₀ g = some c' ∧ q = .bd c' ∧
        T = P.out w c ch T₀ g) := by
  intro i q T h
  induction h with
  | zero => intro h; omega
  | @cell i q p T cc hi hS hδ ih =>
    intro _
    by_cases hi0 : i = 0
    · -- the first cell: the pass starts here
      subst hi0
      cases hS
      obtain ⟨ch, g0, hy⟩ := hδ
      simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      refine ⟨ch, fun _ => g0, fun _ => ⟨?_, ?_⟩, fun h => absurd h (by omega)⟩
      · simp [stAt, hi]
      · rw [← mix_succ 0 hi, mix_zero]
        rfl
    · obtain ⟨ch, g, h1, -⟩ := ih (by omega)
      obtain ⟨rfl, rfl⟩ := h1 (by omega)
      obtain ⟨g0, hc2, hq⟩ := hδ
      -- use the guess `g0` at cell `i`
      let g' := Function.update g ⟨i, hi⟩ g0
      have hst : P.stAt w c ch T₀ g' i = P.stAt w c ch T₀ g i :=
        stAt_congr i (fun j hj => by
          simp only [g']; rw [Function.update_of_ne (fun h => by rw [h] at hj; simp at hj)])
      have hmix : P.mix w c ch T₀ g' i = P.mix w c ch T₀ g i := by
        funext j; simp only [mix]
        split_ifs with hj
        · exact out_congr j (fun k hk => by
            simp only [g']
            rw [Function.update_of_ne (fun h => by rw [h] at hk; simp at hk; omega)])
        · rfl
      have hf : P.f c ch (P.stAt w c ch T₀ g' i) (inputAt w ⟨i, hi⟩) (T₀ ⟨i, hi⟩) (g' ⟨i, hi⟩) =
          P.f c ch (P.stAt w c ch T₀ g i) (inputAt w ⟨i, hi⟩)
            (P.mix w c ch T₀ g i ⟨i, hi⟩) g0 := by
        rw [hst, mix_at]; simp [g']
      refine ⟨ch, g', fun hle => ⟨?_, ?_⟩, fun heq => ?_⟩
      · have hnr : (inputAt w ⟨i, hi⟩).isRend = false := by
          cases h : (inputAt w ⟨i, hi⟩).isRend
          · rfl
          · have := (inputAt_isRend w _).mp h; simp at this; omega
        simp only [hnr, Bool.false_eq_true, ite_false] at hq
        rw [hq, stAt_succ hi, hf]
      · rw [← mix_succ i hi, hmix]
        congr 1
        change (p, cc).2 = _
        rw [hc2]
        exact (congrArg Prod.snd hf).symm
      · have hr : (inputAt w ⟨i, hi⟩).isRend = true := (inputAt_isRend w _).mpr (by simp; omega)
        simp only [hr, ite_true] at hq
        obtain ⟨c', hfin, hq⟩ := hq
        refine ⟨c', ?_, hq, ?_⟩
        · rw [result, ← heq, stAt_succ hi, hf, hfin]
        · have hm : P.mix w c ch T₀ g' (i + 1) = P.out w c ch T₀ g' := by
            rw [heq]; exact mix_full
          rw [← hm, ← mix_succ i hi, hmix]
          congr 1
          change (p, cc).2 = _
          rw [hc2]
          exact (congrArg Prod.snd hf).symm

/-- **Completeness:** a `Macro` step is a pass of the compiled machine. -/
theorem sweep_of (ch : Ch) (g : Fin (w.length + 2) → G) (c : Ctl)
    (T₀ : Fin (w.length + 2) → C) :
    ∀ i, 1 ≤ i → i ≤ w.length + 1 →
      P.toPM.Sweep w (.bd c) T₀ i (.md c ch (P.stAt w c ch T₀ g i)) (P.mix w c ch T₀ g i) := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro _ hle
    have hi : i < w.length + 2 := by omega
    by_cases hi0 : i = 0
    · subst hi0
      rw [← mix_succ 0 hi, mix_zero]
      refine .cell hi .zero ⟨ch, g ⟨0, hi⟩, ?_⟩
      simp [stAt, hi, out]
    · have hS := ih (by omega) (by omega)
      have hnr : (inputAt w ⟨i, hi⟩).isRend = false := by
        cases h : (inputAt w ⟨i, hi⟩).isRend
        · rfl
        · have := (inputAt_isRend w _).mp h; simp at this; omega
      rw [← mix_succ i hi]
      refine .cell hi hS ⟨g ⟨i, hi⟩, ?_, ?_⟩
      · simp [out, mix_at]
      · simp only [hnr, Bool.false_eq_true, ite_false]
        rw [stAt_succ hi, mix_at]

/-- **A pass of the compiled machine, from a control state, is exactly a `Macro` step.** -/
theorem pass_iff (c : Ctl) (T₀ : Fin (w.length + 2) → C) (q : Q Ctl Ch S)
    (T : Fin (w.length + 2) → C) :
    P.toPM.Pass w (.bd c, T₀) (q, T) ↔ ∃ c', q = .bd c' ∧ P.Macro w (c, T₀) (c', T) := by
  constructor
  · intro h
    obtain ⟨ch, g, -, h2⟩ := sweep_md h (by omega)
    obtain ⟨c', hres, rfl, rfl⟩ := h2 rfl
    exact ⟨c', rfl, ch, g, hres, rfl⟩
  · rintro ⟨c', rfl, ch, g, hres, rfl⟩
    have hS := sweep_of (P := P) ch g c T₀ (w.length + 1) (by omega) le_rfl
    have hi : w.length + 1 < w.length + 2 := by omega
    have hr : (inputAt w ⟨w.length + 1, hi⟩).isRend = true := (inputAt_isRend w _).mpr rfl
    change P.toPM.Sweep w (.bd c) T₀ (w.length + 1 + 1) (.bd c') (P.out w c ch T₀ g)
    rw [← mix_full, ← mix_succ _ hi]
    refine .cell hi hS ⟨g ⟨w.length + 1, hi⟩, ?_, ?_⟩
    · simp [out, mix_at]
    · simp only [hr, ite_true]
      refine ⟨c', ?_, rfl⟩
      rw [mix_at, ← stAt_succ hi]
      exact hres

/-- **The language of a pass program:** reachability by `Macro` steps. -/
theorem accepts_iff : w ∈ P.toPM.Accepts ↔
    ∃ c T, Relation.ReflTransGen (P.Macro w) (P.start, P.toPM.initTape w) (c, T) ∧
      c ∈ P.accept := by
  -- every pass from a control state ends in a control state
  have key : ∀ b, Relation.ReflTransGen (P.toPM.Pass w) (P.toPM.start, P.toPM.initTape w) b →
      ∃ c, b.1 = .bd c ∧
        Relation.ReflTransGen (P.Macro w) (P.start, P.toPM.initTape w) (c, b.2) := by
    intro b h
    induction h with
    | refl => exact ⟨P.start, rfl, .refl⟩
    | @tail b1 b2 _ hp ih =>
      obtain ⟨c, hc, hr⟩ := ih
      obtain ⟨qa, Ta⟩ := b1
      simp only at hc
      subst hc
      obtain ⟨c', hq, hm⟩ := (pass_iff c Ta _ _).mp hp
      exact ⟨c', hq, hr.tail hm⟩
  constructor
  · rintro ⟨q, T, hR, hq⟩
    obtain ⟨c, hc, hr⟩ := key (q, T) hR
    simp only at hc
    subst hc
    obtain ⟨c', hc', heq⟩ := hq
    injection heq with h
    subst h
    exact ⟨_, T, hr, hc'⟩
  · rintro ⟨c, T, hr, hc⟩
    refine ⟨.bd c, T, ?_, c, hc, rfl⟩
    have : ∀ b, Relation.ReflTransGen (P.Macro w) (P.start, P.toPM.initTape w) b →
        P.toPM.Reach w (.bd b.1) b.2 := by
      intro b hb
      induction hb with
      | refl => exact .refl
      | tail _ hm ih => exact ih.tail ((pass_iff _ _ _ _).mpr ⟨_, rfl, hm⟩)
    exact this _ hr

end Prog

end Automata.Space.PassRun
