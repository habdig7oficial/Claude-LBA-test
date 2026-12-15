/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.PassRun

/-!
# Reading off the fold state of a pass

Most fields of a pass's fold state are of a few simple kinds: an "or" over the cells seen so
far, an "and" over them, a copy of something read at the previous cell, or a field the pass
does not touch. Each kind has a closed form, proven here once for all pass programs.
-/

namespace Automata.Space.PassRun.Prog

variable {α C Ctl Ch S G : Type} {P : Prog α C Ctl Ch S G} {w : List α} {c : Ctl} {ch : Ch}
  {T : Fin (w.length + 2) → C} {g : Fin (w.length + 2) → G}

/-- An "or" field: is there a cell before `i` where `F` holds? -/
theorem stAt_or (π : S → Bool) (F : InSym α → C → G → Bool)
    (hf : ∀ s x t b, π (P.f c ch s x t b).1 = (π s || F x t b)) :
    ∀ i ≤ w.length + 2, π (P.stAt w c ch T g i) = (π (P.init c ch) ||
      decide (∃ j : Fin (w.length + 2), (j : ℕ) < i ∧ F (inputAt w j) (T j) (g j) = true)) := by
  intro i
  induction i with
  | zero => intro _; simp [stAt]
  | succ i ih =>
    intro hi
    rw [stAt_succ (by omega), hf, ih (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((h | ⟨j, hj, hF⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, hF⟩
      · exact Or.inr ⟨⟨i, by omega⟩, by simp, h⟩
    · rintro (h | ⟨j, hj, hF⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hji : (j : ℕ) < i
        · exact Or.inl (Or.inr ⟨j, hji, hF⟩)
        · have : j = ⟨i, by omega⟩ := Fin.ext (by simp only; omega)
          rw [this] at hF
          exact Or.inr hF

/-- An "and" field: does `F` hold at every cell before `i`? -/
theorem stAt_and (π : S → Bool) (F : InSym α → C → G → Bool)
    (hf : ∀ s x t b, π (P.f c ch s x t b).1 = (π s && F x t b)) :
    ∀ i ≤ w.length + 2, π (P.stAt w c ch T g i) = (π (P.init c ch) &&
      decide (∀ j : Fin (w.length + 2), (j : ℕ) < i → F (inputAt w j) (T j) (g j) = true)) := by
  intro i
  induction i with
  | zero => intro _; simp [stAt]
  | succ i ih =>
    intro hi
    rw [stAt_succ (by omega), hf, ih (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h0, h⟩, hF⟩
      refine ⟨h0, fun j hj => ?_⟩
      by_cases hji : (j : ℕ) < i
      · exact h j hji
      · have : j = ⟨i, by omega⟩ := Fin.ext (by simp only; omega)
        rw [this]
        exact hF
    · rintro ⟨h0, h⟩
      exact ⟨⟨h0, fun j hj => h j (by omega)⟩, h ⟨i, by omega⟩ (by simp)⟩

/-- A field that only remembers the last cell. -/
theorem stAt_last {D : Type} (π : S → D) (F : InSym α → C → G → D)
    (hf : ∀ s x t b, π (P.f c ch s x t b).1 = F x t b) (i : ℕ) (hi : i < w.length + 2) :
    π (P.stAt w c ch T g (i + 1)) = F (inputAt w ⟨i, hi⟩) (T ⟨i, hi⟩) (g ⟨i, hi⟩) := by
  rw [stAt_succ hi, hf]

/-- A field that the pass never changes. -/
theorem stAt_keep {D : Type} (π : S → D) (hf : ∀ s x t b, π (P.f c ch s x t b).1 = π s) :
    ∀ i, π (P.stAt w c ch T g i) = π (P.init c ch) := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases hi : i < w.length + 2
    · rw [stAt_succ hi, hf, ih]
    · simp only [stAt, hi, dite_false]
      exact ih

/-- The value a "last cell" field holds when cell `j` is processed. -/
def prevVal {D : Type} (d₀ : D) (R : InSym α → C → G → D) (j : Fin (w.length + 2)) : D :=
  if h : (j : ℕ) = 0 then d₀ else
    R (inputAt w ⟨j - 1, by omega⟩) (T ⟨j - 1, by omega⟩) (g ⟨j - 1, by omega⟩)

/-- An "and" field whose test also reads a "last cell" field `ρ`. -/
theorem stAt_and_prev {D : Type} (π : S → Bool) (ρ : S → D) (R : InSym α → C → G → D)
    (F : D → InSym α → C → G → Bool)
    (hρ : ∀ s x t b, ρ (P.f c ch s x t b).1 = R x t b)
    (hπ : ∀ s x t b, π (P.f c ch s x t b).1 = (π s && F (ρ s) x t b)) :
    ∀ i ≤ w.length + 2, π (P.stAt w c ch T g i) = (π (P.init c ch) &&
      decide (∀ j : Fin (w.length + 2), (j : ℕ) < i →
        F (prevVal (T := T) (g := g) (ρ (P.init c ch)) R j) (inputAt w j) (T j) (g j) = true)) := by
  have hv : ∀ (j : Fin (w.length + 2)), ρ (P.stAt w c ch T g j) =
      prevVal (T := T) (g := g) (ρ (P.init c ch)) R j := by
    intro j
    unfold prevVal
    split_ifs with h
    · rw [h]; rfl
    · obtain ⟨i, hi⟩ : ∃ i, (j : ℕ) = i + 1 := ⟨j - 1, by omega⟩
      have hi' : i < w.length + 2 := by omega
      have e : (⟨(j : ℕ) - 1, by omega⟩ : Fin (w.length + 2)) = ⟨i, hi'⟩ :=
        Fin.ext (by simp only; omega)
      rw [e, show P.stAt w c ch T g j = P.stAt w c ch T g (i + 1) by rw [hi], stAt_succ hi', hρ]
  intro i
  induction i with
  | zero => intro _; simp [stAt]
  | succ i ih =>
    intro hi
    have hv' := hv ⟨i, by omega⟩
    rw [stAt_succ (by omega), hπ, ih (by omega), hv']
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h0, h⟩, hF⟩
      refine ⟨h0, fun j hj => ?_⟩
      by_cases hji : (j : ℕ) < i
      · exact h j hji
      · have : j = ⟨i, by omega⟩ := Fin.ext (by simp only; omega)
        rw [this]
        exact hF
    · rintro ⟨h0, h⟩
      exact ⟨⟨h0, fun j hj => h j (by omega)⟩, h ⟨i, by omega⟩ (by simp)⟩

end Automata.Space.PassRun.Prog
