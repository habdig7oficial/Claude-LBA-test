/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.DFAEquivNFA

/-!
# Myhill–Nerode, the half we need: finitely many behaviours give a DFA

Suppose every prefix `u` gets a label `f u` from a **finite** set, and prefixes with the same
label behave the same: `u ++ v ∈ L ↔ u' ++ v ∈ L` for every continuation `v`. Then `L` is
regular (`regular_of_finite_index`).

The DFA is the classical one. Its state after reading `u` is the **quotient**
`quot L u = {v | u ++ v ∈ L}`, the set of continuations that are still accepted. Only
finitely many quotients occur, because the quotient depends only on the label.
-/

namespace Automata.TwoWay

variable {α : Type}

/-- The quotient `u⁻¹ L`: the continuations of `u` that land in `L`. -/
def quot (L : Set (List α)) (u : List α) : Set (List α) := {v | u ++ v ∈ L}

/-- The quotients that actually occur. -/
def Reach (L : Set (List α)) : Type := {Q : Set (List α) // ∃ u, Q = quot L u}

/-- **The quotient DFA.** Reading `a` turns `u⁻¹L` into `(ua)⁻¹L`. -/
def nerode (L : Set (List α)) : DFA α (Reach L) where
  step Q a := ⟨{v | a :: v ∈ Q.val}, by
    obtain ⟨u, hu⟩ := Q.property
    refine ⟨u ++ [a], ?_⟩
    rw [hu]
    ext v
    simp [quot]⟩
  start := ⟨L, [], by ext v; simp [quot]⟩
  accept := {Q | [] ∈ Q.val}

theorem nerode_evalFrom (L : Set (List α)) (Q : Reach L) (w : List α) :
    ((nerode L).evalFrom Q w).val = {v | w ++ v ∈ Q.val} := by
  induction w generalizing Q with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom, ih]
    rfl

theorem nerode_accepts (L : Set (List α)) : (nerode L).accepts = L := by
  ext w
  change [] ∈ ((nerode L).evalFrom _ w).val ↔ w ∈ L
  rw [nerode_evalFrom]
  change w ++ [] ∈ L ↔ w ∈ L
  rw [List.append_nil]

/-- **Finitely many behaviours ⟹ regular.** -/
theorem regular_of_finite_index {L : Set (List α)} {τ : Type} [Finite τ] (f : List α → τ)
    (hf : ∀ u u', f u = f u' → ∀ v, u ++ v ∈ L ↔ u' ++ v ∈ L) : IsDFALanguage L := by
  have hq : ∀ u u', f u = f u' → quot L u = quot L u' := fun u u' h =>
    Set.ext fun v => hf u u' h v
  let g : Set.range f → Reach L := fun t =>
    ⟨quot L (Classical.choose t.property), _, rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨Q, u, rfl⟩
    refine ⟨⟨f u, u, rfl⟩, Subtype.ext ?_⟩
    exact hq _ _ (Classical.choose_spec (⟨u, rfl⟩ : f u ∈ Set.range f))
  have : Finite (Reach L) := Finite.of_surjective g hg
  exact ⟨Reach L, this, nerode L, nerode_accepts L⟩

end Automata.TwoWay
