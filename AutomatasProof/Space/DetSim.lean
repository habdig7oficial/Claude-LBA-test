/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import Mathlib.Logic.Relation

/-!
# Simulating one machine step by many steps (deterministic case)

Machine constructions often simulate **one** step of a machine `D` by **several**
steps of a machine `E` (for example: walk to the end of the tape, check something,
walk back). Proving such a simulation correct has two halves:

* **Completeness** (`complete`): if `D` reaches `d`, then `E` reaches the image `φ d`.
  This is easy: chain the paths `φ d ⟶⁺ φ d'`.
* **Soundness** (`sound`): every configuration of `E` that is *not* an intermediate
  one is the image `φ d` of a configuration `d` reachable by `D`. This is the hard
  half in general, because `E` might wander off somewhere else.

When `E` is **deterministic**, soundness comes almost for free. `E` has only one
run, so if each macro-step `φ d ⟶⁺ φ d'` passes only through *intermediate*
configurations (marked by a predicate `P`), the run of `E` can never leave the
chain of milestones `φ d₀, φ d₁, φ d₂, …`. If `D` halts, `E` must halt too
(possibly after some intermediate steps).

This file proves that principle once and for all, for arbitrary relations.
-/

namespace Automata.Space.DetSim

variable {C : Type} (S : C → C → Prop) (P : C → Prop)

/-- `Via S P x z`: a path of **at least one** `S`-step from `x` to `z`, whose
*intermediate* configurations (not `x`, not `z`) all satisfy `P`. -/
inductive Via : C → C → Prop
  | single {x z : C} : S x z → Via x z
  | cons {x y z : C} : S x y → P y → Via y z → Via x z

variable {S P}

/-- Glue two `Via` paths at a point satisfying `P`. -/
theorem Via.trans {x y z : C} : Via S P x y → P y → Via S P y z → Via S P x z := by
  intro h1
  induction h1 with
  | single h => intro hy h2; exact .cons h hy h2
  | cons h hp _ ih => intro hy h2; exact .cons h hp (ih hy h2)

/-- Prepend one step whose target satisfies `P`. -/
theorem Via.head {x y z : C} (h : S x y) (hy : P y) (h2 : Via S P y z) : Via S P x z :=
  .cons h hy h2

/-- A `Via` path is in particular a path. -/
theorem Via.transGen {x z : C} (h : Via S P x z) : Relation.TransGen S x z := by
  induction h with
  | single h => exact .single h
  | cons h _ _ ih => exact .head h ih

/-- In a deterministic system, the first step of a `Via` path is forced. -/
theorem det_via (hdet : ∀ x y z, S x y → S x z → y = z) {x y z : C}
    (hv : Via S P x z) (hs : S x y) : y = z ∨ (P y ∧ Via S P y z) := by
  cases hv with
  | single h => exact Or.inl (hdet _ _ _ hs h)
  | cons h hp hv' =>
    obtain rfl := hdet _ _ _ hs h
    exact Or.inr ⟨hp, hv'⟩

variable {D : Type} {T : D → D → Prop} {φ : D → C}

/-- **Completeness.** If each step `d ⟶ d'` of `D` is simulated by a path
`φ d ⟶⁺ φ d'` of `E`, then every run of `D` is followed by `E`. -/
theorem complete (hstep : ∀ d d', T d d' → Via S P (φ d) (φ d'))
    {d₀ d : D} (h : Relation.ReflTransGen T d₀ d) :
    Relation.ReflTransGen S (φ d₀) (φ d) := by
  induction h with
  | refl => exact .refl
  | tail _ hT ih => exact ih.trans (hstep _ _ hT).transGen.to_reflTransGen

/-- **Soundness for deterministic simulators.** Assume:

* `E` (relation `S`) is deterministic;
* each step `d ⟶ d'` of `D` is simulated by a `Via` path `φ d ⟶⁺ φ d'`;
* if `D` is stuck at `d`, then `E` gets stuck too: either at `φ d` itself, or at
  an intermediate configuration `z` reached from `φ d` by a `Via` path.

Then every non-intermediate configuration that `E` reaches from `φ d₀` is a
milestone `φ d`, for some `d` that `D` reaches from `d₀`. -/
theorem sound (hdet : ∀ x y z, S x y → S x z → y = z)
    (hstep : ∀ d d', T d d' → Via S P (φ d) (φ d'))
    (hhalt : ∀ d, (∀ d', ¬ T d d') →
      ∃ z, (z = φ d ∨ (Via S P (φ d) z ∧ P z)) ∧ ∀ y, ¬ S z y)
    {d₀ : D} {y : C} (hy : Relation.ReflTransGen S (φ d₀) y) (hny : ¬ P y) :
    ∃ d, Relation.ReflTransGen T d₀ d ∧ y = φ d := by
  -- Invariant: every reachable `c` is a milestone, or lies on the path to the
  -- next milestone, or lies on the final path into a stuck configuration.
  have key : ∀ c, Relation.ReflTransGen S (φ d₀) c → ∃ d, Relation.ReflTransGen T d₀ d ∧
      (c = φ d ∨ (P c ∧ ∃ d', T d d' ∧ Via S P c (φ d')) ∨
        (P c ∧ ∃ z, (∀ y, ¬ S z y) ∧ P z ∧ (c = z ∨ Via S P c z))) := by
    intro c hc
    induction hc with
    | refl => exact ⟨d₀, .refl, Or.inl rfl⟩
    | @tail b c' _ hs ih =>
      obtain ⟨d, hd, h | ⟨_, d', hT, hv⟩ | ⟨_, z, hz, hpz, hcz⟩⟩ := ih
      · -- at a milestone
        subst h
        by_cases hex : ∃ d', T d d'
        · obtain ⟨d', hT⟩ := hex
          rcases det_via hdet (hstep d d' hT) hs with rfl | ⟨hp', hv'⟩
          · exact ⟨d', hd.tail hT, Or.inl rfl⟩
          · exact ⟨d, hd, Or.inr (Or.inl ⟨hp', d', hT, hv'⟩)⟩
        · have hex' : ∀ d', ¬ T d d' := fun d' h => hex ⟨d', h⟩
          obtain ⟨z, hz | ⟨hvz, hpz⟩, hnz⟩ := hhalt d hex'
          · subst hz; exact absurd hs (hnz _)
          · rcases det_via hdet hvz hs with rfl | ⟨hp', hv'⟩
            · exact ⟨d, hd, Or.inr (Or.inr ⟨hpz, _, hnz, hpz, Or.inl rfl⟩)⟩
            · exact ⟨d, hd, Or.inr (Or.inr ⟨hp', z, hnz, hpz, Or.inr hv'⟩)⟩
      · -- on the way to the next milestone
        rcases det_via hdet hv hs with rfl | ⟨hp', hv'⟩
        · exact ⟨d', hd.tail hT, Or.inl rfl⟩
        · exact ⟨d, hd, Or.inr (Or.inl ⟨hp', d', hT, hv'⟩)⟩
      · -- on the way into a stuck configuration
        rcases hcz with rfl | hvz
        · exact absurd hs (hz _)
        · rcases det_via hdet hvz hs with rfl | ⟨hp', hv'⟩
          · exact ⟨d, hd, Or.inr (Or.inr ⟨hpz, _, hz, hpz, Or.inl rfl⟩)⟩
          · exact ⟨d, hd, Or.inr (Or.inr ⟨hp', z, hz, hpz, Or.inr hv'⟩)⟩
  obtain ⟨d, hd, h | ⟨hp, -⟩ | ⟨hp, -⟩⟩ := key y hy
  · exact ⟨d, hd, h⟩
  · exact absurd hp hny
  · exact absurd hp hny

/-! ## Nondeterministic simulators

The same idea works when `E` is **nondeterministic at the milestones only**. At a
milestone `φ d`, `E` chooses a step of `D`. From there on it is deterministic, and
it follows the chosen macro-step to its end `φ d'`. -/

/-- If `x` has at most one successor, the first step of a `Via` path from `x` is forced. -/
theorem det_via_at {x y z : C} (hdet : ∀ y z, S x y → S x z → y = z)
    (hv : Via S P x z) (hs : S x y) : y = z ∨ (P y ∧ Via S P y z) := by
  cases hv with
  | single h => exact Or.inl (hdet _ _ hs h)
  | cons h hp hv' =>
    obtain rfl := hdet _ _ hs h
    exact Or.inr ⟨hp, hv'⟩

/-- **Soundness for simulators that guess only at milestones.** Assume:
* every intermediate configuration (satisfying `P`) has at most one successor;
* every step out of a milestone `φ d` commits to a step `d ⟶ d'` of `D`. It
  either lands on `φ d'` at once, or it lands on an intermediate configuration from
  which a `Via` path leads to `φ d'`.

Then every non-intermediate configuration that `E` reaches from `φ d₀` is a
milestone `φ d`, for some `d` that `D` reaches from `d₀`. -/
theorem sound_nd (hdetP : ∀ x y z, P x → S x y → S x z → y = z)
    (hmile : ∀ d y, S (φ d) y → ∃ d', T d d' ∧ (y = φ d' ∨ (P y ∧ Via S P y (φ d'))))
    {d₀ : D} {y : C} (hy : Relation.ReflTransGen S (φ d₀) y) (hny : ¬ P y) :
    ∃ d, Relation.ReflTransGen T d₀ d ∧ y = φ d := by
  have key : ∀ c, Relation.ReflTransGen S (φ d₀) c → ∃ d, Relation.ReflTransGen T d₀ d ∧
      (c = φ d ∨ (P c ∧ ∃ d', T d d' ∧ Via S P c (φ d'))) := by
    intro c hc
    induction hc with
    | refl => exact ⟨d₀, .refl, Or.inl rfl⟩
    | @tail b c' _ hs ih =>
      obtain ⟨d, hd, h | ⟨hp, d', hT, hv⟩⟩ := ih
      · subst h
        obtain ⟨d', hT, rfl | ⟨hp', hv'⟩⟩ := hmile d c' hs
        · exact ⟨d', hd.tail hT, Or.inl rfl⟩
        · exact ⟨d, hd, Or.inr ⟨hp', d', hT, hv'⟩⟩
      · rcases det_via_at (hdetP b · · hp) hv hs with rfl | ⟨hp', hv'⟩
        · exact ⟨d', hd.tail hT, Or.inl rfl⟩
        · exact ⟨d, hd, Or.inr ⟨hp', d', hT, hv'⟩⟩
  obtain ⟨d, hd, h | ⟨hp, -⟩⟩ := key y hy
  · exact ⟨d, hd, h⟩
  · exact absurd hp hny

end Automata.Space.DetSim
