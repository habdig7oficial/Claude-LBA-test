/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import Mathlib.Logic.Relation

/-!
# B2 / M2(b): saturation — what can reach a regular set of stack configurations

A **pushdown system** (`PDS Q Z`) has rules `(p, X) → (r, Ys)`: in state `p` with `X` on top,
replace `X` by the word `Ys` and go to `r`. Configurations are pairs `(p, γ)` (stack `γ`,
top first). Input does not matter here: a PDA's moves reading letters from a chosen set give
a pushdown system.

**Regular sets of configurations** are given by a finite automaton over stack symbols whose
start states include the control states: `(p, γ)` is in the set if a path labelled `γ` leads
from `p` to a final state (`inl p` below; other automaton states are `inr s`).

**Theorem (`sat_iff`, Büchi 1964; Bouajjani–Esparza–Maler 1997).** The configurations from
which the system can reach the set are recognized by the **saturated** automaton `Sat`, which
adds an edge `p —X→ t` whenever a rule `(p, X) → (r, Ys)` exists and `r —Ys→* t` is already a
path. The result is again a finite automaton on the same states, so the set is **regular**.

`Sat` is defined inductively, together with its paths (`SatPath`), so no fixpoint iteration
is needed. The standard assumption is that the given automaton has **no edges into control
states** (`NoIn`).
-/

namespace Automata.CFG

open Relation

/-- A pushdown system. -/
structure PDS (Q Z : Type) where
  rules : Q → Z → Set (Q × List Z)

namespace PDS

variable {Q Z S : Type} (P : PDS Q Z)

/-- One step. -/
inductive Step : Q × List Z → Q × List Z → Prop
  | mk {p r : Q} {X : Z} {Ys γ : List Z} (h : (r, Ys) ∈ P.rules p X) :
      Step (p, X :: γ) (r, Ys ++ γ)

/-- Reachability. -/
abbrev Reach : Q × List Z → Q × List Z → Prop := ReflTransGen P.Step

/-- Paths of an automaton with edge relation `δ`. -/
inductive Path (δ : Q ⊕ S → Z → Q ⊕ S → Prop) : Q ⊕ S → List Z → Q ⊕ S → Prop
  | nil (s : Q ⊕ S) : Path δ s [] s
  | cons {s u t : Q ⊕ S} {X : Z} {γ : List Z} (h : δ s X u) (hp : Path δ u γ t) :
      Path δ s (X :: γ) t

variable (δ : Q ⊕ S → Z → Q ⊕ S → Prop)

mutual
/-- **The saturated edges.** -/
inductive Sat : Q ⊕ S → Z → Q ⊕ S → Prop
  | base {s t : Q ⊕ S} {X : Z} (h : δ s X t) : Sat s X t
  | rule {p r : Q} {X : Z} {Ys : List Z} {t : Q ⊕ S} (h : (r, Ys) ∈ P.rules p X)
      (hp : SatPath (.inl r) Ys t) : Sat (.inl p) X t
/-- Paths over saturated edges. -/
inductive SatPath : Q ⊕ S → List Z → Q ⊕ S → Prop
  | nil (s : Q ⊕ S) : SatPath s [] s
  | cons {s u t : Q ⊕ S} {X : Z} {γ : List Z} (h : Sat s X u) (hp : SatPath u γ t) :
      SatPath s (X :: γ) t
end

/-- No edge of `δ` enters a control state. -/
def NoIn : Prop := ∀ s X p, ¬ δ s X (.inl p)

variable {P δ}

/-! ## Basic facts -/

theorem Step.frame {c d : Q × List Z} (h : P.Step c d) (γ : List Z) :
    P.Step (c.1, c.2 ++ γ) (d.1, d.2 ++ γ) := by
  rcases h with ⟨h⟩
  simpa using Step.mk (γ := _ ++ γ) h

theorem Reach.frame {p q : Q} {α β : List Z} (h : P.Reach (p, α) (q, β)) (γ : List Z) :
    P.Reach (p, α ++ γ) (q, β ++ γ) := by
  generalize hc : ((p, α) : Q × List Z) = c at h
  generalize hd : ((q, β) : Q × List Z) = d at h
  induction h generalizing q β with
  | refl => subst hc; cases hd; exact .refl
  | tail _ hs ih =>
    subst hd
    exact (ih rfl).tail (by simpa using hs.frame γ)

theorem Path.append {s u t : Q ⊕ S} {α β : List Z} (h1 : Path δ s α u) (h2 : Path δ u β t) :
    Path δ s (α ++ β) t := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h (ih h2)

theorem SatPath.append {s u t : Q ⊕ S} {α β : List Z} (h1 : SatPath P δ s α u)
    (h2 : SatPath P δ u β t) : SatPath P δ s (α ++ β) t := by
  induction α generalizing s with
  | nil => cases h1; exact h2
  | cons X α ih =>
    rcases h1 with _ | ⟨h, hp⟩
    exact .cons h (ih hp)

theorem SatPath.split {s t : Q ⊕ S} : ∀ {α β : List Z}, SatPath P δ s (α ++ β) t →
    ∃ u, SatPath P δ s α u ∧ SatPath P δ u β t
  | [], _, h => ⟨s, .nil s, h⟩
  | X :: α, β, h => by
    rcases h with _ | ⟨h, hp⟩
    obtain ⟨u, h1, h2⟩ := SatPath.split (α := α) hp
    exact ⟨u, .cons h h1, h2⟩

theorem SatPath.of_path {s t : Q ⊕ S} {γ : List Z} (h : Path δ s γ t) : SatPath P δ s γ t := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (.base h) ih

/-- A non-empty path enters its end through an edge. -/
theorem Path.last : ∀ {s t : Q ⊕ S} {X : Z} {γ : List Z}, Path δ s (X :: γ) t →
    ∃ u Y, δ u Y t
  | s, _, X, [], h => by
    rcases h with _ | ⟨h1, hp⟩
    cases hp
    exact ⟨s, X, h1⟩
  | _, _, _, _ :: _, h => by
    rcases h with _ | ⟨_, hp⟩
    exact Path.last hp

/-- A path of `δ` that ends in a control state is empty. -/
theorem Path.into_inl (hδ : NoIn δ) {s : Q ⊕ S} {γ : List Z} {q : Q}
    (h : Path δ s γ (.inl q)) : γ = [] ∧ s = .inl q := by
  cases γ with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons X γ =>
    obtain ⟨u, Y, he⟩ := Path.last h
    exact absurd he (hδ _ _ _)

/-! ## Soundness -/

/-- What a saturated path from `s` reading `γ` stands for: from a control state, the system
moves to a configuration with a `δ`-path; from another state, a `δ`-path directly. -/
def Conv (P : PDS Q Z) : Q ⊕ S → List Z → Q ⊕ S → List Z → Prop
  | .inl p, γ, .inl p', γ' => P.Reach (p, γ) (p', γ')
  | .inl _, _, .inr _, _ => False
  | .inr s, γ, s', γ' => s' = .inr s ∧ γ' = γ

/-- From a non-control state, saturated edges are edges of `δ` and stay outside control states. -/
theorem sat_inr {x : S} {X : Z} {u : Q ⊕ S} (h : Sat P δ (.inr x) X u) :
    δ (.inr x) X u := by
  rcases h with ⟨h⟩
  exact h

theorem satPath_inr (hδ : NoIn δ) : ∀ {x : S} {γ : List Z} {t : Q ⊕ S},
    SatPath P δ (.inr x) γ t → Path δ (.inr x) γ t
  | _, [], _, h => by cases h; exact .nil _
  | x, X :: γ, t, h => by
    rcases h with _ | ⟨h, hp⟩
    have he := sat_inr h
    rename_i u
    cases u with
    | inl q => exact absurd he (hδ _ _ _)
    | inr y => exact .cons he (satPath_inr hδ hp)

mutual
/-- **Soundness of one saturated edge.** -/
theorem sat_sound (hδ : NoIn δ) : ∀ {s u : Q ⊕ S} {X : Z}, Sat P δ s X u →
    ∃ s' γ', Conv P s [X] s' γ' ∧ Path δ s' γ' u
  | _, _, _, .base (s := .inl p) h => ⟨.inl p, _, .refl, .cons h (.nil _)⟩
  | _, _, _, .base (s := .inr x) h => ⟨.inr x, _, ⟨rfl, rfl⟩, .cons h (.nil _)⟩
  | _, _, _, .rule (p := p) (r := r) (X := X) (Ys := Ys) h hp => by
    obtain ⟨s', γ', hc, hpath⟩ := satPath_sound hδ hp
    cases s' with
    | inl r' =>
      exact ⟨.inl r', γ', (ReflTransGen.single (by simpa using Step.mk (γ := []) h)).trans hc,
        hpath⟩
    | inr _ => exact absurd hc id
/-- **Soundness of saturated paths.** -/
theorem satPath_sound (hδ : NoIn δ) : ∀ {s t : Q ⊕ S} {γ : List Z}, SatPath P δ s γ t →
    ∃ s' γ', Conv P s γ s' γ' ∧ Path δ s' γ' t
  | .inl p, _, _, .nil _ => ⟨.inl p, [], .refl, .nil _⟩
  | .inr x, _, _, .nil _ => ⟨.inr x, [], ⟨rfl, rfl⟩, .nil _⟩
  | s, t, _, .cons (u := u) (X := X) (γ := γ) h hp => by
    obtain ⟨s₁, γ₁, hc₁, hp₁⟩ := sat_sound hδ h
    obtain ⟨u₁, γ₂, hc₂, hp₂⟩ := satPath_sound hδ hp
    cases s with
    | inr x =>
      obtain ⟨rfl, rfl⟩ := hc₁
      cases u with
      | inl q => exact absurd ((Path.into_inl hδ hp₁).2) (by simp)
      | inr y =>
        obtain ⟨rfl, h2⟩ := hc₂
        rw [h2] at hp₂
        exact ⟨.inr x, _, ⟨rfl, rfl⟩, by simpa using hp₁.append hp₂⟩
    | inl p =>
      cases s₁ with
      | inr _ => exact absurd hc₁ id
      | inl p₁ =>
        have hr : P.Reach (p, X :: γ) (p₁, γ₁ ++ γ) := by simpa using hc₁.frame γ
        cases u with
        | inr y =>
          obtain ⟨rfl, h2⟩ := hc₂
          rw [h2] at hp₂
          exact ⟨.inl p₁, _, hr, hp₁.append hp₂⟩
        | inl q =>
          obtain ⟨rfl, he⟩ := Path.into_inl hδ hp₁
          cases he
          cases u₁ with
          | inr _ => exact absurd hc₂ id
          | inl q' => exact ⟨.inl q', γ₂, hr.trans (by simpa [Conv] using hc₂), hp₂⟩
end

/-! ## Completeness -/

/-- **Completeness:** whatever can reach an accepted configuration is accepted after
saturation. -/
theorem complete {p q : Q} {γ γ' : List Z} {f : Q ⊕ S} (h : P.Reach (p, γ) (q, γ'))
    (hf : Path δ (.inl q) γ' f) : SatPath P δ (.inl p) γ f := by
  generalize hc : ((p, γ) : Q × List Z) = c at h
  induction h using ReflTransGen.head_induction_on generalizing p γ with
  | refl => cases hc; exact .of_path hf
  | head hs _ ih =>
    subst hc
    rcases hs with @⟨_, r, X, Ys, γ, hm⟩
    obtain ⟨u, h1, h2⟩ := SatPath.split (ih rfl)
    exact .cons (.rule hm h1) h2

/-- **Saturation theorem.** `(p, γ)` can reach a configuration accepted by `δ` (in final
states `F`) iff the saturated automaton accepts `(p, γ)`. -/
theorem sat_iff (hδ : NoIn δ) (F : Set (Q ⊕ S)) (p : Q) (γ : List Z) :
    (∃ q γ', P.Reach (p, γ) (q, γ') ∧ ∃ f ∈ F, Path δ (.inl q) γ' f) ↔
      ∃ f ∈ F, SatPath P δ (.inl p) γ f := by
  constructor
  · rintro ⟨q, γ', hr, f, hf, hp⟩
    exact ⟨f, hf, complete hr hp⟩
  · rintro ⟨f, hf, hp⟩
    obtain ⟨s', γ', hc, hp'⟩ := satPath_sound hδ hp
    cases s' with
    | inr _ => exact absurd hc id
    | inl q => exact ⟨q, γ', hc, f, hf, hp'⟩

end PDS

end Automata.CFG
