/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.CFG.PDA
import AutomatasProof.CFG.Saturation

/-!
# B2 / M2(c), part 1: deterministic PDAs with an endmarker, and the end test

A machine `E : PDA (Option A) Q Z` reads `w⊣` (letters `some a`, endmarker `none`) and accepts
by **final state** (`accF`). It is **deterministic** (`Det`) when its step relation is a
function. `DCFLe A` is the class of languages of finite deterministic ones (the deterministic
context-free languages, given with an endmarker).

**The end test.** `AccEnd q γ`: from state `q` with stack `γ`, reading just `⊣`, `E` can
accept. This is a reachability question for a pushdown system (`endPDS`, a flag records
whether `⊣` was read), so by saturation (`PDS.sat_iff`) it is decided by a finite automaton
reading the stack: `AccEnd q γ ↔ inl (q, false) ∈ R γ` (`accEnd_iff`). The sets `R γ` can be
computed symbol by symbol from the bottom (`R_cons`). A PDA can therefore keep `R` of the
stack below each cell **as an annotation** on that cell (`annE`, `annL_append`).
-/

namespace Automata.CFG

open Relation

namespace PDA

variable {A Q Z : Type} (E : PDA (Option A) Q Z) (F : Set Q)

/-- Acceptance by final state of `w⊣`. -/
def accF : Language A :=
  {w | ∃ q γ, q ∈ F ∧ ReflTransGen E.Step (E.start, w.map some ++ [none], [E.bottom]) (q, [], γ)}

/-- The step relation is a function. -/
def Det : Prop := ∀ c d d' : Cfg (Option A) Q Z, E.Step c d → E.Step c d' → d = d'

end PDA

/-- **Deterministic context-free languages** (with endmarker). -/
def DCFLe (A : Type) : Set (Language A) :=
  {L | ∃ (Q Z : Type) (_ : Finite Q) (_ : Finite Z) (E : PDA (Option A) Q Z) (F : Set Q),
    E.Det ∧ E.accF F = L}

namespace PDA

variable {A Q Z : Type} {P : PDA A Q Z}

/-! ## Runs and input -/

theorem step_inv {c d : Cfg A Q Z} (h : P.Step c d) : ∃ (p r : Q) (o : Option A) (w : List A)
    (X : Z) (γ Ys : List Z), (r, Ys) ∈ P.step p o X ∧ c = (p, o.toList ++ w, X :: γ) ∧
      d = (r, w, Ys ++ γ) := by
  cases h with
  | mk hm => exact ⟨_, _, _, _, _, _, _, hm, rfl, rfl⟩

theorem Step.frame {p r : Q} {w w' : List A} {γ γ' : List Z} (h : P.Step (p, w, γ) (r, w', γ'))
    (v : List A) : P.Step (p, w ++ v, γ) (r, w' ++ v, γ') := by
  obtain ⟨_, _, o, w₀, X, γ₀, Ys, hm, hc, hd⟩ := step_inv h
  simp only [Prod.mk.injEq] at hc hd
  obtain ⟨rfl, rfl, rfl⟩ := hc
  obtain ⟨rfl, rfl, rfl⟩ := hd
  simpa using Step.mk (P := P) (w := w' ++ v) (γ := γ₀) hm

theorem rtg_frame {p q : Q} {w w' : List A} {γ γ' : List Z}
    (h : ReflTransGen P.Step (p, w, γ) (q, w', γ')) (v : List A) :
    ReflTransGen P.Step (p, w ++ v, γ) (q, w' ++ v, γ') := by
  generalize hc : ((p, w, γ) : Cfg A Q Z) = c at h
  generalize hd : ((q, w', γ') : Cfg A Q Z) = d at h
  induction h generalizing q w' γ' with
  | refl => subst hc; cases hd; exact .refl
  | tail _ hs ih =>
    subst hd
    rename_i b _
    obtain ⟨b1, b2, b3⟩ := b
    exact (ih rfl).tail (hs.frame v)

theorem step_len {c d : Cfg A Q Z} (h : P.Step c d) : d.2.1.length ≤ c.2.1.length := by
  obtain ⟨_, _, o, w₀, X, γ₀, Ys, hm, rfl, rfl⟩ := step_inv h
  simp

theorem rtg_len {c d : Cfg A Q Z} (h : ReflTransGen P.Step c d) :
    d.2.1.length ≤ c.2.1.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (step_len hs).trans ih

/-- One step, with the input written as `x ++ y`: either the step reads nothing, or `x` is not
empty and the step reads its first letter, or `x` is empty. -/
theorem step_split {p : Q} {x y : List A} {γ : List Z} {d : Cfg A Q Z}
    (h : P.Step (p, x ++ y, γ) d) :
    (∃ r X γ₀ Ys, (r, Ys) ∈ P.step p none X ∧ γ = X :: γ₀ ∧ d = (r, x ++ y, Ys ++ γ₀)) ∨
    (∃ e x' r X γ₀ Ys, x = e :: x' ∧ (r, Ys) ∈ P.step p (some e) X ∧ γ = X :: γ₀ ∧
      d = (r, x' ++ y, Ys ++ γ₀)) ∨
    (x = [] ∧ d.2.1.length < y.length) := by
  obtain ⟨_, r, o, w, X, γ₀, Ys, hm, hc, rfl⟩ := step_inv h
  simp only [Prod.mk.injEq] at hc
  obtain ⟨rfl, hw, rfl⟩ := hc
  cases o with
  | none =>
    simp only [Option.toList_none, List.nil_append] at hw
    exact Or.inl ⟨r, X, γ₀, Ys, hm, rfl, by rw [hw]⟩
  | some e =>
    cases x with
    | nil =>
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      have := congrArg List.length hw
      simp at this; simp; omega
    | cons e' x' =>
      simp only [Option.toList_some, List.cons_append, List.nil_append, List.cons.injEq] at hw
      obtain ⟨he, hw⟩ := hw
      subst he
      exact Or.inr (Or.inl ⟨e', x', r, X, γ₀, Ys, rfl, hm, rfl, by rw [hw]⟩)

/-- Remove an input suffix that a run never reads. -/
theorem rtg_unframe {q : Q} {y : List A} {γ' : List Z} : ∀ {p : Q} {w : List A} {γ : List Z},
    ReflTransGen P.Step (p, w ++ y, γ) (q, y, γ') → ReflTransGen P.Step (p, w, γ) (q, [], γ') := by
  intro p w γ h
  generalize hc : ((p, w ++ y, γ) : Cfg A Q Z) = c at h
  induction h using ReflTransGen.head_induction_on generalizing p w γ with
  | refl =>
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, hw, rfl⟩ := hc
    have : w = [] := by simpa using congrArg List.length hw
    subst this; exact .refl
  | head hs hr ih =>
    subst hc
    have hl := rtg_len hr
    rcases step_split hs with ⟨r, X, γ₀, Ys, hm, rfl, rfl⟩ | ⟨e, x', r, X, γ₀, Ys, rfl, hm, rfl,
      rfl⟩ | ⟨-, hlt⟩
    · exact .head (by simpa using Step.mk (P := P) (o := none) (w := w) (γ := γ₀) hm)
        (ih (p := r) (w := w) rfl)
    · exact .head (by simpa using Step.mk (P := P) (o := some e) (w := x') (γ := γ₀) hm)
        (ih (p := r) (w := x') rfl)
    · simp only at hl; omega

/-- Stop a run at the first moment the remaining input is `y`. -/
theorem rtg_split {q : Q} {γ' : List Z} : ∀ {p : Q} {x y : List A} {γ : List Z},
    ReflTransGen P.Step (p, x ++ y, γ) (q, [], γ') →
    ∃ m γm, ReflTransGen P.Step (p, x ++ y, γ) (m, y, γm) ∧
      ReflTransGen P.Step (m, y, γm) (q, [], γ') := by
  intro p x y γ h
  generalize hc : ((p, x ++ y, γ) : Cfg A Q Z) = c at h
  induction h using ReflTransGen.head_induction_on generalizing p x γ with
  | refl =>
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, hw, rfl⟩ := hc
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hw
    exact ⟨_, _, .refl, .refl⟩
  | head hs hr ih =>
    subst hc
    cases x with
    | nil => exact ⟨p, γ, .refl, .head (by simpa using hs) hr⟩
    | cons e x =>
      rcases step_split hs with ⟨r, X, γ₀, Ys, hm, rfl, rfl⟩ | ⟨e', x', r, X, γ₀, Ys, he, hm,
        rfl, rfl⟩ | ⟨he, -⟩
      · obtain ⟨m, γm, h1, h2⟩ := ih (p := r) (x := e :: x) rfl
        exact ⟨m, γm, .head hs h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        obtain ⟨m, γm, h1, h2⟩ := ih (p := r) (x := x) rfl
        exact ⟨m, γm, .head hs h1, h2⟩
      · simp at he

/-- A run reading the single letter `e`: moves without input, one move reading `e`, moves
without input. -/
theorem rtg_one {e : A} {q : Q} {γ' : List Z} : ∀ {p : Q} {γ : List Z},
    ReflTransGen P.Step (p, [e], γ) (q, [], γ') →
    ∃ m γm r γr, ReflTransGen P.Step (p, [e], γ) (m, [e], γm) ∧
      P.Step (m, [e], γm) (r, [], γr) ∧ ReflTransGen P.Step (r, [], γr) (q, [], γ') := by
  intro p γ h
  generalize hc : ((p, [e], γ) : Cfg A Q Z) = c at h
  induction h using ReflTransGen.head_induction_on generalizing p γ with
  | refl => simp at hc
  | head hs hr ih =>
    subst hc
    have hs' : P.Step (p, [e] ++ [], γ) _ := hs
    rcases step_split hs' with ⟨r, X, γ₀, Ys, hm, rfl, rfl⟩ | ⟨e', x', r, X, γ₀, Ys, he, hm,
      rfl, rfl⟩ | ⟨he, -⟩
    · obtain ⟨m, γm, r', γr, h1, h2, h3⟩ := ih (p := r) rfl
      exact ⟨m, γm, r', γr, .head hs h1, h2, h3⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he
      exact ⟨p, _, r, _, .refl, hs, hr⟩
    · simp at he

/-- Two runs of a deterministic machine from the same configuration: one extends the other. -/
theorem det_cases {R : α → α → Prop} (hdet : ∀ x y z, R x y → R x z → y = z) {x y z : α}
    (hy : ReflTransGen R x y) (hz : ReflTransGen R x z) :
    ReflTransGen R y z ∨ ReflTransGen R z y := by
  induction hy with
  | refl => exact Or.inl hz
  | tail _ hbc ih =>
    rcases ih with h | h
    · rcases h.cases_head with h' | ⟨b', hb', hrest⟩
      · subst h'; exact Or.inr (.single hbc)
      · rw [hdet _ _ _ hbc hb']; exact Or.inl hrest
    · exact Or.inr (h.tail hbc)

end PDA

/-! ## The end test, by saturation -/

namespace EndTest

variable {A Q Z : Type} (E : PDA (Option A) Q Z) (F : Set Q)

/-- From `q` with stack `γ`, reading `⊣`, `E` can accept. -/
def AccEnd (q : Q) (γ : List Z) : Prop :=
  ∃ q' γ', q' ∈ F ∧ ReflTransGen E.Step (q, [none], γ) (q', [], γ')

/-- The pushdown system of moves on `⊣`; the flag says whether `⊣` was read. -/
def endPDS : PDS (Q × Bool) Z where
  rules c X := {y | (y.1.2 = c.2 ∧ (y.1.1, y.2) ∈ E.step c.1 none X) ∨
    (c.2 = false ∧ y.1.2 = true ∧ (y.1.1, y.2) ∈ E.step c.1 (some none) X)}

/-- The automaton states. -/
abbrev St (Q : Type) : Type := (Q × Bool) ⊕ Unit

/-- Accepting configurations: flag set, state in `F`, any stack. -/
def δ0 : St Q → Z → St Q → Prop
  | .inl (q, true), _, .inr () => q ∈ F
  | .inr (), _, .inr () => True
  | _, _, _ => False

/-- Final automaton states. -/
def F0 : Set (St Q) := {s | match s with
  | .inl (q, b) => b = true ∧ q ∈ F
  | .inr _ => True}

theorem noIn : PDS.NoIn (δ0 (Z := Z) F) := by
  intro s X p
  rcases s with ⟨q, _ | _⟩ | _ <;> simp [δ0]

variable {E F}

theorem path_inr : ∀ γ : List Z, PDS.Path (δ0 F) (.inr ()) γ (.inr ())
  | [] => .nil _
  | _ :: γ => .cons (by simp [δ0]) (path_inr γ)

theorem final_iff (q : Q) (b : Bool) (γ : List Z) :
    (∃ f ∈ F0 F, PDS.Path (δ0 F) (.inl (q, b)) γ f) ↔ b = true ∧ q ∈ F := by
  constructor
  · rintro ⟨f, hf, hp⟩
    cases γ with
    | nil => cases hp; simpa [F0] using hf
    | cons X γ =>
      rcases hp with _ | ⟨h, -⟩
      rename_i u
      rcases b with _ | _ <;> rcases u with _ | _ <;> simp_all [δ0]
  · rintro ⟨rfl, hq⟩
    cases γ with
    | nil => exact ⟨_, by simp [F0, hq], .nil _⟩
    | cons X γ => exact ⟨.inr (), trivial, .cons (by simp [δ0, hq]) (path_inr γ)⟩

/-- Runs on `⊣` are runs of `endPDS`. -/
theorem pds_of_run {q q' : Q} {w' : List (Option A)} {γ γ' : List Z}
    (h : ReflTransGen E.Step (q, [none], γ) (q', w', γ')) :
    (w' = [none] ∧ (endPDS E).Reach ((q, false), γ) ((q', false), γ')) ∨
      (w' = [] ∧ (endPDS E).Reach ((q, false), γ) ((q', true), γ')) := by
  generalize hd : ((q', w', γ') : PDA.Cfg (Option A) Q Z) = d at h
  induction h generalizing q' w' γ' with
  | refl => cases hd; exact Or.inl ⟨rfl, .refl⟩
  | tail _ hs ih =>
    subst hd
    rename_i b _
    obtain ⟨m, wm, γm⟩ := b
    rcases hs with @⟨_, r, o, w₀, X, γ₀, Ys, hm⟩
    rcases ih rfl with ⟨hw, hr⟩ | ⟨hw, hr⟩
    · cases o with
      | none =>
        simp only [Option.toList_none, List.nil_append] at hw
        exact Or.inl ⟨hw, hr.tail (PDS.Step.mk (Or.inl ⟨rfl, hm⟩))⟩
      | some e =>
        simp only [Option.toList_some, List.cons_append, List.nil_append,
          List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact Or.inr ⟨rfl, hr.tail (PDS.Step.mk (Or.inr ⟨rfl, rfl, hm⟩))⟩
    · cases o with
      | none =>
        simp only [Option.toList_none, List.nil_append] at hw
        exact Or.inr ⟨hw, hr.tail (PDS.Step.mk (Or.inl ⟨rfl, hm⟩))⟩
      | some e => simp at hw

/-- Runs of `endPDS` are runs on `⊣`. -/
theorem run_of_pds {q : Q} {c : Q × Bool} {γ γ' : List Z}
    (h : (endPDS E).Reach ((q, false), γ) (c, γ')) :
    ReflTransGen E.Step (q, [none], γ) (c.1, if c.2 then [] else [none], γ') := by
  generalize hd : ((c, γ') : (Q × Bool) × List Z) = d at h
  induction h generalizing c γ' with
  | refl => cases hd; exact .refl
  | tail _ hs ih =>
    subst hd
    rename_i b _
    obtain ⟨⟨m, fl⟩, γm⟩ := b
    rcases hs with @⟨_, _, X, Ys, γ₀, hm⟩
    rcases hm with ⟨hf, hm⟩ | ⟨hf, hf', hm⟩
    · refine (ih rfl).tail ?_
      simp only at hf hm ⊢
      rw [hf]
      exact PDA.Step.mk (o := none) hm
    · refine (ih rfl).tail ?_
      simp only at hf hf' hm ⊢
      rw [hf, hf']
      simpa using PDA.Step.mk (P := E) (o := some none) (w := []) (γ := γ₀) hm

variable (E F)

/-- The saturated sets: automaton states accepting the stack `γ`. -/
def R (γ : List Z) : Set (St Q) :=
  {s | ∃ f ∈ F0 F, PDS.SatPath (endPDS E) (δ0 F) s γ f}

/-- One saturated edge in front of a set. -/
def topR (X : Z) (B : Set (St Q)) : Set (St Q) :=
  {s | ∃ u, PDS.Sat (endPDS E) (δ0 F) s X u ∧ u ∈ B}

theorem R_nil : R E F [] = F0 F := by
  ext s
  constructor
  · rintro ⟨f, hf, hp⟩; cases hp; exact hf
  · intro hs; exact ⟨s, hs, .nil _⟩

theorem R_cons (X : Z) (γ : List Z) : R E F (X :: γ) = topR E F X (R E F γ) := by
  ext s
  constructor
  · rintro ⟨f, hf, hp⟩
    rcases hp with _ | ⟨h, hp⟩
    exact ⟨_, h, f, hf, hp⟩
  · rintro ⟨u, h, f, hf, hp⟩
    exact ⟨f, hf, .cons h hp⟩

/-- **The end test is a test on the annotation.** -/
theorem accEnd_iff (q : Q) (γ : List Z) : AccEnd E F q γ ↔ Sum.inl (q, false) ∈ R E F γ := by
  unfold R
  rw [Set.mem_ofPred_eq, ← PDS.sat_iff (noIn F)]
  constructor
  · rintro ⟨q', γ', hq', hr⟩
    rcases pds_of_run hr with ⟨h, -⟩ | ⟨-, hr⟩
    · simp at h
    · exact ⟨(q', true), γ', hr, (final_iff q' true γ').mpr ⟨rfl, hq'⟩⟩
  · rintro ⟨⟨q', b⟩, γ', hr, hf⟩
    obtain ⟨rfl, hq'⟩ := (final_iff q' b γ').mp hf
    exact ⟨q', γ', hq', by simpa using run_of_pds hr⟩

/-! ## Annotated stacks -/

/-- The canonical annotation: each cell carries `R` of the stack below it. -/
def annE : List Z → List (Z × Set (St Q))
  | [] => []
  | X :: γ => (X, R E F γ) :: annE γ

/-- `R` of `Ys` above a stack with `R = B`. -/
def Rof : List Z → Set (St Q) → Set (St Q)
  | [], B => B
  | Y :: Ys, B => topR E F Y (Rof Ys B)

/-- Annotate `Ys` pushed above a stack with `R = B`. -/
def annL (B : Set (St Q)) : List Z → List (Z × Set (St Q))
  | [] => []
  | Y :: Ys => (Y, Rof E F Ys B) :: annL B Ys

theorem Rof_R (Ys γ : List Z) : Rof E F Ys (R E F γ) = R E F (Ys ++ γ) := by
  induction Ys with
  | nil => rfl
  | cons Y Ys ih => simp [Rof, ih, R_cons]

theorem annL_append (Ys γ : List Z) : annL E F (R E F γ) Ys ++ annE E F γ = annE E F (Ys ++ γ) := by
  induction Ys with
  | nil => rfl
  | cons Y Ys ih => simp [annL, annE, ih, Rof_R]

end EndTest

end Automata.CFG
