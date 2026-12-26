/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.CFG.Pumping
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# B2 / M2: pushdown automata accept context-free languages

A **pushdown automaton** `P : PDA A Q Z` (input letters `A`, states `Q`, stack symbols `Z`)
has one kind of move: in state `p` with `X` on top of the stack, read `o : Option A` (a letter
or nothing), pop `X`, push a word `Ys`, and go to state `r`. It accepts by **empty stack**.

**Theorem (`lang_isContextFree`).** For finite `A`, `Q`, `Z`, the language of a PDA is
context-free.

## The proof (the triple construction)

* **Big steps** (`Pops p w X q`): from `p`, reading `w`, the automaton removes `X` and ends in
  `q`. A run is a tree of big steps (`pops_iff_steps`). The split happens at the first moment
  the stack shrinks below its start (`split`).
* **The grammar** (`grammar`) has nonterminals `[p X q]` (and a start symbol). Each move
  `(r, Y₁…Yₖ) ∈ step p o X` and each choice of states `q₁ … qₖ` gives the rule
  `[p X qₖ] → o [r Y₁ q₁] [q₁ Y₂ q₂] … [qₖ₋₁ Yₖ qₖ]`. Then `[p X q] ⇒* w` iff `Pops p w X q`
  (`derives_of_pops`, `pops_of_tree`).
-/

namespace Automata.CFG

open ContextFreeGrammar Relation

/-- A pushdown automaton, accepting by empty stack. -/
structure PDA (A Q Z : Type) where
  /-- the initial state -/
  start : Q
  /-- the initial stack symbol -/
  bottom : Z
  /-- the moves: in state `p`, reading `o`, with `X` on top -/
  step : Q → Option A → Z → Finset (Q × List Z)

namespace PDA

variable {A Q Z : Type} (P : PDA A Q Z)

/-- A configuration: state, remaining input, stack (top first). -/
abbrev Cfg (A Q Z : Type) : Type := Q × List A × List Z

/-- One move. -/
inductive Step : Cfg A Q Z → Cfg A Q Z → Prop
  | mk {p r : Q} {o : Option A} {w : List A} {X : Z} {γ Ys : List Z}
      (h : (r, Ys) ∈ P.step p o X) : Step (p, o.toList ++ w, X :: γ) (r, w, Ys ++ γ)

/-- `n` moves. -/
inductive Steps : ℕ → Cfg A Q Z → Cfg A Q Z → Prop
  | zero (c : Cfg A Q Z) : Steps 0 c c
  | succ {n : ℕ} {c d e : Cfg A Q Z} (h : P.Step c d) (hs : Steps n d e) : Steps (n + 1) c e

/-- The language, by empty stack. -/
def lang : Language A :=
  {w | ∃ q, ReflTransGen P.Step (P.start, w, [P.bottom]) (q, [], [])}

mutual
/-- `Pops p w X q`: from `p`, reading `w`, remove `X` and end in `q`. -/
inductive Pops : Q → List A → Z → Q → Prop
  | mk {p r q : Q} {o : Option A} {w : List A} {X : Z} {Ys : List Z}
      (h : (r, Ys) ∈ P.step p o X) (hs : PopsL r w Ys q) : Pops p (o.toList ++ w) X q
/-- `PopsL r w Ys q`: remove the word `Ys` symbol by symbol. -/
inductive PopsL : Q → List A → List Z → Q → Prop
  | nil (q : Q) : PopsL q [] [] q
  | cons {r s q : Q} {w₁ w₂ : List A} {Y : Z} {Ys : List Z}
      (h : Pops r w₁ Y s) (hs : PopsL s w₂ Ys q) : PopsL r (w₁ ++ w₂) (Y :: Ys) q
end

variable {P}

/-! ## Big steps and runs -/

mutual
theorem Pops.run {p q : Q} {w : List A} {X : Z} : P.Pops p w X q →
    ∀ v γ, ReflTransGen P.Step (p, w ++ v, X :: γ) (q, v, γ)
  | .mk (o := o) (w := w) (Ys := Ys) h hs, v, γ => by
    have h1 : P.Step (p, o.toList ++ (w ++ v), X :: γ) (_, w ++ v, Ys ++ γ) := Step.mk h
    rw [List.append_assoc]
    exact .head h1 (PopsL.run hs v γ)
theorem PopsL.run {r q : Q} {w : List A} {Ys : List Z} : P.PopsL r w Ys q →
    ∀ v γ, ReflTransGen P.Step (r, w ++ v, Ys ++ γ) (q, v, γ)
  | .nil _, _, _ => .refl
  | .cons (w₁ := w₁) (w₂ := w₂) (Ys := Ys) h hs, v, γ => by
    have h1 := Pops.run h (w₂ ++ v) (Ys ++ γ)
    rw [List.append_assoc, List.cons_append]
    exact h1.trans (PopsL.run hs v γ)
end

theorem steps_of_rtg {c d : Cfg A Q Z} (h : ReflTransGen P.Step c d) : ∃ n, P.Steps n c d := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero _⟩
  | head h _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .succ h hn⟩

theorem Steps.zero_eq {c d : Cfg A Q Z} (h : P.Steps 0 c d) : c = d := by
  cases h; rfl

theorem no_step_nil {p : Q} {w : List A} {d : Cfg A Q Z} : ¬ P.Step (p, w, []) d := by
  rintro ⟨⟩

/-- **Split a run at the first moment the stack shrinks below `β`.** -/
theorem split : ∀ n (p q : Q) (w : List A) (α β : List Z), α ≠ [] →
    P.Steps n (p, w, α ++ β) (q, [], []) →
    ∃ (s : Q) (w₁ w₂ : List A) (n₁ n₂ : ℕ), w = w₁ ++ w₂ ∧ n₁ + n₂ = n ∧ 0 < n₁ ∧
      P.Steps n₁ (p, w₁, α) (s, [], []) ∧ P.Steps n₂ (s, w₂, β) (q, [], []) := by
  intro n
  induction n with
  | zero =>
    intro p q w α β hα h
    have := Steps.zero_eq h
    simp only [Prod.mk.injEq, List.append_eq_nil_iff] at this
    exact absurd this.2.2.1 hα
  | succ n ih =>
    intro p q w α β hα h
    obtain ⟨X, α', rfl⟩ := List.exists_cons_of_ne_nil hα
    rcases h with _ | ⟨hst, hs⟩
    rcases hst with @⟨_, r, o, w', _, _, Ys, hm⟩
    by_cases he : Ys ++ α' = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he
      refine ⟨r, o.toList, w', 1, n, rfl, by omega, by omega, ?_, by simpa using hs⟩
      have : P.Step (p, o.toList ++ [], [X]) (r, [], [] ++ []) := Step.mk hm
      simpa using Steps.succ this (Steps.zero _)
    · obtain ⟨s, w₁, w₂, n₁, n₂, rfl, hn, -, h1, h2⟩ :=
        ih r q w' (Ys ++ α') β he (by simpa [List.append_assoc] using hs)
      refine ⟨s, o.toList ++ w₁, w₂, n₁ + 1, n₂, by simp, by omega, by omega, ?_, h2⟩
      exact .succ (Step.mk hm) h1

/-- **Runs give big steps.** -/
theorem popsL_of_steps : ∀ n (r q : Q) (w : List A) (Ys : List Z),
    P.Steps n (r, w, Ys) (q, [], []) → P.PopsL r w Ys q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r q w Ys h
    cases Ys with
    | nil =>
      cases h with
      | zero => exact .nil _
      | succ hst _ => exact absurd hst no_step_nil
    | cons Y Ys =>
      obtain ⟨s, w₁, w₂, n₁, n₂, rfl, hn, hpos, h1, h2⟩ :=
        split n r q w [Y] Ys (by simp) (by simpa using h)
      refine .cons ?_ (ih n₂ (by omega) s q w₂ Ys h2)
      rcases h1 with _ | @⟨m, _, _, _, hst, hs⟩
      rcases hst with @⟨_, r', o, w₁', _, _, Zs, hm⟩
      exact .mk hm (ih m (by omega) r' s w₁' Zs (by simpa using hs))

/-- **Acceptance as a big step.** -/
theorem mem_lang_iff (w : List A) : w ∈ P.lang ↔ ∃ q, P.Pops P.start w P.bottom q := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨n, hn⟩ := steps_of_rtg h
    have := popsL_of_steps n _ _ _ _ hn
    rcases this with _ | ⟨h1, h2⟩
    rcases h2 with _ | _
    exact ⟨_, by simpa using h1⟩
  · rintro ⟨q, h⟩
    exact ⟨q, by simpa using Pops.run h [] []⟩

/-! ## The grammar -/

/-- The nonterminal sequence `[r Y₁ q₁] [q₁ Y₂ q₂] …`. -/
def chain : Q → List Z → List Q → List (Symbol A (Option (Q × Z × Q)))
  | r, Y :: Ys, q₁ :: qs => .nonterminal (some (r, Y, q₁)) :: chain q₁ Ys qs
  | _, _, _ => []

/-- The last state of `r :: qs`. -/
def lastQ : Q → List Q → Q
  | r, [] => r
  | _, q :: qs => lastQ q qs

/-- The rule for a move and a choice of intermediate states. -/
def mvRule (p : Q) (o : Option A) (X : Z) (r : Q) (Ys : List Z) (qs : List Q) :
    ContextFreeRule A (Option (Q × Z × Q)) :=
  ⟨some (p, X, lastQ r qs), o.toList.map .terminal ++ chain r Ys qs⟩

variable [Fintype A] [Fintype Q] [Fintype Z]

open Classical in
/-- The rules of the grammar of a PDA. -/
noncomputable def rulesOf (P : PDA A Q Z) : Finset (ContextFreeRule A (Option (Q × Z × Q))) :=
    (Finset.univ.image fun q : Q => ⟨none, [.nonterminal (some (P.start, P.bottom, q))]⟩) ∪
    Finset.univ.biUnion fun x : Q × Option A × Z =>
      (P.step x.1 x.2.1 x.2.2).biUnion fun y =>
        (Finset.univ : Finset (Fin y.2.length → Q)).image fun f =>
          mvRule x.1 x.2.1 x.2.2 y.1 y.2 (List.ofFn f)

/-- **The grammar of a PDA.** -/
noncomputable abbrev grammar (P : PDA A Q Z) : ContextFreeGrammar A where
  NT := Option (Q × Z × Q)
  initial := none
  rules := rulesOf P

theorem mem_rules {ρ : ContextFreeRule A (Option (Q × Z × Q))} :
    ρ ∈ (grammar P).rules ↔ (∃ q, ρ = ⟨none, [.nonterminal (some (P.start, P.bottom, q))]⟩) ∨
      ∃ p o X r Ys qs, (r, Ys) ∈ P.step p o X ∧ qs.length = Ys.length ∧
        ρ = mvRule p o X r Ys qs := by
  classical
  rw [show (grammar P).rules = rulesOf P from rfl, rulesOf, Finset.mem_union]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, Prod.exists]
  constructor
  · rintro (⟨q, rfl⟩ | ⟨p, o, X, r, Ys, hm, f, rfl⟩)
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr ⟨p, o, X, r, Ys, _, hm, by simp, rfl⟩
  · rintro (⟨q, rfl⟩ | ⟨p, o, X, r, Ys, qs, hm, hl, rfl⟩)
    · exact Or.inl ⟨q, rfl⟩
    · refine Or.inr ⟨p, o, X, r, Ys, hm, fun i => qs.get (i.cast hl.symm), ?_⟩
      congr
      apply List.ext_get (by simp [hl])
      intro i h1 h2
      simp

/-! ## Big steps give derivations -/

mutual
theorem derives_of_pops {p q : Q} {w : List A} {X : Z} : P.Pops p w X q →
    (grammar P).Derives [.nonterminal (some (p, X, q))] (w.map .terminal)
  | .mk (o := o) (Ys := Ys) (r := r) h hs => by
    obtain ⟨qs, hl, hq, hd⟩ := derivesL_of_popsL hs
    subst hq
    have hr : mvRule p o X r Ys qs ∈ (grammar P).rules :=
      mem_rules.mpr (Or.inr ⟨_, _, _, _, _, _, h, hl, rfl⟩)
    have hp : (grammar P).Produces [.nonterminal (some (p, X, lastQ r qs))]
        (o.toList.map .terminal ++ chain r Ys qs) :=
      ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
    rw [List.map_append]
    exact hp.trans_derives (hd.append_left _)
theorem derivesL_of_popsL {r q : Q} {w : List A} {Ys : List Z} : P.PopsL r w Ys q →
    ∃ qs : List Q, qs.length = Ys.length ∧ lastQ r qs = q ∧
      (grammar P).Derives (chain r Ys qs) (w.map .terminal)
  | .nil _ => ⟨[], rfl, rfl, Relation.ReflTransGen.refl⟩
  | .cons (s := s) (w₁ := w₁) (Ys := Ys) h hs => by
    obtain ⟨qs, hl, hq, hd⟩ := derivesL_of_popsL hs
    refine ⟨s :: qs, by simp [hl], hq, ?_⟩
    have h1 := (derives_of_pops h).append_right (chain s Ys qs)
    have h2 := hd.append_left (w₁.map .terminal)
    rw [List.map_append]
    exact h1.trans h2
end

/-! ## Trees give big steps -/

omit [Fintype A] [Fintype Q] [Fintype Z] in
/-- A forest whose roots are terminals is made of leaves. -/
theorem yield_of_roots_terminal : ∀ (f : PF A (Option (Q × Z × Q))) (l : List A),
    f.roots = l.map .terminal → f.yield = l
  | .nil, l, h => by cases l <;> simp_all [PF.roots, PF.yield]
  | .cons t f, [], h => by simp [PF.roots] at h
  | .cons (.leaf x) f, a :: l, h => by
    simp only [PF.roots, PT.root, List.map_cons, List.cons.injEq, Symbol.terminal.injEq] at h
    simp [PF.yield, PT.yield, h.1, yield_of_roots_terminal f l h.2]
  | .cons (.node _ _) f, a :: l, h => by simp [PF.roots, PT.root] at h

mutual
theorem pops_of_tree : ∀ (t : PT A (Option (Q × Z × Q))), t.Valid (grammar P).rules →
    ∀ p X q, t.root = .nonterminal (some (p, X, q)) → P.Pops p t.yield X q
  | .leaf _, _, _, _, _, h => by simp [PT.root] at h
  | .node n f, ⟨hr, hf⟩, p, X, q, h => by
    simp only [PT.root, Symbol.nonterminal.injEq] at h
    subst h
    rcases mem_rules.mp hr with ⟨q', h'⟩ | ⟨p', o, X', r, Ys, qs, hm, hl, h'⟩
    · cases h'
    · unfold mvRule at h'
      injection h' with h1 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      obtain ⟨y, hy, hp⟩ := popsL_of_forest f hf o.toList r Ys qs hl h2
      simp only [PT.yield, hy]
      exact .mk hm hp
theorem popsL_of_forest : ∀ (f : PF A (Option (Q × Z × Q))), f.Valid (grammar P).rules →
    ∀ (l : List A) r Ys qs, qs.length = Ys.length →
      f.roots = l.map .terminal ++ chain r Ys qs →
      ∃ y, f.yield = l ++ y ∧ P.PopsL r y Ys (lastQ r qs)
  | .nil, _, [], r, [], [], _, _ => ⟨[], rfl, .nil r⟩
  | .nil, _, [], _, [], _ :: _, hl, _ => by simp at hl
  | .nil, _, [], _, _ :: _, [], hl, _ => by simp at hl
  | .nil, _, [], _, _ :: _, _ :: _, _, h => by simp [PF.roots, chain] at h
  | .nil, _, _ :: _, _, _, _, _, h => by simp [PF.roots] at h
  | .cons (.leaf x) f, ⟨_, hf⟩, a :: l, r, Ys, qs, hl, h => by
    simp only [PF.roots, PT.root, List.map_cons, List.cons_append, List.cons.injEq,
      Symbol.terminal.injEq] at h
    obtain ⟨y, hy, hp⟩ := popsL_of_forest f hf l r Ys qs hl h.2
    exact ⟨y, by simp [PF.yield, PT.yield, hy, h.1], hp⟩
  | .cons (.node _ _) _, _, _ :: _, _, _, _, _, h => by simp [PF.roots, PT.root] at h
  | .cons _ _, _, [], _, [], qs, _, h => by
    cases qs <;> simp [PF.roots, chain] at h
  | .cons _ _, _, [], _, _ :: _, [], _, h => by simp [PF.roots, chain] at h
  | .cons t f, ⟨ht, hf⟩, [], r, Y :: Ys, q₁ :: qs, hl, h => by
    simp only [List.map_nil, List.nil_append, PF.roots, chain, List.cons.injEq] at h
    simp only [List.length_cons, add_left_inj] at hl
    obtain ⟨y, hy, hp⟩ := popsL_of_forest f hf [] q₁ Ys qs hl (by simpa using h.2)
    simp only [List.nil_append] at hy
    refine ⟨t.yield ++ y, by simp [PF.yield, hy], ?_⟩
    exact .cons (pops_of_tree t ht r Y q₁ h.1) hp
end

/-- **The grammar generates the language of the PDA.** -/
theorem grammar_language : (grammar P).language = P.lang := by
  ext w
  rw [mem_lang_iff, mem_language_iff_tree]
  constructor
  · rintro ⟨t, hv, hr, rfl⟩
    cases t with
    | leaf => simp [PT.root] at hr
    | node n f =>
      simp only [PT.root, Symbol.nonterminal.injEq] at hr
      subst hr
      obtain ⟨hr, hf⟩ := hv
      rcases mem_rules.mp hr with ⟨q, h'⟩ | ⟨p', o, X', r, Ys, qs, -, -, h'⟩
      · injection h' with _ h'
        rcases f with _ | ⟨t, _ | ⟨t', f⟩⟩ <;>
          simp only [PF.roots, List.cons.injEq, and_true, and_false, List.cons_ne_nil,
            List.nil_eq] at h'
        exact ⟨q, by simpa [PT.yield, PF.yield] using pops_of_tree t hf.1 _ _ _ h'⟩
      · unfold mvRule at h'
        injection h' with h1
        cases h1
  · rintro ⟨q, h⟩
    rw [← mem_language_iff_tree, mem_language_iff]
    have hr : (⟨none, [.nonterminal (some (P.start, P.bottom, q))]⟩ :
        ContextFreeRule A (Option (Q × Z × Q))) ∈ (grammar P).rules :=
      mem_rules.mpr (Or.inl ⟨q, rfl⟩)
    exact (Produces.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩).trans
      (derives_of_pops h)

omit [Fintype A] [Fintype Q] [Fintype Z] in
/-- **PDA languages are context-free.** -/
theorem lang_isContextFree [Finite A] [Finite Q] [Finite Z] : P.lang.IsContextFree := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite Z
  exact ⟨grammar P, grammar_language⟩

end PDA

end Automata.CFG
