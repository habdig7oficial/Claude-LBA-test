/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Fintype.Powerset

/-!
# DFAs and NFAs have the same computational power

This file is a self-contained, step-by-step formal proof of a classic result of
automata theory:

> A language is recognized by some **deterministic** finite automaton (DFA)
> if and only if it is recognized by some **nondeterministic** finite
> automaton (NFA).

We do *not* use Mathlib's ready-made `DFA` / `NFA`: we build everything from
scratch so that every definition is visible. Mathlib is only used for basic
facts about sets and finiteness.

Road map:

* **Part 0** – Words and languages.
* **Part 1** – DFAs: definition, running a DFA on a word, its language.
* **Part 2** – NFAs: definition, running an NFA on a word, its language.
* **Part 3** – Easy direction: every DFA is an NFA.
* **Part 4** – Hard direction: the *subset (powerset) construction*.
* **Part 5** – The main theorem: both models recognize the same languages.
-/

namespace Automata

/-! ## Part 0 – Words and languages

An *alphabet* is any type `α` (for example `Bool`, or `Char`).
A *word* over `α` is a finite list of letters: `List α`.
A *language* is a set of words: `Set (List α)`.

Throughout the file `α` is the alphabet and `σ` is the type of *states*. -/

variable {α σ : Type}

/-! ## Part 1 – Deterministic finite automata

A DFA has, for every state `s` and letter `a`, **exactly one** next state
`step s a`. -/

/-- A deterministic automaton with alphabet `α` and states `σ`. -/
structure DFA (α σ : Type) where
  /-- the transition function: from state `s`, reading `a`, go to `step s a` -/
  step : σ → α → σ
  /-- the initial state -/
  start : σ
  /-- the accepting (final) states -/
  accept : Set σ

namespace DFA

variable (M : DFA α σ)

/-- Run the DFA starting in state `s` on the word `w`, and return the state
where it stops. We read the word from left to right, one letter at a time. -/
def evalFrom (s : σ) : List α → σ
  | []     => s                                -- no letters left: stop here
  | a :: w => evalFrom (M.step s a) w          -- read `a`, then continue on `w`

/-- Run the DFA from its initial state. -/
def eval (w : List α) : σ := M.evalFrom M.start w

/-- The language of a DFA: the words that lead from `start` to an accepting
state. -/
def accepts : Set (List α) := {w | M.eval w ∈ M.accept}

end DFA

/-! ## Part 2 – Nondeterministic finite automata

An NFA may have, for a state `s` and a letter `a`, **any set** of possible next
states `step s a` (possibly empty, possibly many). It may also have several
initial states.

The key idea for running an NFA: instead of tracking *one* current state, we
track the *set of all states the machine could be in*. -/

/-- A nondeterministic automaton with alphabet `α` and states `σ`. -/
structure NFA (α σ : Type) where
  /-- the transition relation: from `s`, reading `a`, go to any state of `step s a` -/
  step : σ → α → Set σ
  /-- the initial states -/
  start : Set σ
  /-- the accepting (final) states -/
  accept : Set σ

namespace NFA

variable (N : NFA α σ)

/-- If the machine could be in any state of `S`, then after reading `a` it could
be in any state reachable from *some* `s ∈ S`:

  `stepSet S a = ⋃_{s ∈ S} step s a`. -/
def stepSet (S : Set σ) (a : α) : Set σ := ⋃ s ∈ S, N.step s a

/-- Unfolding lemma: `t` is reachable from `S` by `a` iff it is reachable from
some state `s ∈ S`. -/
@[simp] theorem mem_stepSet (S : Set σ) (a : α) (t : σ) :
    t ∈ N.stepSet S a ↔ ∃ s ∈ S, t ∈ N.step s a := by
  simp [stepSet]

/-- Run the NFA starting from the set of states `S` on the word `w`, returning
the set of states it could be in at the end. -/
def evalFrom (S : Set σ) : List α → Set σ
  | []     => S
  | a :: w => evalFrom (N.stepSet S a) w

/-- Run the NFA from its initial states. -/
def eval (w : List α) : Set σ := N.evalFrom N.start w

/-- The language of an NFA: a word is accepted if **at least one** possible run
ends in an accepting state. -/
def accepts : Set (List α) := {w | ∃ s ∈ N.eval w, s ∈ N.accept}

end NFA

/-! ## Part 3 – Easy direction: every DFA is an NFA

A DFA is just an NFA in which every set of choices is a *singleton*:
`step s a = {M.step s a}` and `start = {M.start}`. -/

namespace DFA

variable (M : DFA α σ)

/-- View a DFA as an NFA (same states, same alphabet). -/
def toNFA : NFA α σ where
  step s a := {M.step s a}
  start    := {M.start}
  accept   := M.accept

/-- One step: from the singleton `{s}`, the NFA can only go to `{M.step s a}`. -/
theorem toNFA_stepSet (s : σ) (a : α) :
    M.toNFA.stepSet {s} a = {M.step s a} := by
  ext t
  simp [toNFA]

/-- Whole word: if the NFA starts in the singleton `{s}`, it stays a singleton,
and that single state is exactly the state the DFA reaches.

Proof by induction on the word `w`. -/
theorem toNFA_evalFrom (s : σ) (w : List α) :
    M.toNFA.evalFrom {s} w = {M.evalFrom s w} := by
  induction w generalizing s with
  | nil =>
    -- Empty word: both sides are just `{s}`.
    rfl
  | cons a w ih =>
    -- Word `a :: w`. Unfold one step on each side ...
    change M.toNFA.evalFrom (M.toNFA.stepSet {s} a) w = {M.evalFrom (M.step s a) w}
    -- ... the NFA moves from `{s}` to `{M.step s a}` ...
    rw [toNFA_stepSet]
    -- ... and the induction hypothesis (starting at `M.step s a`) finishes.
    exact ih (M.step s a)

/-- **The DFA and its NFA version accept the same language.** -/
theorem toNFA_accepts : M.toNFA.accepts = M.accepts := by
  ext w
  -- The NFA ends in the set `{M.eval w}` ...
  have h : M.toNFA.eval w = {M.eval w} := M.toNFA_evalFrom M.start w
  -- Unfold both acceptance conditions (`M.toNFA.accept` is `M.accept`) ...
  change (∃ s ∈ M.toNFA.eval w, s ∈ M.accept) ↔ M.eval w ∈ M.accept
  -- ... replace the NFA's final set by the singleton `{M.eval w}` ...
  rw [h]
  -- ... and "some state of `{x}` is accepting" just means "`x` is accepting".
  simp

end DFA

/-! ## Part 4 – Hard direction: the subset (powerset) construction

Given an NFA `N` with states `σ`, we build a DFA whose states are **sets of
states of `N`**, i.e. the type `Set σ`.

* A DFA state `S` means: "`N` could currently be in any state of `S`".
* From `S`, reading `a`, the DFA goes (deterministically!) to `N.stepSet S a`.
* The initial DFA state is the set `N.start`.
* A DFA state `S` is accepting iff it contains some accepting state of `N`.

If `σ` has `n` elements, `Set σ` has `2ⁿ` elements: still finite! That is
why the result is a *finite* automaton (see Part 5). -/

namespace NFA

variable (N : NFA α σ)

/-- The subset construction. -/
def toDFA : DFA α (Set σ) where
  step S a := N.stepSet S a
  start    := N.start
  accept   := {S | ∃ s ∈ S, s ∈ N.accept}

/-- The DFA built by the subset construction simulates the NFA exactly: running
it from the state `S` yields the same set as running the NFA from `S`.

Proof by induction on `w`. -/
theorem toDFA_evalFrom (S : Set σ) (w : List α) :
    N.toDFA.evalFrom S w = N.evalFrom S w := by
  induction w generalizing S with
  | nil =>
    -- Empty word: both sides are `S`.
    rfl
  | cons a w ih =>
    -- The DFA step `N.toDFA.step S a` is *by definition* `N.stepSet S a`,
    -- which is exactly the step the NFA takes. Apply the induction hypothesis.
    exact ih (N.stepSet S a)

/-- **The NFA and its subset-construction DFA accept the same language.** -/
theorem toDFA_accepts : N.toDFA.accepts = N.accepts := by
  ext w
  -- After reading `w`, the DFA is in the state `N.eval w` ...
  have h : N.toDFA.eval w = N.eval w := N.toDFA_evalFrom N.start w
  -- ... and that state is accepting iff it contains an accepting NFA state,
  -- which is precisely the acceptance condition of the NFA.
  change N.toDFA.eval w ∈ N.toDFA.accept ↔ ∃ s ∈ N.eval w, s ∈ N.accept
  rw [h]
  rfl

end NFA

/-! ## Part 5 – The main theorem

"Same computational power" means: the class of languages recognized by
**finite** DFAs equals the class of languages recognized by **finite** NFAs.
(We require the type of states to be `Finite`; otherwise these would not be
*finite* automata.) -/

/-- `L` is recognized by some DFA with finitely many states. -/
def IsDFALanguage (L : Set (List α)) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (M : DFA α σ), M.accepts = L

/-- `L` is recognized by some NFA with finitely many states. -/
def IsNFALanguage (L : Set (List α)) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (N : NFA α σ), N.accepts = L

/-- DFA ⟹ NFA: use the DFA itself, viewed as an NFA (same finite states). -/
theorem IsDFALanguage.toNFA {L : Set (List α)} (h : IsDFALanguage L) :
    IsNFALanguage L := by
  obtain ⟨σ, hσ, M, hM⟩ := h
  exact ⟨σ, hσ, M.toNFA, by rw [M.toNFA_accepts, hM]⟩

/-- NFA ⟹ DFA: use the subset construction. Its states are `Set σ`, which is
finite because `σ` is finite (it has `2^|σ|` elements). -/
theorem IsNFALanguage.toDFA {L : Set (List α)} (h : IsNFALanguage L) :
    IsDFALanguage L := by
  obtain ⟨σ, hσ, N, hN⟩ := h
  have : Finite (Set σ) := inferInstance   -- the powerset of a finite type is finite
  exact ⟨Set σ, this, N.toDFA, by rw [N.toDFA_accepts, hN]⟩

/-- **Main theorem (Rabin–Scott, 1959).**
A language is recognized by a finite DFA iff it is recognized by a finite NFA:
deterministic and nondeterministic finite automata have the same
computational power. -/
theorem dfa_iff_nfa (L : Set (List α)) : IsDFALanguage L ↔ IsNFALanguage L :=
  ⟨IsDFALanguage.toNFA, IsNFALanguage.toDFA⟩

end Automata
