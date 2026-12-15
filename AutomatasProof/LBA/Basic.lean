/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation

/-!
# Linear bounded automata (LBAs) – the common foundation

A **linear bounded automaton** is a Turing machine that may only use the tape
cells that originally hold its input (plus two *endmarkers*, one on each side).
So on an input of length `n` the tape has exactly `n + 2` cells:

```
  cell:   0     1     2    ...    n     n+1
        ┌────┬─────┬─────┬─────┬─────┬────┐
        │ ⊢  │ w₁  │ w₂  │ ... │ wₙ  │ ⊣  │
        └────┴─────┴─────┴─────┴─────┴────┘
          ▲
         head (starts on the left endmarker)
```

* A **nondeterministic** LBA (NLBA) may have several possible moves at each step.
  The languages it recognizes are the *context-sensitive languages* (`CSL`).
* A **deterministic** LBA (DLBA) has at most one possible move at each step.
  The languages it recognizes are the *deterministic context-sensitive languages* (`DCSL`).

This file contains:

* **Part 1** – the definition of NLBAs, configurations, one step, and acceptance;
* **Part 2** – the key finiteness fact: an NLBA on a word of length `n` has only
  `|σ| · (n+2) · |Γ|^(n+2)` configurations (`config_card`);
* **Part 3** – DLBAs, and the proof that every DLBA is an NLBA
  (`dcsl_subset_csl`), mirroring `DFA.toNFA` in `AutomatasProof/DFAEquivNFA.lean`.

Whether the converse inclusion `CSL ⊆ DCSL` holds is the famous open
**first LBA problem** (Kuroda, 1964); see `AutomatasProof/LBA/OpenProblem.lean`.
-/

namespace Automata.LBA

/-- The direction in which the head moves after a step. -/
inductive Dir
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-! ## Part 1 – Nondeterministic LBAs -/

/-- A nondeterministic linear bounded automaton.

* `α` – the input alphabet;
* `Γ` – the tape alphabet (what may be written on the tape);
* `σ` – the states.

Finiteness of `Γ` and `σ` is *not* part of the structure; it is required when we
define the language classes `CSL` and `DCSL`. -/
structure NLBA (α Γ σ : Type) where
  /-- how an input letter is written on the tape -/
  embed : α → Γ
  /-- the left endmarker `⊢` -/
  lmark : Γ
  /-- the right endmarker `⊣` -/
  rmark : Γ
  /-- possible moves: in state `q`, reading `g`, the machine may pick any
  `(q', g', d) ∈ step q g`: go to state `q'`, write `g'`, move the head in direction `d` -/
  step : σ → Γ → Set (σ × Γ × Dir)
  /-- the initial state -/
  start : σ
  /-- the accepting states -/
  accept : Set σ

variable {α Γ σ : Type}

/-- Move a head position on a tape with `m + 1` cells. The head can never leave
the tape: at the left end, `left` does nothing (natural-number subtraction
stops at `0`); at the right end, `right` does nothing. **This is where the
"linear bound" is enforced:** no position outside the tape exists at all. -/
def move {m : ℕ} (i : Fin (m + 1)) : Dir → Fin (m + 1)
  | .left  => ⟨i - 1, by omega⟩
  | .stay  => i
  | .right => if h : (i : ℕ) + 1 < m + 1 then ⟨i + 1, h⟩ else i

/-- A **configuration** (a snapshot of the machine) on an input of length `n`:
the current state, the head position, and the contents of the `n + 2` cells. -/
abbrev Config (Γ σ : Type) (n : ℕ) : Type := σ × Fin (n + 2) × (Fin (n + 2) → Γ)

namespace NLBA

variable (M : NLBA α Γ σ)

/-- The initial tape for input `w`: `⊢ w₁ … wₙ ⊣`. -/
def initTape (w : List α) : Fin (w.length + 2) → Γ := fun i =>
  if (i : ℕ) = 0 then M.lmark
  else if h : (i : ℕ) - 1 < w.length then M.embed (w.get ⟨i - 1, h⟩)
  else M.rmark

/-- The initial configuration: start state, head on `⊢`, tape `⊢ w ⊣`. -/
def init (w : List α) : Config Γ σ w.length := (M.start, 0, M.initTape w)

/-- One computation step `c ⟶ c'`: read the symbol under the head, choose an
allowed move, then change state, overwrite the cell, and move the head. -/
def Next {n : ℕ} (c c' : Config Γ σ n) : Prop :=
  ∃ q' g' d, (q', g', d) ∈ M.step c.1 (c.2.2 c.2.1) ∧
    c' = (q', move c.2.1 d, Function.update c.2.2 c.2.1 g')

/-- `M` accepts `w` if **some** sequence of steps (zero or more) leads from the
initial configuration to a configuration with an accepting state.
`Relation.ReflTransGen` is Mathlib's "reachable in finitely many steps". -/
def accepts : Set (List α) :=
  {w | ∃ c, Relation.ReflTransGen M.Next (M.init w) c ∧ c.1 ∈ M.accept}

end NLBA

/-! ## Part 2 – There are only exponentially many configurations

This finiteness fact underlies every known result about LBAs. On an input of
length `n` a machine can be in at most `|σ| · (n+2) · |Γ|^(n+2)` different
configurations, which is `2^O(n)`. So the question "is an accepting configuration
reachable?" is a reachability question in a **finite** (but exponentially large)
graph. Both attack paths (Path A: equal, Path B: different) are ultimately about
how much *space* a deterministic machine needs to answer this question. -/

/-- With finitely many states and tape symbols, there are finitely many
configurations. Lean finds this instance automatically. -/
example [Fintype Γ] [Fintype σ] (n : ℕ) : Fintype (Config Γ σ n) := inferInstance

/-- **The configuration count.** -/
theorem config_card [Fintype Γ] [Fintype σ] (n : ℕ) :
    Fintype.card (Config Γ σ n) =
      Fintype.card σ * ((n + 2) * Fintype.card Γ ^ (n + 2)) := by
  simp [Config, Fintype.card_prod, Fintype.card_fin]

/-! ## Part 3 – Deterministic LBAs

A DLBA has **at most one** move in each situation: `step q g` is an `Option`.
`none` means "no move: the machine halts". -/

/-- A deterministic linear bounded automaton. -/
structure DLBA (α Γ σ : Type) where
  /-- how an input letter is written on the tape -/
  embed : α → Γ
  /-- the left endmarker `⊢` -/
  lmark : Γ
  /-- the right endmarker `⊣` -/
  rmark : Γ
  /-- the unique move, if any -/
  step : σ → Γ → Option (σ × Γ × Dir)
  /-- the initial state -/
  start : σ
  /-- the accepting states -/
  accept : Set σ

namespace DLBA

variable (M : DLBA α Γ σ)

/-- View a DLBA as an NLBA: the set of moves is `{x}` when `step q g = some x`,
and `∅` when `step q g = none`. Same idea as `DFA.toNFA`. -/
def toNLBA : NLBA α Γ σ where
  embed  := M.embed
  lmark  := M.lmark
  rmark  := M.rmark
  step q g := {x | M.step q g = some x}
  start  := M.start
  accept := M.accept

/-- A DLBA accepts exactly what it accepts as an NLBA. The *notion* of
acceptance is the same; only the machine is restricted. -/
def accepts : Set (List α) := M.toNLBA.accepts

/-- **Determinism, formally:** every configuration of `M.toNLBA` has *at most one*
successor. -/
theorem next_unique {n : ℕ} {c c₁ c₂ : Config Γ σ n}
    (h₁ : M.toNLBA.Next c c₁) (h₂ : M.toNLBA.Next c c₂) : c₁ = c₂ := by
  obtain ⟨q₁, g₁, d₁, hm₁, rfl⟩ := h₁
  obtain ⟨q₂, g₂, d₂, hm₂, rfl⟩ := h₂
  -- Both moves are the value of the same `Option`, so they are equal.
  have hm₁' : M.step c.1 (c.2.2 c.2.1) = some (q₁, g₁, d₁) := hm₁
  have hm₂' : M.step c.1 (c.2.2 c.2.1) = some (q₂, g₂, d₂) := hm₂
  rw [hm₁'] at hm₂'
  cases hm₂'
  rfl

end DLBA

/-! ## The two language classes -/

/-- **Context-sensitive languages**: languages accepted by some NLBA with finitely
many states and tape symbols. -/
def CSL (α : Type) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ), M.accepts = L}

/-- **Deterministic context-sensitive languages**: languages accepted by some DLBA
with finitely many states and tape symbols. -/
def DCSL (α : Type) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : DLBA α Γ σ), M.accepts = L}

/-- **The easy direction (known):** every deterministic LBA is a nondeterministic
LBA, so `DCSL ⊆ CSL`. In words: nondeterministic LBAs have *at least* the power
of deterministic ones. -/
theorem dcsl_subset_csl (α : Type) : DCSL α ⊆ CSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, hM⟩
  exact ⟨Γ, σ, hΓ, hσ, M.toNLBA, hM⟩

end Automata.LBA
