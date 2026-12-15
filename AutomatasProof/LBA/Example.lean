/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# A worked example: a DLBA for `aⁿbⁿcⁿ`

`{aⁿbⁿcⁿ | n ≥ 0}` is the textbook context-sensitive language that is **not**
context-free. This file builds a deterministic LBA for it and *runs* it inside Lean.

* **Part 1** – running a DLBA: `stepC` computes the unique next configuration, and
  `next_iff` shows that it agrees with the relation `Next`. Two checkers follow:
  - `accB k c` checks "an accepting configuration within `k` steps";
  - `rejB k c` checks "halts within `k` steps without ever accepting".
  Their soundness theorems (`accepts_of_accB`, `not_accepts_of_rejB`) turn a finite
  computation into a proof about `accepts`.
* **Part 2** – the machine `abcM`. First it checks that the input has the form `a*b*c*`.
  Then, round after round, it crosses off one `a`, one `b` and one `c`, and it accepts
  when only crossed cells are left.
* **Part 3** – sanity checks, proven by `decide` (the kernel really runs the machine).
-/

namespace Automata.LBA

variable {α Γ σ : Type}

/-! ## Part 1 – Running a deterministic LBA -/

namespace DLBA

variable (M : DLBA α Γ σ)

/-- The unique next configuration, or `none` if the machine halts. -/
def stepC {n : ℕ} (c : Config Γ σ n) : Option (Config Γ σ n) :=
  (M.step c.1 (c.2.2 c.2.1)).map fun x => (x.1, move c.2.1 x.2.2, Function.update c.2.2 c.2.1 x.2.1)

/-- `stepC` computes exactly the step relation. -/
theorem next_iff {n : ℕ} {c c' : Config Γ σ n} : M.toNLBA.Next c c' ↔ M.stepC c = some c' := by
  constructor
  · rintro ⟨q', g', d, hm, rfl⟩
    have : M.step c.1 (c.2.2 c.2.1) = some (q', g', d) := hm
    simp [stepC, this]
  · intro h
    unfold stepC at h
    cases hs : M.step c.1 (c.2.2 c.2.1) with
    | none => rw [hs] at h; cases h
    | some x =>
      rw [hs] at h
      obtain ⟨q', g', d⟩ := x
      refine ⟨q', g', d, hs, ?_⟩
      simp only [Option.map_some, Option.some.injEq] at h
      exact h.symm

variable [DecidablePred (· ∈ M.accept)]

/-- "Some configuration within `k` steps of `c` accepts." -/
def accB {n : ℕ} : ℕ → Config Γ σ n → Bool
  | 0, c => decide (c.1 ∈ M.accept)
  | k + 1, c => decide (c.1 ∈ M.accept) ||
      match M.stepC c with
      | none => false
      | some c' => accB k c'

/-- "Within `k` steps of `c` the machine halts, and it never accepts on the way." -/
def rejB {n : ℕ} : ℕ → Config Γ σ n → Bool
  | 0, _ => false
  | k + 1, c => !decide (c.1 ∈ M.accept) &&
      match M.stepC c with
      | none => true
      | some c' => rejB k c'

theorem reach_of_accB {n : ℕ} : ∀ (k : ℕ) (c : Config Γ σ n), M.accB k c = true →
    ∃ c', Relation.ReflTransGen M.toNLBA.Next c c' ∧ c'.1 ∈ M.accept
  | 0, c, h => ⟨c, .refl, by simpa [accB] using h⟩
  | k + 1, c, h => by
    simp only [accB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨c, .refl, h⟩
    · cases hs : M.stepC c with
      | none => rw [hs] at h; cases h
      | some c' =>
        rw [hs] at h
        obtain ⟨c'', h1, h2⟩ := reach_of_accB k c' h
        exact ⟨c'', .head ((M.next_iff).mpr hs) h1, h2⟩

theorem not_reach_of_rejB {n : ℕ} : ∀ (k : ℕ) (c : Config Γ σ n), M.rejB k c = true →
    ∀ c', Relation.ReflTransGen M.toNLBA.Next c c' → c'.1 ∉ M.accept
  | 0, c, h => by simp [rejB] at h
  | k + 1, c, h => by
    intro c' hr
    simp only [rejB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨hna, h⟩ := h
    rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c1, hn, hr'⟩
    · exact hna
    · rw [(M.next_iff).mp hn] at h
      exact not_reach_of_rejB k c1 h c' hr'

/-- **A finite accepting run proves acceptance.** -/
theorem accepts_of_accB (w : List α) (k : ℕ) (h : M.accB k (M.toNLBA.init w) = true) :
    w ∈ M.accepts :=
  M.reach_of_accB k _ h

/-- **A finite rejecting run proves rejection** (a DLBA has only one run). -/
theorem not_accepts_of_rejB (w : List α) (k : ℕ) (h : M.rejB k (M.toNLBA.init w) = true) :
    w ∉ M.accepts := by
  rintro ⟨c, hr, hc⟩
  exact M.not_reach_of_rejB k _ h c hr hc

end DLBA

/-! ## Part 2 – The machine for `aⁿbⁿcⁿ` -/

namespace ABC

/-- The input letters. -/
inductive Letter
  | a
  | b
  | c
  deriving DecidableEq, Fintype

/-- The tape symbols: the letters, a crossed-off cell `x`, and the endmarkers. -/
inductive Tape
  | a
  | b
  | c
  | x
  | lm
  | rm
  deriving DecidableEq, Fintype

/-- The states. -/
inductive St
  /-- form check: still reading `a`s -/
  | ra
  /-- form check: reading `b`s -/
  | rb
  /-- form check: reading `c`s -/
  | rc
  /-- form check passed: return to `⊢` -/
  | back
  /-- crossing: look for an `a` -/
  | s0
  /-- crossing: look for a `b` -/
  | s1
  /-- crossing: look for a `c` -/
  | s2
  /-- crossing: return to `⊢` -/
  | s3
  /-- accept -/
  | acc
  deriving DecidableEq, Fintype

open St
open Tape (x lm rm)

/-- The transition function. `none` means "halt" (and reject, unless the state is `acc`). -/
def step : St → Tape → Option (St × Tape × Dir)
  -- check that the input has the form `a*b*c*`
  | ra, lm => some (ra, lm, .right)
  | ra, .a => some (ra, .a, .right)
  | ra, .b => some (rb, .b, .right)
  | ra, .c => some (rc, .c, .right)
  | ra, rm => some (back, rm, .left)
  | rb, .b => some (rb, .b, .right)
  | rb, .c => some (rc, .c, .right)
  | rb, rm => some (back, rm, .left)
  | rc, .c => some (rc, .c, .right)
  | rc, rm => some (back, rm, .left)
  | back, lm => some (s0, lm, .right)
  | back, g => some (back, g, .left)
  -- one round: cross off an `a`, a `b` and a `c`
  | s0, x => some (s0, x, .right)
  | s0, .a => some (s1, x, .right)
  | s0, rm => some (acc, rm, .stay)
  | s1, .a => some (s1, .a, .right)
  | s1, x => some (s1, x, .right)
  | s1, .b => some (s2, x, .right)
  | s2, .b => some (s2, .b, .right)
  | s2, x => some (s2, x, .right)
  | s2, .c => some (s3, x, .right)
  | s3, lm => some (s0, lm, .right)
  | s3, g => some (s3, g, .left)
  | _, _ => none

/-- How an input letter is written on the tape. -/
def embed : Letter → Tape
  | .a => .a
  | .b => .b
  | .c => .c

/-- **The DLBA for `aⁿbⁿcⁿ`.** -/
def abcM : DLBA Letter Tape St where
  embed := embed
  lmark := lm
  rmark := rm
  step := step
  start := ra
  accept := {q | q = acc}

instance : DecidablePred (· ∈ abcM.accept) := fun q => inferInstanceAs (Decidable (q = acc))

/-! ## Part 3 – Sanity checks, by running the machine -/

theorem accepts_nil : ([] : List Letter) ∈ abcM.accepts :=
  abcM.accepts_of_accB _ 10 (by decide +kernel)

theorem accepts_abc : ([.a, .b, .c] : List Letter) ∈ abcM.accepts :=
  abcM.accepts_of_accB _ 40 (by decide +kernel)

theorem accepts_aabbcc : ([.a, .a, .b, .b, .c, .c] : List Letter) ∈ abcM.accepts :=
  abcM.accepts_of_accB _ 100 (by decide +kernel)

/-- Too few `c`s. -/
theorem rejects_aabbc : ([.a, .a, .b, .b, .c] : List Letter) ∉ abcM.accepts :=
  abcM.not_accepts_of_rejB _ 100 (by decide +kernel)

/-- The right counts, the wrong order (the form check catches it). -/
theorem rejects_abcabc : ([.a, .b, .c, .a, .b, .c] : List Letter) ∉ abcM.accepts :=
  abcM.not_accepts_of_rejB _ 100 (by decide +kernel)

/-- The wrong order inside a block. -/
theorem rejects_acb : ([.a, .c, .b] : List Letter) ∉ abcM.accepts :=
  abcM.not_accepts_of_rejB _ 40 (by decide +kernel)

end ABC

end Automata.LBA
