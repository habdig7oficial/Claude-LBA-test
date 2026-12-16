/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Landscape

/-!
# B1: the bridge from the LBA problem to `L` versus `NL`

`LOG α` and `NLOG α` are deterministic and nondeterministic logarithmic space (`⌊log₂ m⌋`
work cells on inputs of length `m`) in the machine model of `AutomatasProof/Space/Machine.lean`.
`LEqNL α` is the statement `L = NL` over the alphabet `α`.

* `lbaEqual_of_lEqNL`: `L = NL` (over `Option α`) implies `DCSL α = CSL α` (padding).
* **`strict_log`**: so **Path B implies `L ⊊ NL`**. A proof that nondeterministic LBAs are
  stronger would separate deterministic from nondeterministic log space, which is open too.
  Any attack on Path B must therefore contain a proof of `L ≠ NL`.
* The converse, "`L ≠ NL` implies `DCSL ≠ CSL`", is **not known**: padding only goes upward
  (a collapse at small space spreads to large space, not the reverse). It is recorded as the
  open statement `StrictOfLogSep`, never assumed.
-/

namespace Automata.LBA

open Automata.Space

variable {α : Type}

/-- Deterministic logarithmic space, `L`. -/
def LOG (α : Type) : Set (Set (List α)) := DSPACE α (fun m => Nat.log 2 m)

/-- Nondeterministic logarithmic space, `NL`. -/
def NLOG (α : Type) : Set (Set (List α)) := NSPACE α (fun m => Nat.log 2 m)

/-- `L = NL` over the alphabet `α`. -/
def LEqNL (α : Type) : Prop := LOG α = NLOG α

theorem log_subset_nlog : LOG α ⊆ NLOG α := dspace_subset_nspace _ _

theorem lEqNL_iff : LEqNL α ↔ NLOG α ⊆ LOG α :=
  ⟨fun h => h ▸ subset_rfl, fun h => subset_antisymm log_subset_nlog h⟩

/-- **`L = NL` implies `DCSL = CSL`** (padding). -/
theorem lbaEqual_of_lEqNL (h : LEqNL (Option α)) : LBAEqual α :=
  lbaEqual_of_log (lEqNL_iff.mp h)

/-- **Path B implies `L ⊊ NL`.** -/
theorem strict_log (h : LBAStrict α) : LOG (Option α) ⊂ NLOG (Option α) :=
  ssubset_of_subset_not_subset log_subset_nlog (not_log_of_strict h)

/-- **Path B, in one line:** if nondeterministic LBAs are stronger over some alphabet, then
`L ≠ NL` over some alphabet. -/
theorem exists_log_sep (h : ∃ α, LBAStrict α) : ∃ β, ¬ LEqNL β := by
  obtain ⟨α, hα⟩ := h
  exact ⟨Option α, fun he => not_equal_and_strict α ⟨lbaEqual_of_lEqNL he, hα⟩⟩

/-- **Open:** the converse of `exists_log_sep`. Padding gives no way down from log space
to linear space, so a separation of `L` and `NL` is not known to separate `DCSL` and `CSL`. -/
def StrictOfLogSep : Prop := ∀ α, ¬ LEqNL (Option α) → LBAStrict α

end Automata.LBA
