/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Basic
import Mathlib.Order.RelClasses

/-!
# The first LBA problem (open since Kuroda, 1964)

> Do nondeterministic LBAs have *more* computational power than deterministic ones?

We know `DCSL ⊆ CSL` (`dcsl_subset_csl`). So exactly one of these holds:

* **Path A (equal):**     `DCSL α = CSL α`  — `LBAEqual`
* **Path B (different):** `DCSL α ⊂ CSL α` — `LBAStrict`

The open statements are recorded here as **definitions** (`Prop`s), never as
axioms or `sorry`ed theorems. Any result that depends on them takes them as an
explicit hypothesis, so nothing unproven can enter a proof by accident.
-/

namespace Automata.LBA

/-- Path A's target: deterministic and nondeterministic LBAs are equally powerful. -/
def LBAEqual (α : Type) : Prop := DCSL α = CSL α

/-- Path B's target: nondeterministic LBAs are strictly more powerful. -/
def LBAStrict (α : Type) : Prop := DCSL α ⊂ CSL α

/-- The two paths are exhaustive: since `DCSL ⊆ CSL` is proven, the answer is
exactly one of "equal" or "strictly more". -/
theorem lba_equal_or_strict (α : Type) : LBAEqual α ∨ LBAStrict α :=
  (dcsl_subset_csl α).eq_or_ssubset

/-- … and the two paths exclude each other. -/
theorem not_equal_and_strict (α : Type) : ¬ (LBAEqual α ∧ LBAStrict α) := by
  rintro ⟨hEq, hLt⟩
  exact (ne_of_ssubset hLt) hEq

end Automata.LBA
