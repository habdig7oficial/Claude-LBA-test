/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.OpenProblem
import AutomatasProof.LBA.DetCompl
import AutomatasProof.LBA.Complement
import AutomatasProof.Space.ToLBA

/-!
# The first LBA problem: what the proven results say about it

This file collects consequences of the theorems proven so far for the open question
`DCSL = CSL?` (`LBAEqual` versus `LBAStrict`).

* **Path B needs `L ≠ NL`** (`not_log_of_strict`): a proof that nondeterministic LBAs are
  strictly stronger would also separate deterministic from nondeterministic logarithmic
  space, another famous open problem. This is the contrapositive of `lbaEqual_of_log`.
* **Complement cannot separate the classes.** Both classes are closed under complement:
  `dcsl_compl` (count the steps) and `csl_compl` (Immerman–Szelepcsényi). So
  - a separating language comes in a pair: `L` and `Lᶜ` both separate
    (`strict_iff_pair`);
  - `LBAEqual` is equivalent to "every co-context-sensitive language is
    deterministic" (`equal_iff_co`). Before Immerman–Szelepcsényi this was a stronger
    statement than `LBAEqual`.
-/

namespace Automata.LBA

open Automata.Space

variable {α : Type}

/-- **Path B implies `L ≠ NL`** (over the padded alphabet). -/
theorem not_log_of_strict (h : LBAStrict α) :
    ¬ (NSPACE (Option α) (fun m => Nat.log 2 m) ⊆ DSPACE (Option α) (fun m => Nat.log 2 m)) :=
  fun hLNL => not_equal_and_strict α ⟨lbaEqual_of_log hLNL, h⟩

theorem compl_mem_csl_iff {L : Set (List α)} : Lᶜ ∈ CSL α ↔ L ∈ CSL α :=
  ⟨fun h => compl_compl L ▸ csl_compl h, csl_compl⟩

theorem compl_mem_dcsl_iff {L : Set (List α)} : Lᶜ ∈ DCSL α ↔ L ∈ DCSL α :=
  ⟨fun h => compl_compl L ▸ dcsl_compl h, dcsl_compl⟩

/-- **Separating languages come in complementary pairs.** -/
theorem strict_iff_pair : LBAStrict α ↔
    ∃ L ∈ CSL α, L ∉ DCSL α ∧ Lᶜ ∈ CSL α ∧ Lᶜ ∉ DCSL α := by
  constructor
  · intro h
    obtain ⟨L, hL, hnL⟩ := Set.exists_of_ssubset h
    exact ⟨L, hL, hnL, csl_compl hL, fun h' => hnL (compl_mem_dcsl_iff.mp h')⟩
  · rintro ⟨L, hL, hnL, -, -⟩
    exact (dcsl_subset_csl α).ssubset_of_not_subset fun hsub => hnL (hsub hL)

/-- **`LBAEqual` is equivalent to "co-CSL ⊆ DCSL".** -/
theorem equal_iff_co : LBAEqual α ↔ ∀ L ∈ CSL α, Lᶜ ∈ DCSL α := by
  constructor
  · intro h L hL
    rw [LBAEqual] at h
    rw [h]
    exact csl_compl hL
  · intro h
    refine subset_antisymm (dcsl_subset_csl α) fun L hL => ?_
    exact compl_mem_dcsl_iff.mp (h L hL)

end Automata.LBA
