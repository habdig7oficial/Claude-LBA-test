/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Universal.Sim
import AutomatasProof.LBA.OpenProblem

/-!
# A single language that decides the first LBA problem

The universal NLBA `U` (`AutomatasProof/LBA/Universal/`) works over the fixed alphabet `In`,
and its language `ULang` is context-sensitive (`ulang_csl`). Every NLBA `M`, over any
alphabet, reduces to it through a **block encoding**:

  `w ∈ M.accepts ↔ pre M ++ (w.map (hblk M)).flatten ++ suf M ∈ ULang` (`universal`),

where every letter becomes a block of the same length and `pre`/`suf` are one block shorter.
DCSL is closed under such inverse encodings (`dcsl_block`), so:

* **`ulang_dcsl_iff`**: `ULang ∈ DCSL In ↔ LBAEqual In`.
* **`ulang_dcsl_iff_all`**: `ULang ∈ DCSL In ↔ ∀ α, LBAEqual α`.

So the first LBA problem, over every alphabet at once, is the question of whether this one
concrete language has a deterministic LBA. Path A means building such a DLBA. Path B means
showing that `ULang` has none.
-/

namespace Automata.Universal

open Automata.LBA

/-- `M`'s language is the preimage of `ULang` under the block encoding. -/
theorem enc_preimage {α Γ σ : Type} [Fintype Γ] [Fintype σ] (M : NLBA α Γ σ) :
    {w | pre M ++ (w.map (hblk M)).flatten ++ suf M ∈ ULang} = M.accepts :=
  Set.ext fun w => (universal M w).symm

/-- If `ULang` is deterministic, so is every context-sensitive language. -/
theorem csl_subset_of_ulang (hU : ULang ∈ DCSL In) (α : Type) : CSL α ⊆ DCSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, rfl⟩
  rw [← enc_preimage M]
  exact dcsl_block hU (BB M - 1) (pre M) (suf M) (hblk M) (pre_len M) (suf_len M) (hblk_len M)

/-- **`ULang` is complete for the first LBA problem, over every alphabet.** -/
theorem ulang_dcsl_iff_all : ULang ∈ DCSL In ↔ ∀ α : Type, LBAEqual α := by
  constructor
  · intro hU α
    exact (dcsl_subset_csl α).antisymm (csl_subset_of_ulang hU α)
  · intro h
    have : DCSL In = CSL In := h In
    rw [this]
    exact ulang_csl

/-- **`ULang` is complete for the first LBA problem.** -/
theorem ulang_dcsl_iff : ULang ∈ DCSL In ↔ LBAEqual In := by
  constructor
  · intro hU
    exact ulang_dcsl_iff_all.mp hU In
  · intro h
    have : DCSL In = CSL In := h
    rw [this]
    exact ulang_csl

/-- Settling the problem over the alphabet `In` settles it over every alphabet. -/
theorem lbaEqual_In_iff : LBAEqual In ↔ ∀ α : Type, LBAEqual α :=
  ulang_dcsl_iff.symm.trans ulang_dcsl_iff_all

end Automata.Universal
