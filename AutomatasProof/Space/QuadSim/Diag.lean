/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.Code
import AutomatasProof.LBA.DetCompl

/-!
# The simulation half of the space hierarchy, part 2: the diagonal argument

A language `Lg` that answers "no" exactly when the machine coded by the input accepts it
cannot be deterministic context-sensitive. It is enough that `Lg` gives this answer on codes of
DLBAs that **always halt**: every DCSL language has such a machine (`halting_form`, the
complement of the complement of DetCompl, which counts its steps).

So the simulator never needs a step clock: it may run forever on codes of machines that loop.
-/

namespace Automata.Space.QuadSim

open Automata.LBA

variable {α Γ σ : Type}

/-- `M` **halts** on `w`: its run reaches a configuration with no move. -/
def Halts (M : DLBA α Γ σ) (w : List α) : Prop :=
  ∃ c, Relation.ReflTransGen M.toNLBA.Next (M.toNLBA.init w) c ∧ ∀ c', ¬ M.toNLBA.Next c c'

/-- **Every DCSL language has a DLBA that always halts.** -/
theorem halting_form {L : Set (List α)} (h : L ∈ DCSL α) :
    ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : DLBA α Γ σ),
      M.accepts = L ∧ ∀ w, Halts M w := by
  obtain ⟨Γ, σ, hΓ, hσ, D, rfl⟩ := h
  refine ⟨_, _, inferInstance, inferInstance, DetCompl.compl (DetCompl.compl D), ?_,
    fun w => DetCompl.compl_halts _ w⟩
  rw [DetCompl.accepts_compl, DetCompl.accepts_compl, compl_compl]

/-- **The diagonal argument.** A language that, on the code of every always-halting DLBA,
answers the opposite of that machine, is not deterministic context-sensitive. -/
theorem not_dcsl_of_diag (ι : Lt → α) {Lg : Set (List α)}
    (hL : ∀ (Γ σ : Type) [Fintype Γ] [Fintype σ] (M : DLBA α Γ σ), Halts M (code ι M.toNLBA) →
      (code ι M.toNLBA ∈ Lg ↔ code ι M.toNLBA ∉ M.accepts)) :
    Lg ∉ DCSL α := by
  intro h
  obtain ⟨Γ, σ, hΓ, hσ, M, hM, hH⟩ := halting_form h
  have := hL Γ σ M (hH _)
  rw [hM] at this
  exact iff_not_self this

end Automata.Space.QuadSim
