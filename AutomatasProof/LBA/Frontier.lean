/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.ReachForm
import AutomatasProof.LBA.Landscape
import AutomatasProof.Space.ProgAPI
import AutomatasProof.Space.Savitch.Short

/-!
# The frontier: every proven equivalent form of the first LBA problem

This file collects the equivalent forms of the first LBA problem in one place. It is the entry
point for work on either hypothesis:

* **nondeterminism does not help** (`AllEqual`): plug in a deterministic algorithm via
  `allEqual_of_reach_dspace`;
* **nondeterminism helps** (`¬ AllEqual`): any one of the equivalent forms must fail.

Proven equivalences (`AllEqual` = `∀ α, LBAEqual α`):

| form | theorem |
|---|---|
| one universal language is deterministic | `allEqual_iff_ulang` |
| over the single alphabet `In` | `allEqual_iff_In` |
| s–t reachability of every LBA is a DLBA language | `allEqual_iff_reach` |
| … decidable with `n` deterministic work cells | `allEqual_iff_reach_dspace` |
| … with `(m+1)·n` cells, any fixed `m` (one direction) | `allEqual_of_reach_dspace` |
| complements of CSL languages are deterministic | `allEqual_iff_co` |

**What a "linear walk algorithm" must be.** `allEqual_of_reach_dspace` asks for a
*deterministic* machine deciding reachability between two configurations of a fixed LBA with
`O(n)` **work cells**, `n` being the size of one configuration. Time is not the issue: the
configuration graph has `2^O(n)` vertices. Randomness does not suffice either, unless it is
removed. Reingold's undirected method does not apply: the graphs are directed.
-/

namespace Automata.LBA.Frontier

open Automata.Space Automata.Universal Reach

/-- **The first LBA problem, over every alphabet at once.** -/
def AllEqual : Prop := ∀ α : Type, LBAEqual α

theorem allEqual_iff_ulang : AllEqual ↔ ULang ∈ DCSL In := ulang_dcsl_iff_all.symm

theorem allEqual_iff_In : AllEqual ↔ LBAEqual In := lbaEqual_In_iff.symm

theorem allEqual_iff_reach : AllEqual ↔
    ∀ (α Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ),
      ReachL M ∈ DCSL (Ltr Γ σ) :=
  lbaEqual_iff_reach

theorem allEqual_iff_reach_dspace : AllEqual ↔
    ∀ (α Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ),
      ReachL M ∈ DSPACE (Ltr Γ σ) (fun n => n) := by
  rw [allEqual_iff_reach]
  simp only [dcsl_eq_dspace]

/-- **The plug-in theorem.** A deterministic reachability algorithm for LBA configuration
graphs using `(m + 1) · n` work cells, for any fixed `m`, settles the problem: `DCSL = CSL`. -/
theorem allEqual_of_reach_dspace (m : ℕ)
    (H : ∀ (α Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ),
      ReachL M ∈ DSPACE (Ltr Γ σ) (fun n => (m + 1) * n)) : AllEqual :=
  allEqual_iff_reach.mpr fun α Γ σ hΓ hσ M =>
    Compress.dspace_mul_subset_dcsl _ m (H α Γ σ hΓ hσ M)

theorem allEqual_iff_co : AllEqual ↔ ∀ α : Type, ∀ L ∈ CSL α, Lᶜ ∈ DCSL α :=
  forall_congr' fun _ => equal_iff_co

/-- Nondeterminism helps somewhere iff it helps over `In`. -/
theorem not_allEqual_iff : ¬ AllEqual ↔ LBAStrict In := by
  rw [allEqual_iff_In]
  constructor
  · intro h
    exact (lba_equal_or_strict In).resolve_left h
  · intro h he
    exact not_equal_and_strict In ⟨he, h⟩

/-- **The plug-in theorem for programs.** A deterministic block program (Space/ProgAPI.lean)
deciding the reachability problem of every LBA with a constant number of blocks settles the
first LBA problem: `DCSL = CSL`. -/
theorem allEqual_of_reach_prog
    (H : ∀ (α Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ),
      ∃ (Cw TS Ins : Type) (_ : Fintype Cw) (_ : Fintype TS) (_ : Fintype Ins)
        (P : Ins → BlockProg.Kind (Ltr Γ σ) Cw TS Ins) (I0 : Ins) (dflt : Cw) (accI : Set Ins)
        (K : ℕ), 1 ≤ K ∧ ProgAPI.Decides P I0 dflt accI (fun _ => K) (ReachL M)) :
    AllEqual :=
  allEqual_iff_reach.mpr fun α Γ σ hΓ hσ M => by
    obtain ⟨Cw, TS, Ins, _, _, _, P, I0, dflt, accI, K, hK, hP⟩ := H α Γ σ hΓ hσ M
    exact ProgAPI.dcsl_of_decides hP hK

/-! ## Part A1: short runs -/

/-- **Open (A1).** Are languages of linear-space machines with polynomially short accepting
runs always in deterministic linear space? Proven: they are in `DSPACE(n log n)`
(`SavitchTM.short_dspace`). -/
def ShortRunsLinear : Prop :=
  ∀ (α Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NTM α Γ σ) (c : ℕ),
    SavitchTM.ShortRuns M c → M.lang (fun n => n) ∈ DSPACE α (fun n => n)

/-- `ShortRunsLinear` is a special case of the first LBA problem: refuting it would show that
nondeterminism helps. -/
theorem shortRunsLinear_of_allEqual (h : AllEqual) : ShortRunsLinear := by
  intro α Γ σ hΓ hσ M c _
  have hN : M.lang (fun n => n) ∈ CSL α := by
    rw [csl_eq_nspace]
    exact ⟨Γ, σ, hΓ, hσ, M, rfl⟩
  rw [← dcsl_eq_dspace, show DCSL α = CSL α from h α]
  exact hN

end Automata.LBA.Frontier
