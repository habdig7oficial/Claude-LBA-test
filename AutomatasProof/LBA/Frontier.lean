/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.ReachForm
import AutomatasProof.LBA.Landscape
import AutomatasProof.Space.ProgAPI
import AutomatasProof.Space.Savitch.Short
import AutomatasProof.LBA.LogBridge
import AutomatasProof.CFG.TwoLimSim
import AutomatasProof.LBA.Budget
import AutomatasProof.LBA.TwoWay.Hennie
import AutomatasProof.LBA.TwoWay.KLimited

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
| exponential guess budgets suffice | `allEqual_iff_budgetExp` |

Proven consequences of `L = NL`: `allEqual_of_lEqNL`, `shortRunsLinear_of_lEqNL`. Proven
consequence of `DCSL ≠ CSL`: `L ≠ NL` (`LogBridge.strict_log`).

## Restricted models: where the answer is known

| model | answer | theorem |
|---|---|---|
| one-limited (each cell rewritten once) | equal (regular) | `olcsl_eq_oldcsl` |
| crossing-bounded | equal (regular) | `cbcsl_eq_cbdcsl` |
| linear time, every run (Hennie) | equal (regular) | `ltcsl_eq_ltdcsl` |
| guess one letter per cell, then decide | equal | `Guess.dcsl_proj` |
| `≤ b · n` branching steps on some accepting run | equal | `budgetSuffices_linear` |
| two-limited (each cell rewritten twice) | **strict** | `TwoWay.twoLimitedSep` |
| `k`-limited, `k = 1` / `k = 2` | equal / **strict** | `TwoWay.klcsl_one_eq`, `TwoWay.klSep_two` |

Read together, the table shows that every restricted model where the answer is known differs
from a general LBA in one specific way: bounded rewriting, bounded crossing, linear time, or
linearly many guesses. Removing that restriction (polynomially many guesses `BudgetPoly`,
`n^c` crossings, `n log n` time) leads back to an open statement.

Known in the literature, not formalized here:
* **d-limited, every d ≥ 2: strict** (the classes are `TwoWay.KLCSL`; Hibbard's theorem is
  the target `TwoWay.HibbardCFL`). Nondeterministic d-limited automata accept exactly the
  context-free languages (Hibbard 1967). The deterministic ones form a strict hierarchy, all
  inside the context-free languages (Hibbard 1967; for d = 2 they are exactly the
  deterministic ones, Pighizzini–Pisoni 2015). So deterministic d-limited ⊊ deterministic
  (d+1)-limited ⊆ CFL = nondeterministic d-limited. Example: a deterministic 3-limited
  automaton accepts `{aⁿbⁿc} ∪ {aⁿb²ⁿd}`, which is not deterministic context-free.
* **One-tape machines in linear time: strict for the best accepting run, equal for all
  runs.** Deterministic one-tape machines in time `o(n log n)` accept only regular languages
  (Hennie; Trakhtenbrot; Hartmanis; Kobayashi). The same holds for nondeterministic ones when
  *every* run is bounded (Tadaki–Yamakami–Lin 2010). If only the *shortest accepting* run
  counts, linear time already accepts non-regular languages (Wagner–Wechsung 1986), even
  NP-complete ones (Michel 1991). Such machines are LBAs (linear time bounds the space).
  The equal half is formalized (`TwoWay.ltcsl_eq_ltdcsl`, by cutting and pasting at every
  boundary). The strict half is not: Michel's witness is an elaborate construction, and the
  simple candidates (`aⁱbʲ` with `i ≠ j`, palindromes) need about `n log n` steps.

In every restricted model where nondeterminism provably helps, the deterministic machine is
weak in a way a general DLBA is not: it can rewrite a cell only boundedly often, or run only
linearly long. Neither restriction says anything about general DLBAs, which may rewrite cells
and run for `2^O(n)` steps.

**The guess budget.** Count only the *branching* steps of a run (`Replay.Budget`): steps where
the machine has more than one move. `BudgetSuffices F`: every NLBA with budget `F b n` (some
`b`) is deterministic. Linear budgets suffice (`budgetSuffices_linear`). Every NLBA has budget
`b ^ (n + 2)` (`Replay.budget_exp`), so exponential budgets suffice exactly when
`DCSL = CSL` (`allEqual_iff_budgetExp`). Polynomial budgets (`BudgetPoly`) are open, and they
are where the method stops. The replay machine stores its `b · n` choices on the tape: one
certificate symbol per cell. `n²` choices no longer fit in linear space, and enumerating them
deterministically is exactly the Savitch-type search this whole question is about. So the
first LBA problem asks: **does an LBA that needs superlinearly many real choices exist?**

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
(`SavitchTM.short_dspace`).

Why tree-evaluation methods (Cook–Mertz) do not apply directly: Savitch's recursion asks
whether *some* midpoint configuration works. That is an OR over `2^O(n)` midpoints at each
level, not the evaluation of a fixed function of two small child values, which is what tree
evaluation needs. -/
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

/-- `L = NL` (over every alphabet) settles the first LBA problem: `DCSL = CSL`. -/
theorem allEqual_of_lEqNL (h : ∀ β : Type, LEqNL β) : AllEqual :=
  fun α => lbaEqual_of_lEqNL (h (Option α))

/-- **A4 (obstruction).** `L = NL` gives `ShortRunsLinear`. So a counterexample to
`ShortRunsLinear` (a short-run linear-space language outside `DSPACE(n)`) would separate `L` from
`NL`: refuting it is no easier than Path B. Proving it is a special case of Path A: it would beat
Savitch's `n log n` bound for short runs (`SavitchTM.short_dspace`). Both directions are open. -/
theorem shortRunsLinear_of_lEqNL (h : ∀ β : Type, LEqNL β) : ShortRunsLinear :=
  shortRunsLinear_of_allEqual (allEqual_of_lEqNL h)

/-! ## The guess budget -/

/-- **Budgets `F b` suffice**: every NLBA with budget `F b` for some `b` accepts a
deterministic context-sensitive language. -/
def BudgetSuffices (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (α Γ σ : Type) [Fintype Γ] [Fintype σ] (M : NLBA α Γ σ) (b : ℕ),
    Replay.Budget M (F b) → M.accepts ∈ DCSL α

/-- **Proven:** linear budgets suffice. -/
theorem budgetSuffices_linear : BudgetSuffices fun b n => b * n :=
  fun _ _ _ _ _ M b hB => Replay.dcsl_of_budget (M := M) b hB

/-- **Open (A2):** polynomial budgets suffice. -/
def BudgetPoly : Prop := BudgetSuffices fun b n => n ^ b

/-- If `DCSL = CSL`, every budget suffices. -/
theorem budgetSuffices_of_allEqual (h : AllEqual) (F : ℕ → ℕ → ℕ) : BudgetSuffices F :=
  fun α _ _ _ _ M _ _ => (h α).symm ▸ ⟨_, _, inferInstance, inferInstance, M, rfl⟩

theorem budgetPoly_of_allEqual (h : AllEqual) : BudgetPoly := budgetSuffices_of_allEqual h _

/-- **The first LBA problem as a budget question**: `DCSL = CSL` iff exponential budgets
suffice. -/
theorem allEqual_iff_budgetExp : AllEqual ↔ BudgetSuffices fun b n => b ^ (n + 2) := by
  refine ⟨fun h => budgetSuffices_of_allEqual h _, fun h α => ?_⟩
  refine Set.Subset.antisymm (dcsl_subset_csl α) ?_
  rintro L ⟨Γ, σ, _, _, M, rfl⟩
  exact h α Γ σ M _ (Replay.budget_exp (M := M))

end Automata.LBA.Frontier
