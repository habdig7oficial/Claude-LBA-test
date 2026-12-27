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
import AutomatasProof.LBA.BudgetSavitch
import AutomatasProof.LBA.CatalyticLBA
import AutomatasProof.Catalytic.SavitchTree
import AutomatasProof.Catalytic.MonotoneBarrier
import AutomatasProof.LBA.TwoWay.CrossDialSpace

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
| `≤ c·n/log n` crossings per boundary, some accepting run | equal (accounting) | `cross_space` |
| *augmented:* `O(n)` workspace + `2^O(n)` borrowed bits | equal | `NLBA.accepts_iff_catalytic` |
| *trees* (Cook–Mertz), fan-in `d`, `b` bits, height `h` | `O((db + h) log db)` | `add_spec` |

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

**The budget dial, quantified** (`Replay.accepts_iff_savitch_BE`, `Replay.budget_savitch_space`):
budget `f` costs deterministic space `O(n · (log₂ (f / n) + 1))` (accounting): linear at
`f = b n`, `n log log n` at `n polylog n`, `n log n` at `n^c`, `n²` at `2^O(n)`. So `DCSL = CSL`
says exactly that the factor `log₂ (f / n)` disappears at exponential budgets. That is,
Savitch's bound for directed reachability must drop on configuration graphs; it has never been
improved on any graph class containing them.

**Relativization (literature: Hartmanis–Chang–Kadin–Mitchell).** With oracle queries bounded by
the work space (the `S(A)` model, or the `D(A)` model of Ruzzo–Simon–Tompa):
* a PSPACE-complete oracle makes `DSPACE(n)` and `NSPACE(n)` equal, unconditionally;
* `L = NL` makes them equal relative to **every** oracle (their Lemma 5);
* `L ≠ NL` gives an oracle separating them (their Lemma 6).

So the LBA problem has contradictory relativizations **iff `L ≠ NL`**. Unlike `P` vs `NP`,
there is no unconditional relativization barrier: proving one is as hard as `L ≠ NL`, the
statement `strict_log` already shows a proof of `DCSL ≠ CSL` must contain. (In the
unrestricted Ladner–Lynch model, oracles even break Savitch and Immerman–Szelepcsényi, so
that model is no evidence either way.)

**The guess budget.** Count only the *branching* steps of a run (`Replay.Budget`): steps where
the machine has more than one move. `BudgetSuffices F`: every NLBA with budget `F b n` (some
`b`) is deterministic. Linear budgets suffice (`budgetSuffices_linear`). Every NLBA has budget
`b ^ (n + 2)` (`Replay.budget_exp`), so exponential budgets suffice exactly when
`DCSL = CSL` (`allEqual_iff_budgetExp`). Polynomial budgets (`BudgetPoly`) are open, and they
are where the method stops. The replay machine stores its `b · n` choices on the tape: one
certificate symbol per cell. `n²` choices no longer fit in linear space, and enumerating them
deterministically is exactly the Savitch-type search this whole question is about. So the
first LBA problem asks: **does an LBA that needs superlinearly many real choices exist?**

**Catalytic Savitch: Savitch beaten, with borrowed memory** (`NLBA.accepts_iff_catalytic`,
`catalytic_space`; algorithm of Edenhofer 2026 and Chmel–Dudeja–Koucký–Mertz–Rajgopal). With a
borrowed tape of `2^O(n)` bits, which may hold anything and must be given back unchanged, every
CSL is decided **deterministically with `O(n)` workspace**. The midpoints of Savitch's stack become
linear-algebra garbage in the borrowed registers, and that garbage cancels between two runs
(`Catalytic.run_P`, `Catalytic.test_spec`). The test is correct for every initial tape, the
all-zero one included (`NLBA.accepts_iff_zero_catalyst`). So **a catalyst of `O(n)` bits would
prove `DCSL = CSL`.**

Why this does not prove `DCSL = CSL` (analysis, not formalized):
* *The catalyst is indexed by configurations.* Each block has one register per configuration,
  because the sum over midpoints `w` is carried out by registers indexed by `w`. The guess
  budget does not help: it lowers the depth `D` (`Replay.accepts_iff_savitch_BE`), not the
  number of vertices.
* *The known trade-off gives back Savitch.* Edenhofer's trade-off, at LBA scale `S = Θ(n)`, uses
  workspace `S·K` and a catalyst of `2^(S−K)·S²`. Setting the catalyst to zero makes the total
  `S·K + 2^(S−K)·S²`, which is smallest at `K ≈ S − O(log S)`, where it is still `Θ(S²)`.
* *Few registers give back Savitch too.* Ben-Or–Cleve evaluates the walk count with `O(1)`
  registers, but the program counter must then address a formula of depth
  `D · log₂ #configs = Θ(n²)`.
* *A small catalyst is no extra power.* A register program with `O(n)` workspace and an
  `O(n)`-bit catalyst is an ordinary `O(n)`-space machine. So "shrink the catalyst" is a
  reformulation of the problem, not leverage on it.
* *Removing the catalyst is a known open problem.* It is the linear-space analogue of
  `CL = L`. Since `NL ⊆ CL`, `CL = L` would give `L = NL`, and with it `DCSL = CSL` by
  `allEqual_of_lEqNL`.

So the only known way to beat Savitch's `n²` on general configuration graphs needs `2^O(n)`
bits of borrowed memory. The first LBA problem is exactly the question whether that memory can be
removed at linear scale.

**Cook–Mertz: the catalyst removed, for trees** (`Catalytic.CookMertz.add_spec`, `cm_space`,
`savTree_iff`, `savTree_cost`). The Cook–Mertz procedure evaluates a tree of fan-in `d`,
bit-length `b` and height `h`. It uses `d + 1` shared register blocks (global storage
`O(d·b·log(d·b))`) plus `O(h·log(d·b))` local bits. Interpolation at roots of unity makes every
call add its node's value exactly, from any register contents, so no fresh storage is needed per
level. Savitch's recursion is such a tree (`savTree_iff`), but with fan-in `2N`, where `N` is the
number of configurations. On it, Cook–Mertz needs `≥ 2N + 1` registers and `≥ D²` local bits
(`savTree_cost`): no gain on either side.

What the formalization shows (analysis):
* *A route to `DCSL = CSL` through Cook–Mertz needs a tree family for LBA acceptance with
  `d·b = O(n)` and `h·log(d·b) = O(n)`*, so height `O(n / log n)`. Counting does not rule this
  out: such trees have `d^h = 2^O(n)` leaves.
* *Uniformity is the whole content.* A single leaf holding the answer meets the parameters
  trivially. The tree must be *implicit*: its labels and node functions must be computable in
  linear space. This is what Williams' trees for deterministic time have, through locality of a
  deterministic step.
* *The midpoint barrier.* Every known tree for nondeterministic reachability splits a run at
  unknown intermediate configurations. A node then either enumerates the midpoint (fan-in `≥ N`)
  or carries a set of configurations (`b ≥ N`). So `d·b ≥ N = 2^Θ(n)`. Catalytic Savitch has the
  same register-per-midpoint cost (`catalytic_space`).
* *Determinism is what Cook–Mertz exploits.* Williams' use (`TIME[t] ⊆ SPACE[√(t log t)]`)
  compresses *deterministic* time. A deterministic linear-space machine already runs in linear
  space, so for the LBA problem the gain would have to come entirely from handling the
  nondeterministic `OR`. That is the step without a low-fan-in decomposition.

So the open step is a *midpoint-free* decomposition of nondeterministic linear-space runs into a
uniform tree with `d·b = O(n)`. No such decomposition is known, and one would be new even at
logspace scale. Short-height Tree Evaluation is in `L`, so an `NL`-hardness reduction to it would
give `L = NL`.

**The midpoint barrier is a theorem for monotone trees (literature: Karchmer–Wigderson 1988/90).**
Every monotone circuit for s–t connectivity on `N` vertices has depth `Ω(log² N)`. This holds
already for undirected graphs, hence also for directed ones. A Lean proof with explicit constants,
`(log₂ N)² ≤ 128·d + 4096`, is in the external library `cslib-frontier`
(`Cslib.Circuits.Monotone.sq_log_le_mul_eformulaDepth_stConnectivity_add`), now a dependency.
It is applied to tree programs in `Catalytic.Barrier`: `kw_tree` gives
`(log₂ N)² ≤ 128·height·δ + 4096`, and `cm_monotone_barrier` gives
`(log₂ N)² ≤ 128·cmLocal + 4096` for log-depth nodes.
* *What it covers.* Take a Boolean tree that treats the graph as a black box, with node functions
  that are monotone in the edges and have depth `δ`. Unfolding it gives a monotone formula of
  depth `h·δ` (`Barrier.exists_formula`). For Savitch's tree, `δ = ⌈log₂ d⌉ + 1`, so
  `h·log d = Ω(log² N) = Ω(n²)` at LBA scale:
  **Savitch is optimal among monotone black-box trees.**
* *What escapes it.*
  1. *Non-monotone use of edges*, as in counting with subtraction. Catalytic Savitch counts walks
     modulo `q`; Immerman–Szelepcsényi counts reachable configurations.
  2. *White-box use of the configuration graph.* An LBA's graph is not an arbitrary graph: its
     edges are local rewrites of a tape.
* The known non-monotone method that beats `n²` (catalytic Savitch) pays with `2^O(n)` borrowed
  bits. No known white-box method helps outside the restricted models in the table above.

**Using how configuration graphs are built: cut space, not time** (`TwoWay.accepts_iff_cells`,
`crossdial_iff`, `cross_space`, `pal_cross_lower`). An LBA step touches one cell, and cells interact
only across boundaries. So a run is exactly a family of crossing sequences, one per boundary,
that is locally consistent at every cell (`accepts_iff_cells`; proved in both directions, by
projection and by cut-and-paste). This is white-box structure, which the monotone barrier above
does not see.
* *Depth drops from `n` to `log n`.* Savitch cuts *time* at an unknown configuration, which takes
  `Θ(n)` levels. Cutting *space* at an unknown crossing sequence turns acceptance into reachability
  in a layered graph with `n + 2` layers (`crossdial_iff`), which takes `⌈log₂ (n+2)⌉` levels.
* *The midpoint becomes a crossing sequence.* If every boundary is crossed `≤ r` times on some
  accepting run, the space is `O(log n · (log n + r))` (`cross_space`). That is linear for
  `r = O(n / log n)`: a new equal row, extending Hennie's constant bound (`cbcsl_eq_cbdcsl`).
* *The dial stops at `r = Θ(n)`, already for deterministic languages.* For palindromes,
  cut-and-paste (`hybrid`) forces `2^m ≤ (|σ|+1)^(r(2m))` (`pal_cross_lower`), so `r = Ω(n)` for
  every NLBA. At `r = Θ(n)` the space is `Θ(n log n)`.
* *Where `DCSL = CSL` sits on this route.* If every CSL had NLBAs with `O(n)` crossings, then
  `NSPACE(n) ⊆ DSPACE(n log n)`: Savitch beaten, but still not `DCSL = CSL`. The remaining factor
  `log n` is the depth of the layered search. Removing it means deciding reachability along paths of
  length `n` in graphs of width `2^O(n)` in linear deterministic space, the linear-space form of
  short-path reachability. Long crossing sequences are the time-midpoints of Savitch again, now
  stored at a boundary. A shortest accepting run never repeats a configuration, so in general its
  crossings are bounded only by `#configs = 2^O(n)`.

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
