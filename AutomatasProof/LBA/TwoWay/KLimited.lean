/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.CFG.TwoLimSim

/-!
# B3: `k`-limited LBAs

A **`k`-limited** LBA may rewrite a cell only during its first `k` visits. Stated with tape
symbols (`KLimited M k r`): a **rank** `r g ≤ k` says how many more rewrites a cell holding
`g` allows. Reading a symbol of rank `0`, a move writes it back unchanged; reading a symbol of
positive rank, a move writes one of smaller rank. The left endmarker has rank `0`.

The one- and two-limited machines are the cases `k = 1, 2` (`kLimited_one_iff`,
`kLimited_two_iff`), so the classes agree (`klcsl_one`, `klcsl_two`, …). The known answers
carry over:

| `k` | answer | theorem |
|---|---|---|
| `1` | equal (regular languages) | `klcsl_one_eq` |
| `2` | **strict** | `klSep_two` |
| `≥ 3` | strict (literature) | not formalized |

**Known theorems, not formalized here (Hibbard 1967; Pighizzini–Pisoni 2014/15).** For every
`k ≥ 2`, `k`-limited NLBAs accept exactly the context-free languages (`HibbardCFL`, recorded as
a target). The deterministic ones form a strict hierarchy, all inside the context-free
languages, so nondeterminism strictly helps at every level `k ≥ 2`.

**Why the formalization stops here (budget exhausted).** The plan expected the frozen-block
summaries of the two-limited proof (`CFG/Block.lean`) to extend to every `k`. They do not:
* `Block.lean` summarizes *deterministic* walks, and the simulation in `CFG/TwoLimSim.lean`
  proves completeness through determinism (`AccIn`). Even `k = 2` with nondeterminism needs
  set-valued summaries and a new run-by-run simulation.
* For `k ≥ 3` the once-written cells no longer form a stack: a cell of rank `1` may lie
  between cells still to be rewritten twice. Hibbard's proof instead reduces `k`-limited
  automata to `(k-1)`-limited ones, a much longer construction.

None of this bears on the general question: each level is a restricted model with a known
answer. That answer is equal at `k = 1` and strict at every `k ≥ 2`.
-/

namespace Automata.TwoWay

open Automata.LBA

variable {α Γ σ : Type}

/-- **`k`-limited**: a cell holding `g` can still be rewritten `r g ≤ k` times. -/
structure KLimited (M : NLBA α Γ σ) (k : ℕ) (r : Γ → ℕ) : Prop where
  bound : ∀ g, r g ≤ k
  lmark : r M.lmark = 0
  frozen : ∀ q g x, x ∈ M.step q g → r g = 0 → x.2.1 = g
  down : ∀ q g x, x ∈ M.step q g → 0 < r g → r x.2.1 < r g

variable {M : NLBA α Γ σ}

/-- Allowing more rewrites keeps a machine limited. -/
theorem KLimited.mono {k k' : ℕ} {r : Γ → ℕ} (h : KLimited M k r) (hk : k ≤ k') :
    KLimited M k' r :=
  ⟨fun g => (h.bound g).trans hk, h.lmark, h.frozen, h.down⟩

/-! ## One and two rewrites -/

open Classical in
/-- The rank of a one-limited machine. -/
noncomputable def rank1 (F : Set Γ) (g : Γ) : ℕ := if g ∈ F then 1 else 0

open Classical in
/-- The rank of a two-limited machine. -/
noncomputable def rank2 (F₁ F₂ : Set Γ) (g : Γ) : ℕ :=
  if g ∈ F₁ then 2 else if g ∈ F₂ then 1 else 0

theorem kLimited_one_iff : (∃ F, OneLimited M F) ↔ ∃ r, KLimited M 1 r := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨rank1 F, fun g => ?_, ?_, fun q g x hx hg => ?_, fun q g x hx hg => ?_⟩
    · unfold rank1; split_ifs <;> omega
    · simp [rank1, hF.lmark_old]
    · exact hF.old q g x hx (by unfold rank1 at hg; split_ifs at hg with h; exact h)
    · have hgF : g ∈ F := by
        unfold rank1 at hg
        split_ifs at hg with h
        exacts [h, absurd hg (by omega)]
      simp [rank1, hgF, hF.fresh q g x hx hgF]
  · rintro ⟨r, hr⟩
    refine ⟨{g | r g = 1}, ⟨?_, fun q g x hx hg => ?_, fun q g x hx hg => ?_⟩⟩
    · simp [hr.lmark]
    · have := hr.down q g x hx (by simp only [Set.mem_ofPred_eq] at hg; omega)
      simp only [Set.mem_ofPred_eq] at hg ⊢
      omega
    · have := hr.bound g
      exact hr.frozen q g x hx (by simp only [Set.mem_ofPred_eq] at hg; omega)

theorem kLimited_two_iff : (∃ F₁ F₂, TwoLimited M F₁ F₂) ↔ ∃ r, KLimited M 2 r := by
  constructor
  · rintro ⟨F₁, F₂, hF⟩
    refine ⟨rank2 F₁ F₂, fun g => ?_, ?_, fun q g x hx hg => ?_, fun q g x hx hg => ?_⟩
    · unfold rank2; split_ifs <;> omega
    · simp [rank2, hF.lmark_frozen.1, hF.lmark_frozen.2]
    · unfold rank2 at hg
      split_ifs at hg with h1 h2
      exact hF.frozen q g x hx h1 h2
    · by_cases h1 : g ∈ F₁
      · have hx1 := hF.fresh q g x hx h1
        unfold rank2
        simp only [h1, hx1, ↓reduceIte]
        split_ifs <;> omega
      · have h2 : g ∈ F₂ := by
          unfold rank2 at hg
          simp only [h1, ↓reduceIte] at hg
          split_ifs at hg with h2
          exacts [h2, absurd hg (by omega)]
        obtain ⟨hx1, hx2⟩ := hF.once q g x hx h2
        simp [rank2, h1, h2, hx1, hx2]
  · rintro ⟨r, hr⟩
    refine ⟨{g | r g = 2}, {g | r g = 1}, ⟨?_, ?_, fun q g x hx hg => ?_,
      fun q g x hx hg => ?_, fun q g x hx h1 h2 => ?_⟩⟩
    · rw [Set.disjoint_left]
      intro g h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      omega
    · simp [hr.lmark]
    · have := hr.down q g x hx (by simp only [Set.mem_ofPred_eq] at hg; omega)
      simp only [Set.mem_ofPred_eq] at hg ⊢
      omega
    · have := hr.down q g x hx (by simp only [Set.mem_ofPred_eq] at hg; omega)
      simp only [Set.mem_ofPred_eq] at hg ⊢
      omega
    · have := hr.bound g
      simp only [Set.mem_ofPred_eq] at h1 h2
      exact hr.frozen q g x hx (by omega)

/-! ## The classes -/

/-- Languages of `k`-limited NLBAs. -/
def KLCSL (α : Type) (k : ℕ) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ) (r : Γ → ℕ),
    KLimited M k r ∧ M.accepts = L}

/-- Languages of `k`-limited DLBAs. -/
def KLDCSL (α : Type) (k : ℕ) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : DLBA α Γ σ) (r : Γ → ℕ),
    KLimited M.toNLBA k r ∧ M.accepts = L}

theorem kldcsl_subset_klcsl (k : ℕ) : KLDCSL α k ⊆ KLCSL α k := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, r, hr, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M.toNLBA, r, hr, h⟩

theorem klcsl_mono {k k' : ℕ} (hk : k ≤ k') : KLCSL α k ⊆ KLCSL α k' := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, r, hr, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M, r, hr.mono hk, h⟩

theorem kldcsl_mono {k k' : ℕ} (hk : k ≤ k') : KLDCSL α k ⊆ KLDCSL α k' := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, r, hr, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M, r, hr.mono hk, h⟩

theorem klcsl_subset_csl (k : ℕ) : KLCSL α k ⊆ CSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, -, -, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M, h⟩

theorem kldcsl_subset_dcsl (k : ℕ) : KLDCSL α k ⊆ DCSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, -, -, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M, h⟩

theorem klcsl_one : KLCSL α 1 = OLCSL α := by
  ext L
  constructor
  · rintro ⟨Γ, σ, hΓ, hσ, M, r, hr, h⟩
    obtain ⟨F, hF⟩ := kLimited_one_iff.2 ⟨r, hr⟩
    exact ⟨Γ, σ, hΓ, hσ, M, F, hF, h⟩
  · rintro ⟨Γ, σ, hΓ, hσ, M, F, hF, h⟩
    obtain ⟨r, hr⟩ := kLimited_one_iff.1 ⟨F, hF⟩
    exact ⟨Γ, σ, hΓ, hσ, M, r, hr, h⟩

theorem kldcsl_one : KLDCSL α 1 = OLDCSL α := by
  ext L
  constructor
  · rintro ⟨Γ, σ, hΓ, hσ, M, r, hr, h⟩
    obtain ⟨F, hF⟩ := kLimited_one_iff.2 ⟨r, hr⟩
    exact ⟨Γ, σ, hΓ, hσ, M, F, hF, h⟩
  · rintro ⟨Γ, σ, hΓ, hσ, M, F, hF, h⟩
    obtain ⟨r, hr⟩ := kLimited_one_iff.1 ⟨F, hF⟩
    exact ⟨Γ, σ, hΓ, hσ, M, r, hr, h⟩

theorem klcsl_two : KLCSL α 2 = TLCSL α := by
  ext L
  constructor
  · rintro ⟨Γ, σ, hΓ, hσ, M, r, hr, h⟩
    obtain ⟨F₁, F₂, hF⟩ := kLimited_two_iff.2 ⟨r, hr⟩
    exact ⟨Γ, σ, hΓ, hσ, M, F₁, F₂, hF, h⟩
  · rintro ⟨Γ, σ, hΓ, hσ, M, F₁, F₂, hF, h⟩
    obtain ⟨r, hr⟩ := kLimited_two_iff.1 ⟨F₁, F₂, hF⟩
    exact ⟨Γ, σ, hΓ, hσ, M, r, hr, h⟩

theorem kldcsl_two : KLDCSL α 2 = TLDCSL α := by
  ext L
  constructor
  · rintro ⟨Γ, σ, hΓ, hσ, M, r, hr, h⟩
    obtain ⟨F₁, F₂, hF⟩ := kLimited_two_iff.2 ⟨r, hr⟩
    exact ⟨Γ, σ, hΓ, hσ, M, F₁, F₂, hF, h⟩
  · rintro ⟨Γ, σ, hΓ, hσ, M, F₁, F₂, hF, h⟩
    obtain ⟨r, hr⟩ := kLimited_two_iff.1 ⟨F₁, F₂, hF⟩
    exact ⟨Γ, σ, hΓ, hσ, M, r, hr, h⟩

/-- **One rewrite: determinism = nondeterminism** (both are the regular languages). -/
theorem klcsl_one_eq : KLCSL α 1 = KLDCSL α 1 := by
  rw [klcsl_one, kldcsl_one, olcsl_eq_oldcsl]

/-- **Two rewrites: nondeterminism strictly helps.** -/
theorem klSep_two : KLDCSL Bool 2 ⊂ KLCSL Bool 2 := by
  rw [klcsl_two, kldcsl_two]
  exact twoLimitedSep

/-- **Target:** at level `k`, nondeterminism strictly helps over the two-letter alphabet.
Known for every `k ≥ 2` (Hibbard 1967); proven here for `k = 2` (`kLimitedSep_two`). -/
def KLimitedSep (k : ℕ) : Prop := KLDCSL Bool k ⊂ KLCSL Bool k

theorem kLimitedSep_two : KLimitedSep 2 := klSep_two

/-- **Target (Hibbard 1967, not formalized):** for every `k ≥ 2`, the `k`-limited NLBAs
accept exactly the context-free languages. -/
def HibbardCFL : Prop :=
  ∀ (α : Type) [Finite α] (k : ℕ), 2 ≤ k →
    KLCSL α k = {L | (L : Language α).IsContextFree}

/-- Hibbard's theorem makes the limited hierarchy collapse: all levels `k ≥ 2` agree. -/
theorem klcsl_eq_of_hibbard (h : HibbardCFL) (α : Type) [Finite α] {k k' : ℕ}
    (hk : 2 ≤ k) (hk' : 2 ≤ k') : KLCSL α k = KLCSL α k' := by
  rw [h α k hk, h α k' hk']

end Automata.TwoWay
