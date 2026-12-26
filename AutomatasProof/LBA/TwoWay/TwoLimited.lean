/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.TwoWay.OneLimited

/-!
# B2: two-limited LBAs, the first level where nondeterminism helps

A **two-limited** LBA may rewrite a cell only during its first two visits. As for
`OneLimited`, this is stated with tape symbols (`TwoLimited M F₁ F₂`):

* `F₁`: **fresh** symbols (never rewritten yet); reading one, a move writes a non-fresh one;
* `F₂`: **once-written** symbols; reading one, a move writes a frozen one (in neither set);
* **frozen** symbols are written back unchanged;
* the left endmarker is frozen.

One-limited machines are the case `F₂ = ∅` (`oneLimited_twoLimited`).

**Known theorems (Hibbard 1967; Pighizzini–Pisoni 2014/15):**
two-limited NLBAs accept exactly the context-free languages, and two-limited DLBAs exactly the
deterministic context-free ones. Since `{aⁿbⁿ} ∪ {aⁿb²ⁿ}` is context-free but not
deterministic context-free, **nondeterminism strictly helps** here. This is in contrast with
the one-limited level, where both are the regular languages (`olcsl_eq_oldcsl`).

The separation is recorded as the target `TwoLimitedSep`, and **proven** as
`Automata.TwoWay.twoLimitedSep` (CFG/TwoLimSim.lean): a two-limited NLBA accepts the witness
language (`lw_tlcsl`, TwoLimitedWitness.lean); two-limited DLBAs accept only deterministic
context-free languages (`tldcsl_subset_dcfle`, CFG/TwoLimDPDA.lean + CFG/TwoLimSim.lean); and the
witness is not one (`lw_not_dcfl`, CFG/NotDCFL.lean).
-/

namespace Automata.TwoWay

open Automata.LBA

variable {α Γ σ : Type}

/-- **Two-limited**: a cell can be rewritten at most twice: fresh → once-written → frozen. -/
structure TwoLimited (M : NLBA α Γ σ) (F₁ F₂ : Set Γ) : Prop where
  disj : Disjoint F₁ F₂
  lmark_frozen : M.lmark ∉ F₁ ∧ M.lmark ∉ F₂
  fresh : ∀ q g x, x ∈ M.step q g → g ∈ F₁ → x.2.1 ∉ F₁
  once : ∀ q g x, x ∈ M.step q g → g ∈ F₂ → x.2.1 ∉ F₁ ∧ x.2.1 ∉ F₂
  frozen : ∀ q g x, x ∈ M.step q g → g ∉ F₁ → g ∉ F₂ → x.2.1 = g

variable {M : NLBA α Γ σ} {F₁ F₂ : Set Γ}

/-- One-limited machines are two-limited. -/
theorem oneLimited_twoLimited {F : Set Γ} (h : OneLimited M F) : TwoLimited M F ∅ where
  disj := Set.disjoint_empty F
  lmark_frozen := ⟨h.lmark_old, fun h' => h'⟩
  fresh := h.fresh
  once := fun _ _ _ _ hg => False.elim hg
  frozen := fun q g x hx hg _ => h.old q g x hx hg

/-- A two-limited machine never writes a fresh symbol. -/
theorem TwoLimited.write_not_fresh (h : TwoLimited M F₁ F₂) {q : σ} {g : Γ} {x : σ × Γ × Dir}
    (hx : x ∈ M.step q g) : x.2.1 ∉ F₁ := by
  by_cases h1 : g ∈ F₁
  · exact h.fresh q g x hx h1
  by_cases h2 : g ∈ F₂
  · exact (h.once q g x hx h2).1
  · rw [h.frozen q g x hx h1 h2]; exact h1

/-! ## The classes -/

/-- Languages of two-limited NLBAs. -/
def TLCSL (α : Type) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ) (F₁ F₂ : Set Γ),
    TwoLimited M F₁ F₂ ∧ M.accepts = L}

/-- Languages of two-limited DLBAs. -/
def TLDCSL (α : Type) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : DLBA α Γ σ) (F₁ F₂ : Set Γ),
    TwoLimited M.toNLBA F₁ F₂ ∧ M.accepts = L}

theorem tldcsl_subset_tlcsl : TLDCSL α ⊆ TLCSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, F₁, F₂, hF, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M.toNLBA, F₁, F₂, hF, h⟩

theorem olcsl_subset_tlcsl : OLCSL α ⊆ TLCSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, F, hF, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M, F, ∅, oneLimited_twoLimited hF, h⟩

theorem oldcsl_subset_tldcsl : OLDCSL α ⊆ TLDCSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, F, hF, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M, F, ∅, oneLimited_twoLimited hF, h⟩

/-- Every regular language is two-limited deterministic. -/
theorem regular_tldcsl {L : Set (List α)} (h : IsDFALanguage L) : L ∈ TLDCSL α :=
  oldcsl_subset_tldcsl (regular_oldcsl h)

theorem tlcsl_subset_csl : TLCSL α ⊆ CSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, -, -, -, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M, h⟩

theorem tldcsl_subset_dcsl : TLDCSL α ⊆ DCSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, -, -, -, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M, h⟩

/-- **Target (a known theorem, proven as `twoLimitedSep` in CFG/TwoLimSim.lean):** at the
two-limited level nondeterminism strictly helps, over the two-letter alphabet. -/
def TwoLimitedSep : Prop := TLDCSL Bool ⊂ TLCSL Bool

/-- `TwoLimitedSep` reduces to one language: a two-limited NLBA language that no two-limited
DLBA accepts. -/
theorem twoLimitedSep_iff : TwoLimitedSep ↔ ∃ L ∈ TLCSL Bool, L ∉ TLDCSL Bool := by
  constructor
  · intro h
    exact Set.exists_of_ssubset h
  · rintro ⟨L, hL, hn⟩
    exact ssubset_of_subset_not_subset tldcsl_subset_tlcsl fun hs => hn (hs hL)

end Automata.TwoWay
