/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.ReachNorm
import AutomatasProof.LBA.Complete

/-!
# The first LBA problem as a reachability question

**`lbaEqual_iff_reach`**: `DCSL = CSL` (over every alphabet) **iff** for every NLBA `M`,
s–t reachability in `M`'s configuration graph (`ReachL M`, `AutomatasProof/LBA/Reach.lean`)
can be decided by a *deterministic* LBA.

So the question is exactly: can a deterministic machine decide reachability between two
configurations of size `n` of a fixed linear-space machine, within the same `n` cells? The
graph has `2^O(n)` vertices, it is given implicitly by `M`'s transition table, and nondeterminism
decides it in place by simply following a path (`reach_csl`). Savitch's algorithm uses `O(n²)`
cells; Immerman–Szelepcsényi decides **non**-reachability nondeterministically in place.

* `→`: `ReachL M` is context-sensitive (`reach_csl`), hence deterministic if `DCSL = CSL`.
* `←`: the universal language `ULang` is context-sensitive, say via `N`. On the normal form
  `norm N` (`AutomatasProof/LBA/ReachNorm.lean`), a nonempty word `x` is in `ULang` iff the
  instance `x.map (fx N)` is in `ReachL (norm N)` (`mem_reach_iff`). This is a letter-by-letter
  encoding, so DCSL is closed under its preimage (`dcsl_block`). Hence `ULang` minus the empty
  word is deterministic, and every CSL language reduces to it (`universal`; the encoding
  `enc` is never empty).
-/

namespace Automata.LBA.Reach

open Relation Norm Automata.Universal

variable {α Γ σ : Type}

/-- The instance letter for the input letter `a`: both tracks are marked everywhere (the head
of a track is its *first* marked cell), track `a` holds `a`, track `b` holds `N.lmark`. -/
def fx (N : NLBA α Γ σ) (a : α) : Ltr (Γ × Tg) (NS σ) :=
  (((N.embed a, .M), some .s0), ((N.lmark, .M), some .fin))

variable (N : NLBA α Γ σ) (x : List α)

/-- `N`'s initial tape on `x`, indexed by the cells of the instance. -/
def T0 : Fin ((x.map (fx N)).length + 2) → Γ := fun j =>
  if (j : ℕ) = 0 then N.lmark
  else if h : (j : ℕ) - 1 < x.length then N.embed (x.get ⟨(j : ℕ) - 1, h⟩) else N.rmark

theorem cellAt_map (j : Fin ((x.map (fx N)).length + 2)) :
    cellAt (x.map (fx N)) j =
      if (j : ℕ) = 0 then none else (x[(j : ℕ) - 1]?).map (fx N) := by
  simp [cellAt, List.getElem?_map]

theorem tapeOf_fst : tapeOf (norm N) Prod.fst (x.map (fx N)) = tl (T0 N x) := by
  funext j
  rcases j with ⟨j, hj⟩
  simp only [List.length_map] at hj
  have hc := cellAt_map N x ⟨j, by simpa using hj⟩
  simp only at hc
  by_cases h0 : j = 0
  · subst h0
    have hc0 : cellAt (x.map (fx N)) ⟨0, by omega⟩ = none := (cellAt_none_iff _ _).mpr (Or.inl rfl)
    simp only [tapeOf, hc0]
    simp [tl, T0, tagOf, norm]
  · by_cases h1 : j - 1 < x.length
    · have ht : tagOf (⟨j, by simpa using hj⟩ : Fin ((x.map (fx N)).length + 2)) = .M := by
        simp only [tagOf, List.length_map]
        split_ifs <;> first | rfl | omega
      simp [tapeOf, hc, h0, h1, tl, T0, ht, fx]
    · have hl : j = x.length + 1 := by omega
      subst hl
      simp [tapeOf, hc, tl, T0, tagOf, norm]

theorem tapeOf_snd :
    tapeOf (norm N) Prod.snd (x.map (fx N)) = tl (fTape N (x.map (fx N)).length) := by
  funext j
  rcases j with ⟨j, hj⟩
  simp only [List.length_map] at hj
  have hc := cellAt_map N x ⟨j, by simpa using hj⟩
  simp only at hc
  by_cases h0 : j = 0
  · subst h0
    have hc0 : cellAt (x.map (fx N)) ⟨0, by omega⟩ = none := (cellAt_none_iff _ _).mpr (Or.inl rfl)
    simp only [tapeOf, hc0]
    simp [tl, fTape, tagOf, norm]
  · by_cases h1 : j - 1 < x.length
    · have ht : tagOf (⟨j, by simpa using hj⟩ : Fin ((x.map (fx N)).length + 2)) = .M := by
        simp only [tagOf, List.length_map]
        split_ifs <;> first | rfl | omega
      have hf : j ≠ x.length + 1 := by omega
      simp [tapeOf, hc, h0, tl, fTape, ht, fx, List.getElem?_eq_getElem h1, hf]
    · have hl : j = x.length + 1 := by omega
      subst hl
      simp [tapeOf, hc, tl, fTape, tagOf, norm]

/-- Every inside cell carries both marks. -/
theorem mk_map (p : Ltr (Γ × Tg) (NS σ) → Cell (Γ × Tg) (NS σ))
    (j : Fin ((x.map (fx N)).length + 2))
    (hj1 : 1 ≤ (j : ℕ)) (hj2 : (j : ℕ) ≤ x.length) :
    mk p (x.map (fx N)) j = (p (fx N (x[(j : ℕ) - 1]'(by omega)))).2 := by
  rw [mk, cellAt_map, ite_eq_right (by omega), List.getElem?_eq_getElem (by omega)]
  rfl

/-- Moving `N`'s acceptance to the instance's cells. -/
theorem acc_transport {n : ℕ} (hn : x.length = n) (T : Fin (n + 2) → Γ)
    (hT : ∀ j : Fin (n + 2), T j = N.initTape x ⟨j, by omega⟩) : Acc N T ↔ x ∈ N.accepts := by
  subst hn
  have : T = N.initTape x := funext fun j => hT j
  subst this
  exact Iff.rfl

theorem acc_T0 : Acc N (T0 N x) ↔ x ∈ N.accepts :=
  acc_transport N x (List.length_map _).symm _ fun _ => rfl

/-- The head of a track of `x.map (fx N)` is on cell `1`. -/
theorem head_one {p : Ltr (Γ × Tg) (NS σ) → Cell (Γ × Tg) (NS σ)}
    {c : Config (Γ × Tg) (NS σ) (x.map (fx N)).length}
    (hm : mk p (x.map (fx N)) c.2.1 = some c.1) (hb : ∀ j, j < c.2.1 → mk p (x.map (fx N)) j = none)
    (hp : ∀ a, (p (fx N a)).2.isSome) : (c.2.1 : ℕ) = 1 := by
  have hl := mk_lt hm
  simp only [List.length_map] at hl
  by_contra hne
  have h1 := hb ⟨1, by omega⟩ (Fin.lt_def.mpr (by change 1 < (c.2.1 : ℕ); omega))
  rw [mk_map N x _ _ le_rfl (by change 1 ≤ x.length; omega)] at h1
  have := hp (x[0]'(by omega))
  simp_all

/-- **The reduction.** A word is accepted by `N` iff it is nonempty and its instance is in
`ReachL (norm N)`. -/
theorem mem_reach_iff : x.map (fx N) ∈ ReachL (norm N) ↔ x ≠ [] ∧ x ∈ N.accepts := by
  constructor
  · rintro ⟨⟨q₁, h₁, t₁⟩, ⟨q₂, h₂, t₂⟩, ⟨ht₁, hm₁, hb₁⟩, ⟨ht₂, hm₂, hb₂⟩, hr⟩
    dsimp only at ht₁ hm₁ hb₁ ht₂ hm₂ hb₂
    subst ht₁ ht₂
    have l₁ := mk_lt hm₁
    simp only [List.length_map] at l₁
    have e₁ := head_one N x (c := (q₁, h₁, tapeOf (norm N) Prod.fst (x.map (fx N)))) hm₁ hb₁
      fun _ => rfl
    have e₂ := head_one N x (c := (q₂, h₂, tapeOf (norm N) Prod.snd (x.map (fx N)))) hm₂ hb₂
      fun _ => rfl
    simp only at e₁ e₂
    rw [mk_map N x _ _ (by omega) (by omega)] at hm₁ hm₂
    simp only [fx, Option.some.injEq] at hm₁ hm₂
    subst hm₁ hm₂
    refine ⟨fun h => by subst h; simp only [List.length_nil] at l₁; omega, (acc_T0 N x).mp ?_⟩
    rw [tapeOf_fst] at hr
    exact Norm.sound N e₁ hr rfl
  · rintro ⟨hx, ha⟩
    have hn : 1 ≤ (x.map (fx N)).length := by
      simp only [List.length_map]
      exact List.length_pos_iff.mpr hx
    have hp := Norm.complete hn ((acc_T0 N x).mpr ha)
    rw [← tapeOf_fst, ← tapeOf_snd] at hp
    have m1 : ∀ p : Ltr (Γ × Tg) (NS σ) → Cell (Γ × Tg) (NS σ),
        mk p (x.map (fx N)) ⟨1, by omega⟩ =
          (p (fx N (x[0]'(by simp only [List.length_map] at hn; omega)))).2 :=
      fun p => mk_map N x p _ le_rfl (by simp only [List.length_map] at hn; exact hn)
    have m0 : ∀ p : Ltr (Γ × Tg) (NS σ) → Cell (Γ × Tg) (NS σ),
        ∀ j : Fin ((x.map (fx N)).length + 2), j < ⟨1, by omega⟩ →
          mk p (x.map (fx N)) j = none := by
      intro p j hj
      have : (j : ℕ) = 0 := by have := Fin.lt_def.mp hj; simp only at this; omega
      rw [mk, (cellAt_none_iff _ j).mpr (Or.inl this)]
      rfl
    exact ⟨_, _, ⟨rfl, m1 _, m0 _⟩, ⟨rfl, m1 _, m0 _⟩, hp⟩

theorem flatten_single {β γ : Type} (f : β → γ) (w : List β) :
    (w.map fun a => [f a]).flatten = w.map f := by
  induction w <;> simp_all

/-- `enc` never produces the empty word. -/
theorem enc_ne_nil [Fintype Γ] [Fintype σ] (M : NLBA α Γ σ) (w : List α) : enc M w ≠ [] := by
  intro h
  have h1 := enc_len M w
  have h2 := four_le_BB M
  rw [h] at h1
  simp only [List.length_nil, zero_add] at h1
  nlinarith

/-- If reachability is deterministic for every LBA, then `DCSL = CSL` over every alphabet. -/
theorem equal_of_reach
    (H : ∀ (α Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ),
      ReachL M ∈ DCSL (Ltr Γ σ)) (β : Type) : LBAEqual β := by
  obtain ⟨Γ, σ, hΓ, hσ, N, hN⟩ := ulang_csl
  have h1 := dcsl_block (H _ _ _ inferInstance inferInstance (norm N)) 0 [] []
    (fun a => [fx N a]) rfl rfl fun _ => rfl
  have e : {w : List In | [] ++ (w.map fun a => [fx N a]).flatten ++ [] ∈ ReachL (norm N)} =
      {w | w ≠ [] ∧ w ∈ ULang} := by
    ext w
    simp only [Set.mem_ofPred_eq, List.nil_append, List.append_nil, flatten_single,
      mem_reach_iff, hN]
  rw [e] at h1
  refine (dcsl_subset_csl β).antisymm ?_
  rintro L ⟨Γ', σ', _, _, M, rfl⟩
  have e2 : M.accepts =
      {w | pre M ++ (w.map (hblk M)).flatten ++ suf M ∈ {w | w ≠ [] ∧ w ∈ ULang}} := by
    ext w
    exact (universal M w).trans ⟨fun h => ⟨enc_ne_nil M w, h⟩, fun h => h.2⟩
  rw [e2]
  exact dcsl_block h1 (BB M - 1) (pre M) (suf M) (hblk M) (pre_len M) (suf_len M) (hblk_len M)

/-- **The first LBA problem is a reachability question.** `DCSL = CSL` over every alphabet
iff s–t reachability in the configuration graph of every LBA is decidable by a deterministic
LBA. -/
theorem lbaEqual_iff_reach : (∀ β : Type, LBAEqual β) ↔
    ∀ (α Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ),
      ReachL M ∈ DCSL (Ltr Γ σ) := by
  constructor
  · intro h α Γ σ _ _ M
    have : DCSL (Ltr Γ σ) = CSL (Ltr Γ σ) := h _
    rw [this]
    exact reach_csl M
  · exact equal_of_reach

/-- The same over the alphabet `In` alone. -/
theorem lbaEqual_In_iff_reach : LBAEqual In ↔
    ∀ (α Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ),
      ReachL M ∈ DCSL (Ltr Γ σ) :=
  lbaEqual_In_iff.trans lbaEqual_iff_reach

end Automata.LBA.Reach
