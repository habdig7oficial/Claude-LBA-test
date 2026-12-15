/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.TwoWay.Shepherdson

/-!
# A3: the LBA problem is solved for read-only machines

An LBA that never changes its tape is a two-way finite automaton. For these machines the
deterministic and nondeterministic models have **the same power**:

  `ROCSL α = RODCSL α = regular languages` (`rocsl_eq_rodcsl`, `rocsl_eq_regular`),

and all of them are deterministic context-sensitive (`rocsl_subset_dcsl`).

* NLBA → regular: Shepherdson's theorem (`ro_regular`, in `Shepherdson.lean`).
* regular → DLBA: the read-only DLBA `dfaLBA D` sweeps once to the right, running the DFA
  `D`, and accepts at `⊣` if `D` is in an accepting state (`dfaLBA_accepts`).

The tape alphabet of `dfaLBA D` is `Option (τ → τ)`: a letter `a` is written as the map
`s ↦ D.step s a`, so the alphabet is finite even when `α` is not. Both endmarkers are
`none`.

**What this says about the LBA problem.** Nondeterminism can only help an LBA if the machine
uses its tape as memory, that is, if it writes.
-/

namespace Automata.TwoWay

open Automata.LBA

variable {α τ : Type}

theorem dfa_evalFrom_append (D : DFA α τ) (s : τ) (u v : List α) :
    D.evalFrom s (u ++ v) = D.evalFrom (D.evalFrom s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => exact ih _

theorem evalFrom_take_succ (D : DFA α τ) (s : τ) (w : List α) (k : ℕ) (h : k < w.length) :
    D.evalFrom s (w.take (k + 1)) = D.step (D.evalFrom s (w.take k)) w[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, dfa_evalFrom_append]
  rfl

open scoped Classical in
/-- **The read-only DLBA of a DFA.** States: `(none, false)` at the start, `(some s, false)`
while running `D`, and `(_, true)` after accepting. -/
noncomputable def dfaLBA (D : DFA α τ) : DLBA α (Option (τ → τ)) (Option τ × Bool) where
  embed a := some fun s => D.step s a
  lmark := none
  rmark := none
  step x g := match x, g with
    | (none, false), g => some ((some D.start, false), g, .right)
    | (some s, false), some f => some ((some (f s), false), some f, .right)
    | (some s, false), none =>
      if s ∈ D.accept then some ((some s, true), none, .stay) else none
    | (_, true), _ => none
  start := (none, false)
  accept := {x | x.2 = true}

section Lemmas

variable (D : DFA α τ)

theorem step_init (g : Option (τ → τ)) :
    (dfaLBA D).step (none, false) g = some ((some D.start, false), g, .right) := rfl

theorem step_run (s : τ) (f : τ → τ) :
    (dfaLBA D).step (some s, false) (some f) = some ((some (f s), false), some f, .right) :=
  rfl

theorem step_end_acc (s : τ) (h : s ∈ D.accept) :
    (dfaLBA D).step (some s, false) none = some ((some s, true), none, .stay) := by
  simp [dfaLBA, h]

theorem step_end_rej (s : τ) (h : s ∉ D.accept) :
    (dfaLBA D).step (some s, false) none = none := by
  simp [dfaLBA, h]

theorem step_done (o : Option τ) (g : Option (τ → τ)) :
    (dfaLBA D).step (o, true) g = none := by
  cases o <;> rfl

theorem cell_zero (w : List α) : cell (dfaLBA D).toNLBA w 0 = none := rfl

theorem cell_lt (w : List α) (k : ℕ) (h : k < w.length) :
    cell (dfaLBA D).toNLBA w (k + 1) = some fun s => D.step s w[k] := by
  simp only [cell, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
  rfl

theorem cell_end (w : List α) : cell (dfaLBA D).toNLBA w (w.length + 1) = none := by
  simp only [cell, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [List.getElem?_eq_none le_rfl]
  rfl

/-- `dfaLBA D` is read-only. -/
theorem dfaLBA_ro : ReadOnly (dfaLBA D).toNLBA := by
  rintro ⟨_ | s, _ | _⟩ g ⟨q', g', d⟩ hx <;> change (dfaLBA D).step _ g = some _ at hx
  · rw [step_init] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    exact hx.2.1.symm
  · rw [step_done] at hx
    cases hx
  · cases g with
    | none =>
      by_cases h : s ∈ D.accept
      · rw [step_end_acc D s h] at hx
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        exact hx.2.1.symm
      · rw [step_end_rej D s h] at hx
        cases hx
    | some f =>
      rw [step_run] at hx
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      exact hx.2.1.symm
  · rw [step_done] at hx
    cases hx

/-- The sweep: after `k` letters, `D`'s state on the first `k` letters, at position `k + 1`. -/
theorem run (w : List α) :
    ∀ k ≤ w.length, Relation.ReflTransGen (PStep (dfaLBA D).toNLBA w)
      ((some D.start, false), 1) ((some (D.evalFrom D.start (w.take k)), false), k + 1)
  | 0, _ => by
    rw [List.take_zero]
    exact .refl
  | k + 1, hk => by
    refine (run w k (by omega)).tail ⟨some fun s => D.step s w[k], .right, ?_, ?_⟩
    · change (dfaLBA D).step _ _ = some _
      rw [cell_lt D w k (by omega), step_run, evalFrom_take_succ D _ w k (by omega)]
    · simp only [pmv]
      omega

/-- What the position walk of `dfaLBA D` can reach. -/
def RInv (w : List α) (b : (Option τ × Bool) × ℕ) : Prop :=
  b = ((none, false), 0) ∨
    (∃ k ≤ w.length, b = ((some (D.evalFrom D.start (w.take k)), false), k + 1)) ∨
    (b = ((some (D.eval w), true), w.length + 1) ∧ D.eval w ∈ D.accept)

theorem rinv_step (w : List α) {a b : (Option τ × Bool) × ℕ} (ha : RInv D w a)
    (hP : PStep (dfaLBA D).toNLBA w a b) : RInv D w b := by
  obtain ⟨b1, b2⟩ := b
  obtain ⟨g', d, hs, hp⟩ := hP
  change (dfaLBA D).step a.1 (cell _ w a.2) = some (b1, g', d) at hs
  rcases ha with rfl | ⟨k, hk, rfl⟩ | ⟨rfl, -⟩
  · rw [cell_zero, step_init] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -, rfl⟩ := hs
    refine Or.inr (Or.inl ⟨0, by omega, ?_⟩)
    simp only [pmv] at hp
    rw [List.take_zero]
    exact Prod.ext rfl (by dsimp only at hp ⊢; omega)
  · rcases Nat.lt_or_ge k w.length with hlt | hge
    · rw [cell_lt D w k hlt, step_run] at hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, -, rfl⟩ := hs
      refine Or.inr (Or.inl ⟨k + 1, hlt, ?_⟩)
      simp only [pmv] at hp
      rw [evalFrom_take_succ D _ w k hlt]
      exact Prod.ext rfl (by dsimp only at hp ⊢; omega)
    · have hkl : k = w.length := by omega
      subst hkl
      rw [cell_end, List.take_length] at hs
      by_cases hacc : D.evalFrom D.start w ∈ D.accept
      · rw [step_end_acc D _ hacc] at hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, -, rfl⟩ := hs
        refine Or.inr (Or.inr ⟨Prod.ext rfl (by simp only [pmv] at hp; exact hp), hacc⟩)
      · rw [step_end_rej D _ hacc] at hs
        cases hs
  · rw [step_done] at hs
    cases hs

/-- **`dfaLBA D` accepts exactly `D`'s language.** -/
theorem dfaLBA_accepts : (dfaLBA D).accepts = D.accepts := by
  ext w
  change w ∈ (dfaLBA D).toNLBA.accepts ↔ _
  rw [ro_accepts _ (dfaLBA_ro D)]
  constructor
  · rintro ⟨b, hb, hacc⟩
    have key : ∀ b, Relation.ReflTransGen (PStep (dfaLBA D).toNLBA w)
        ((dfaLBA D).toNLBA.start, 0) b → RInv D w b := by
      intro b hb
      induction hb with
      | refl => exact Or.inl rfl
      | tail _ hn ih => exact rinv_step D w ih hn
    rcases key b hb with rfl | ⟨k, -, rfl⟩ | ⟨-, h⟩
    · cases hacc
    · cases hacc
    · exact h
  · intro hw
    have h0 : PStep (dfaLBA D).toNLBA w ((none, false), 0) ((some D.start, false), 1) :=
      ⟨none, .right, by
        change (dfaLBA D).step _ _ = some _
        rw [cell_zero, step_init], by simp only [pmv]; omega⟩
    have hr := run D w w.length le_rfl
    rw [List.take_length] at hr
    have h1 : PStep (dfaLBA D).toNLBA w ((some (D.eval w), false), w.length + 1)
        ((some (D.eval w), true), w.length + 1) :=
      ⟨none, .stay, by
        change (dfaLBA D).step _ _ = some _
        rw [cell_end, step_end_acc D _ hw], rfl⟩
    exact ⟨_, ((Relation.ReflTransGen.single h0).trans hr).tail h1, rfl⟩

end Lemmas

/-! ## The classes -/

/-- Languages of read-only NLBAs (two-way nondeterministic finite automata). -/
def ROCSL (α : Type) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ),
    ReadOnly M ∧ M.accepts = L}

/-- Languages of read-only DLBAs (two-way deterministic finite automata). -/
def RODCSL (α : Type) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : DLBA α Γ σ),
    ReadOnly M.toNLBA ∧ M.accepts = L}

theorem rocsl_regular {L : Set (List α)} (h : L ∈ ROCSL α) : IsDFALanguage L := by
  obtain ⟨Γ, σ, _, _, M, hM, rfl⟩ := h
  exact ro_regular hM

theorem regular_rodcsl {L : Set (List α)} (h : IsDFALanguage L) : L ∈ RODCSL α := by
  obtain ⟨τ, _, D, rfl⟩ := h
  exact ⟨_, _, Fintype.ofFinite _, Fintype.ofFinite _, dfaLBA D, dfaLBA_ro D, dfaLBA_accepts D⟩

theorem rodcsl_subset_rocsl : RODCSL α ⊆ ROCSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, hM, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M.toNLBA, hM, h⟩

/-- **The LBA problem for read-only machines: determinism = nondeterminism.** -/
theorem rocsl_eq_rodcsl : ROCSL α = RODCSL α :=
  Set.Subset.antisymm (fun _ h => regular_rodcsl (rocsl_regular h)) rodcsl_subset_rocsl

/-- **… and both are exactly the regular languages.** -/
theorem rocsl_eq_regular : ROCSL α = {L | IsDFALanguage L} :=
  Set.Subset.antisymm (fun _ h => rocsl_regular h)
    (fun _ h => rodcsl_subset_rocsl (regular_rodcsl h))

/-- Read-only nondeterministic LBAs stay inside `DCSL`. -/
theorem rocsl_subset_dcsl : ROCSL α ⊆ DCSL α := by
  intro L h
  rw [rocsl_eq_rodcsl] at h
  obtain ⟨Γ, σ, hΓ, hσ, M, -, h⟩ := h
  exact ⟨Γ, σ, hΓ, hσ, M, h⟩

end Automata.TwoWay
