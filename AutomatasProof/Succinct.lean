/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.DFAEquivNFA
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

/-!
# Nondeterminism is exponentially more succinct

`AutomatasProof/DFAEquivNFA.lean` proved that NFAs and DFAs accept the same languages. The
subset construction behind that proof turns an NFA with `m` states into a DFA with `2^m`
states. This file proves that **the blow-up cannot be avoided**: it is a genuine,
provable separation between determinism and nondeterminism, with *number of states* as the
resource.

The witness is the language

  `L k = {w ∈ {0,1}* | the (k+1)-th letter from the end is 1}`.

* **Nondeterministic: `k + 2` states** (`nL_accepts`). Guess where the `1` is, then count
  `k` more letters.
* **Deterministic: at least `2^(k+1)` states** (`dfa_lower`). After reading any word of length
  `k + 1`, a DFA must remember all of its letters: two different words `x ≠ y` differ at
  some position `i`, and appending `i` letters moves that position exactly to place
  `k + 1` from the end. This is a *fooling set* argument.
* **Deterministic: `2^(k+1)` states suffice** (`dL_accepts`): remember the last `k + 1`
  letters in a shift register. So the bound is exact.

## Why this matters for the LBA problem

For finite automata the cost of determinism is *provably* exponential, because a finite
automaton cannot revisit its input. The proof counts states, and it works exactly because
the machine forgets everything except its state. An LBA can re-read and rewrite its tape,
so no such counting argument applies. That gap is why `DCSL = CSL?` is still open.
-/

namespace Automata

/-! ## The language -/

/-- **`L k`**: the `(k+1)`-th letter from the end is `true`. -/
def L (k : ℕ) : Set (List Bool) := {w | ∃ u v, w = u ++ true :: v ∧ v.length = k}

/-- Membership in `L k`, by position. -/
theorem mem_L {k : ℕ} {w : List Bool} :
    w ∈ L k ↔ k < w.length ∧ w[w.length - 1 - k]? = some true := by
  constructor
  · rintro ⟨u, v, rfl, hv⟩
    simp only [List.length_append, List.length_cons, hv]
    refine ⟨by omega, ?_⟩
    rw [show u.length + (k + 1) - 1 - k = u.length by omega]
    simp
  · rintro ⟨hk, hw⟩
    set i := w.length - 1 - k with hi
    have hlt : i < w.length := by omega
    have hwi : w[i] = true := by
      rw [List.getElem?_eq_getElem hlt] at hw
      exact Option.some.inj hw
    refine ⟨w.take i, w.drop (i + 1), ?_, by simp; omega⟩
    conv_lhs => rw [← List.take_append_drop i w]
    rw [List.drop_eq_getElem_cons hlt, hwi]

/-! ## Running automata on `w ++ v` -/

theorem DFA.evalFrom_append {α σ : Type} (M : DFA α σ) (s : σ) (u v : List α) :
    M.evalFrom s (u ++ v) = M.evalFrom (M.evalFrom s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => exact ih (M.step s a)

theorem NFA.evalFrom_append {α σ : Type} (N : NFA α σ) (S : Set σ) (u v : List α) :
    N.evalFrom S (u ++ v) = N.evalFrom (N.evalFrom S u) v := by
  induction u generalizing S with
  | nil => rfl
  | cons a u ih => exact ih (N.stepSet S a)

/-! ## The NFA with `k + 2` states -/

/-- **The NFA for `L k`.** State `0` waits (looping on every letter) and may guess that the
current `true` is the one; states `1, …, k + 1` count the letters after it. -/
def nL (k : ℕ) : NFA Bool (Fin (k + 2)) where
  step s a := {t | ((s : ℕ) = 0 ∧ (t : ℕ) = 0) ∨ ((s : ℕ) = 0 ∧ a = true ∧ (t : ℕ) = 1) ∨
    (1 ≤ (s : ℕ) ∧ (t : ℕ) = s + 1)}
  start := {s | (s : ℕ) = 0}
  accept := {s | (s : ℕ) = k + 1}

/-- What the NFA knows after reading `w`: state `s ≥ 1` is possible exactly when the
`s`-th letter from the end is `true`. -/
theorem nL_eval (k : ℕ) (w : List Bool) (s : Fin (k + 2)) :
    s ∈ (nL k).eval w ↔
      (s : ℕ) = 0 ∨ (1 ≤ (s : ℕ) ∧ (s : ℕ) ≤ w.length ∧ w[w.length - s]? = some true) := by
  induction w using List.reverseRecOn generalizing s with
  | nil =>
    change (s : ℕ) = 0 ↔ _
    simp only [List.length_nil]
    omega
  | append_singleton w a ih =>
    have he : (nL k).eval (w ++ [a]) = (nL k).stepSet ((nL k).eval w) a := by
      unfold NFA.eval; rw [NFA.evalFrom_append]; rfl
    rw [he, NFA.mem_stepSet]
    simp only [List.length_append, List.length_cons, List.length_nil]
    constructor
    · rintro ⟨t, ht, hst⟩
      rw [ih] at ht
      simp only [nL, Set.mem_ofPred_eq] at hst
      rcases hst with ⟨-, h0⟩ | ⟨-, rfl, h1⟩ | ⟨h1, h2⟩
      · exact Or.inl h0
      · right
        refine ⟨by omega, by omega, ?_⟩
        rw [h1, show w.length + (0 + 1) - 1 = w.length by omega]
        simp
      · right
        rcases ht with ht | ⟨-, ht2, ht3⟩
        · omega
        · refine ⟨by omega, by omega, ?_⟩
          rw [h2, show w.length + (0 + 1) - (t + 1) = w.length - t by omega,
            List.getElem?_append_left (by omega)]
          exact ht3
    · rintro (h0 | ⟨h1, h2, h3⟩)
      · refine ⟨⟨0, by omega⟩, (ih _).mpr (Or.inl rfl), ?_⟩
        change _ ∨ _ ∨ _
        exact Or.inl ⟨rfl, h0⟩
      · by_cases hs : (s : ℕ) = 1
        · refine ⟨⟨0, by omega⟩, (ih _).mpr (Or.inl rfl), ?_⟩
          rw [hs, show w.length + (0 + 1) - 1 = w.length by omega] at h3
          simp only [List.getElem?_concat_length, Option.some.injEq] at h3
          change _ ∨ _ ∨ _
          exact Or.inr (Or.inl ⟨rfl, h3, hs⟩)
        · refine ⟨⟨(s : ℕ) - 1, by omega⟩, (ih _).mpr (Or.inr ⟨by simp only; omega,
            by simp only; omega, ?_⟩), ?_⟩
          · rw [show w.length + (0 + 1) - s = w.length - ((s : ℕ) - 1) by omega,
              List.getElem?_append_left (by omega)] at h3
            exact h3
          · simp only [nL, Set.mem_ofPred_eq]
            omega

/-- **The `k + 2`-state NFA accepts exactly `L k`.** -/
theorem nL_accepts (k : ℕ) : (nL k).accepts = L k := by
  ext w
  rw [mem_L]
  constructor
  · rintro ⟨s, hs, hacc⟩
    have hacc' : (s : ℕ) = k + 1 := hacc
    rcases (nL_eval k w s).mp hs with h | ⟨-, h2, h3⟩
    · omega
    · rw [hacc', show w.length - (k + 1) = w.length - 1 - k by omega] at h3
      exact ⟨by omega, h3⟩
  · rintro ⟨hk, hw⟩
    refine ⟨⟨k + 1, by omega⟩, (nL_eval k w _).mpr (Or.inr ⟨by simp, by simp; omega, ?_⟩), rfl⟩
    rw [show w.length - (k + 1) = w.length - 1 - k by omega]
    exact hw

/-! ## Every DFA needs `2^(k+1)` states -/

/-- **The lower bound.** Any DFA for `L k` has at least `2^(k+1)` states. -/
theorem dfa_lower {σ : Type} [Fintype σ] (k : ℕ) (M : DFA Bool σ) (hM : M.accepts = L k) :
    2 ^ (k + 1) ≤ Fintype.card σ := by
  -- reading a word of length `k + 1` must leave all of its letters in the state
  have hinj : Function.Injective fun x : Fin (k + 1) → Bool => M.eval (List.ofFn x) := by
    intro x y hxy
    funext i
    -- append `i` letters: position `i` becomes the `(k+1)`-th letter from the end
    have key : ∀ z : Fin (k + 1) → Bool,
        List.ofFn z ++ List.replicate i false ∈ L k ↔ z i = true := by
      intro z
      rw [mem_L]
      simp only [List.length_append, List.length_ofFn, List.length_replicate]
      rw [show k + 1 + (i : ℕ) - 1 - k = i by omega,
        List.getElem?_append_left (by simp), List.getElem?_ofFn]
      simp only [i.isLt, ↓reduceDIte, Option.some.injEq]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have e : M.eval (List.ofFn x ++ List.replicate i false) =
        M.eval (List.ofFn y ++ List.replicate i false) := by
      unfold DFA.eval
      rw [DFA.evalFrom_append, DFA.evalFrom_append]
      exact congrArg (fun s => M.evalFrom s _) hxy
    have hx := key x
    have hy := key y
    rw [← hM] at hx hy
    have hxy' : x i = true ↔ y i = true := by
      rw [← hx, ← hy]
      change M.eval _ ∈ M.accept ↔ M.eval _ ∈ M.accept
      rw [e]
    cases hxi : x i <;> cases hyi : y i <;> simp_all
  have := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this

/-! ## `2^(k+1)` states suffice -/

/-- **The DFA for `L k`**: a shift register holding the last `k + 1` letters; position `k`
is the newest letter, position `0` the `(k+1)`-th from the end. -/
def dL (k : ℕ) : DFA Bool (Fin (k + 1) → Bool) where
  step s a := fun j => if h : (j : ℕ) = k then a else s ⟨j + 1, by omega⟩
  start := fun _ => false
  accept := {s | s 0 = true}

theorem dL_eval (k : ℕ) (w : List Bool) (j : Fin (k + 1)) :
    (dL k).eval w j = true ↔
      k + 1 ≤ w.length + j ∧ w[w.length + j - (k + 1)]? = some true := by
  induction w using List.reverseRecOn generalizing j with
  | nil =>
    change false = true ↔ _
    simp only [Bool.false_eq_true, List.length_nil, false_iff, not_and]
    intro h
    simp only [List.getElem?_nil, reduceCtorEq, not_false_eq_true]
  | append_singleton w a ih =>
    have he : (dL k).eval (w ++ [a]) = (dL k).step ((dL k).eval w) a := by
      unfold DFA.eval; rw [DFA.evalFrom_append]; rfl
    rw [he]
    change (if h : (j : ℕ) = k then a else (dL k).eval w ⟨j + 1, by omega⟩) = true ↔ _
    simp only [List.length_append, List.length_cons, List.length_nil]
    by_cases hj : (j : ℕ) = k
    · simp only [hj, ↓reduceDIte]
      rw [show w.length + (0 + 1) + k - (k + 1) = w.length by omega]
      simp only [List.getElem?_concat_length, Option.some.injEq]
      exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
    · simp only [hj, ↓reduceDIte]
      rw [ih]
      simp only
      rw [show w.length + (0 + 1) + (j : ℕ) - (k + 1) = w.length + (j + 1) - (k + 1) by omega]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, ?_⟩
        rw [List.getElem?_append_left (by omega)]
        exact h2
      · rintro ⟨h1, h2⟩
        have h1' : k + 1 ≤ w.length + (j + 1) := by omega
        by_cases hlt : w.length + (j + 1) - (k + 1) < w.length
        · rw [List.getElem?_append_left hlt] at h2
          exact ⟨h1', h2⟩
        · omega

/-- **The `2^(k+1)`-state DFA accepts exactly `L k`.** -/
theorem dL_accepts (k : ℕ) : (dL k).accepts = L k := by
  ext w
  rw [mem_L]
  change (dL k).eval w 0 = true ↔ _
  rw [dL_eval, show ((0 : Fin (k + 1)) : ℕ) = 0 from rfl]
  simp only [Nat.add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    rw [show w.length - (k + 1) = w.length - 1 - k by omega] at h2
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    rw [show w.length - 1 - k = w.length - (k + 1) by omega] at h2
    exact ⟨by omega, h2⟩

theorem card_dL (k : ℕ) : Fintype.card (Fin (k + 1) → Bool) = 2 ^ (k + 1) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ## The separation -/

/-- **Nondeterminism is exponentially more succinct.** `L k` has an NFA with `k + 2` states;
the smallest DFA for it has exactly `2^(k+1)` states. -/
theorem succinct (k : ℕ) :
    (∃ N : NFA Bool (Fin (k + 2)), N.accepts = L k) ∧
      (∃ M : DFA Bool (Fin (k + 1) → Bool), M.accepts = L k) ∧
      Fintype.card (Fin (k + 1) → Bool) = 2 ^ (k + 1) ∧
      ∀ (σ : Type) [Fintype σ] (M : DFA Bool σ), M.accepts = L k →
        2 ^ (k + 1) ≤ Fintype.card σ :=
  ⟨⟨nL k, nL_accepts k⟩, ⟨dL k, dL_accepts k⟩, card_dL k,
    fun _ _ M hM => dfa_lower k M hM⟩

end Automata
