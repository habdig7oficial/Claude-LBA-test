/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numbers written on a tape track

A pass machine stores a counter as a **track**: one base-`B` digit per cell, least
significant digit in cell `0`. Mathlib's `finFunctionFinEquiv` reads such a track
`t : Fin m → Fin B` as the number `∑ i, t i * B ^ i`, and it is a bijection onto `Fin (B ^ m)`.

The one arithmetic operation a left-to-right pass can do is **increment with carry**.
A carry enters at cell `0`. A digit that receives a carry becomes `0` and passes the carry
on if it was the largest digit `B - 1`; otherwise it goes up by one and the carry stops.
This file proves:

* `val_incT`: incrementing adds one, modulo `B ^ m`;
* `allMax_iff`: a carry leaves the last cell iff every digit is `B - 1`, i.e. iff the
  number is the largest one, `B ^ m - 1`.
-/

namespace Automata.Space.Digits

open Finset

variable {B m : ℕ}

/-- The number written on a track. -/
abbrev val (t : Fin m → Fin B) : ℕ := (finFunctionFinEquiv t : ℕ)

/-- Is this the largest digit? -/
def IsMax (d : Fin B) : Prop := d.val + 1 = B

/-- Every digit in cells `< k` is the largest digit: a carry reaches cell `k`. -/
def CarryTo (t : Fin m → Fin B) (k : ℕ) : Prop := ∀ j (h : j < m), j < k → IsMax (t ⟨j, h⟩)

/-- Every digit is the largest one. -/
def AllMax (t : Fin m → Fin B) : Prop := ∀ j, IsMax (t j)

/-- Add one to a digit (wrapping the largest digit to `0`). -/
def bump (d : Fin B) : Fin B :=
  if h : d.val + 1 < B then ⟨d.val + 1, h⟩ else ⟨0, by omega⟩

open Classical in
/-- **Increment with carry**, cell by cell. -/
noncomputable def incT (t : Fin m → Fin B) : Fin m → Fin B := fun i =>
  if CarryTo t i then bump (t i) else t i

/-- The `k`-th digit as a number (`0` beyond the track). -/
def dig (t : Fin m → Fin B) (i : ℕ) : ℕ := if h : i < m then (t ⟨i, h⟩).val else 0

/-- The number written on the first `k` cells. -/
def pre (t : Fin m → Fin B) (k : ℕ) : ℕ := ∑ i ∈ range k, dig t i * B ^ i

theorem val_eq_pre (t : Fin m → Fin B) : val t = pre t m := by
  rw [val, finFunctionFinEquiv_apply, pre]
  rw [← Fin.sum_univ_eq_sum_range (fun i => dig t i * B ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [dig]

theorem carryTo_zero (t : Fin m → Fin B) : CarryTo t 0 := fun _ _ h => absurd h (by omega)

theorem carryTo_succ (t : Fin m → Fin B) {k : ℕ} (hk : k < m) :
    CarryTo t (k + 1) ↔ CarryTo t k ∧ IsMax (t ⟨k, hk⟩) := by
  constructor
  · intro h
    exact ⟨fun j hj hjk => h j hj (by omega), h k hk (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj hjk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | rfl
    · exact h1 j hj h
    · exact h2

open Classical in
/-- **The carry invariant:** after the first `k` cells, the incremented prefix plus the
outgoing carry equals the old prefix plus one. -/
theorem pre_incT (t : Fin m → Fin B) :
    ∀ k ≤ m, pre (incT t) k + (if CarryTo t k then B ^ k else 0) = pre t k + 1 := by
  classical
  intro k
  induction k with
  | zero => intro _; simp [pre, carryTo_zero]
  | succ k ih =>
    intro hk
    have hkm : k < m := by omega
    have ih := ih (by omega)
    have hd : ∀ (s : Fin m → Fin B), dig s k = (s ⟨k, hkm⟩).val := fun s => by simp [dig, hkm]
    simp only [pre, sum_range_succ] at ih ⊢
    rw [hd, hd, carryTo_succ t hkm]
    set X := B ^ k
    have hX : B ^ (k + 1) = X * B := pow_succ B k
    set d := t ⟨k, hkm⟩ with hd_def
    have hinc : incT t ⟨k, hkm⟩ = if CarryTo t k then bump d else d := rfl
    by_cases hc : CarryTo t k
    · simp only [hc, ↓reduceIte] at ih
      simp only [hinc, hc, ↓reduceIte]
      by_cases hm : IsMax d
      · -- the digit was `B - 1`: it becomes `0`, the carry goes on
        have hm' : d.val + 1 = B := hm
        have hnl : ¬ (d.val + 1 < B) := by omega
        have hb : (bump d).val = 0 := by simp [bump, hnl]
        have hXB : X * B = X * d.val + X := by rw [← mul_add_one, hm']
        simp only [hb, hm, and_self, ↓reduceIte, zero_mul, add_zero, hX, hXB]
        linarith
      · -- otherwise it goes up by one and the carry stops
        have hlt : d.val + 1 < B := by simp only [IsMax] at hm; omega
        have hb : (bump d).val = d.val + 1 := by simp [bump, hlt]
        simp only [hb, hm, and_false, ↓reduceIte, add_zero]
        linarith
    · simp only [hc, ↓reduceIte, add_zero] at ih
      simp only [hinc, hc, ↓reduceIte, false_and, add_zero]
      omega

/-- **Incrementing adds one, modulo `B ^ m`.** -/
theorem val_incT (t : Fin m → Fin B) : val (incT t) = (val t + 1) % B ^ m := by
  classical
  have h := pre_incT t m le_rfl
  rw [← val_eq_pre, ← val_eq_pre] at h
  have h1 : val t < B ^ m := (finFunctionFinEquiv t).isLt
  have h2 : val (incT t) < B ^ m := (finFunctionFinEquiv (incT t)).isLt
  by_cases hc : CarryTo t m
  · simp only [hc, ↓reduceIte] at h
    rw [show val t + 1 = B ^ m by omega, Nat.mod_self]; omega
  · simp only [hc, ↓reduceIte, add_zero] at h
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- **The carry leaves the track iff the number was the largest one.** -/
theorem allMax_iff (t : Fin m → Fin B) : CarryTo t m ↔ val t + 1 = B ^ m := by
  classical
  have h := pre_incT t m le_rfl
  rw [← val_eq_pre, ← val_eq_pre] at h
  have h1 : val t < B ^ m := (finFunctionFinEquiv t).isLt
  have h2 : val (incT t) < B ^ m := (finFunctionFinEquiv (incT t)).isLt
  constructor
  · intro hc; simp only [hc, ↓reduceIte] at h; omega
  · intro he
    by_contra hc
    simp only [hc, ↓reduceIte, add_zero] at h
    omega

/-- The all-zero track is the number `0`. -/
theorem val_zero (hB : 0 < B) : val (fun _ : Fin m => (⟨0, hB⟩ : Fin B)) = 0 := by
  simp [val]

end Automata.Space.Digits
