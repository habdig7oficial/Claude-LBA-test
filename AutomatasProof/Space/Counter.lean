/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import Mathlib.Tactic.Ring

/-!
# A verified binary counter

The Down half of the padding lemma stores a number `e < 2ⁿ` on a track of the
work tape, as `n` bits, **least significant bit first** (cell 1 holds bit 0).
A machine updates it with two classic one-pass algorithms:

* **increment**: walk right; turn every `1` into `0` until the first `0`,
  which becomes `1`;
* **decrement**: walk right; turn every `0` into `1` until the first `1`,
  which becomes `0`.

It also tests two conditions in a single scan: *all ones* (`e = 2ⁿ − 1`) and
*all zeros* (`e = 0`).

Here the algorithms are written as list functions (`inc`, `dec`), exactly as the
machine executes them cell by cell, and proven to compute `e + 1`, `e - 1`, and
the two tests.
-/

namespace Automata.Space.Counter

/-- The `n`-bit binary representation of `e`, least significant bit first. -/
def toBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, e => decide (e % 2 = 1) :: toBits n (e / 2)

/-- Increment, as the machine does it: carry through the `1`s. -/
def inc : List Bool → List Bool
  | [] => []
  | false :: l => true :: l
  | true :: l => false :: inc l

/-- Decrement, as the machine does it: borrow through the `0`s. -/
def dec : List Bool → List Bool
  | [] => []
  | true :: l => false :: l
  | false :: l => true :: dec l

@[simp] theorem length_toBits (n e : ℕ) : (toBits n e).length = n := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => simp [toBits, ih]

theorem toBits_succ (n e : ℕ) :
    toBits (n + 1) e = decide (e % 2 = 1) :: toBits n (e / 2) := rfl

/-- **Increment is correct** (when there is no overflow). -/
theorem inc_toBits (n e : ℕ) (h : e + 1 < 2 ^ n) : inc (toBits n e) = toBits n (e + 1) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ] at h
    rw [toBits_succ, toBits_succ]
    rcases Nat.mod_two_eq_zero_or_one e with he | he
    · -- lowest bit 0: it becomes 1, nothing else changes
      have h1 : (e + 1) % 2 = 1 := by omega
      have h2 : (e + 1) / 2 = e / 2 := by omega
      simp [he, h1, h2, inc]
    · -- lowest bit 1: it becomes 0, and the carry goes to the rest
      have h1 : (e + 1) % 2 = 0 := by omega
      have h2 : (e + 1) / 2 = e / 2 + 1 := by omega
      simp only [he, h1, h2, decide_true, inc]
      rw [ih (e / 2) (by omega)]
      simp

/-- **Decrement is correct** (when the counter is not zero). -/
theorem dec_toBits (n e : ℕ) (h0 : 0 < e) (h : e < 2 ^ n) :
    dec (toBits n e) = toBits n (e - 1) := by
  induction n generalizing e with
  | zero => simp at h; omega
  | succ n ih =>
    rw [pow_succ] at h
    rw [toBits_succ, toBits_succ]
    rcases Nat.mod_two_eq_zero_or_one e with he | he
    · -- lowest bit 0: it becomes 1, and the borrow goes to the rest
      have h1 : (e - 1) % 2 = 1 := by omega
      have h2 : (e - 1) / 2 = e / 2 - 1 := by omega
      rw [he, h1, h2]
      simp only [show decide ((0 : ℕ) = 1) = false from rfl,
        dec]
      rw [ih (e / 2) (by omega) (by omega)]
      simp
    · -- lowest bit 1: it becomes 0, nothing else changes
      have h1 : (e - 1) % 2 = 0 := by omega
      have h2 : (e - 1) / 2 = e / 2 := by omega
      simp [he, h1, h2, dec]

/-- **All ones** means `e = 2ⁿ − 1` (the largest `n`-bit number). -/
theorem all_toBits_eq_true (n e : ℕ) (h : e < 2 ^ n) :
    (toBits n e).all id = true ↔ e = 2 ^ n - 1 := by
  induction n generalizing e with
  | zero => rw [pow_zero] at h; simp [toBits]; omega
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ] at h ⊢
    rw [toBits_succ]
    simp only [List.all_cons, id, Bool.and_eq_true, decide_eq_true_eq]
    rw [ih (e / 2) (by omega)]
    omega

/-- **All zeros** means `e = 0`. -/
theorem all_toBits_eq_false (n e : ℕ) (h : e < 2 ^ n) :
    (toBits n e).all (fun b => !b) = true ↔ e = 0 := by
  induction n generalizing e with
  | zero => rw [pow_zero] at h; simp [toBits]; omega
  | succ n ih =>
    rw [pow_succ] at h
    rw [toBits_succ]
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [ih (e / 2) (by omega)]
    omega

/-- Sanity checks: `6 = 0b110` is written `[0, 1, 1]` (LSB first); `6 + 1 = 7`. -/
example : toBits 3 6 = [false, true, true] := by decide
example : inc (toBits 3 6) = toBits 3 7 := by decide
example : dec (toBits 3 6) = toBits 3 5 := by decide

end Automata.Space.Counter
