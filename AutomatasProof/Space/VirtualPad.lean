/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.Padding

/-!
# The virtual padded input (for Down)

In the Down direction, the deterministic linear-space machine `E` gets `w`
(length `n`) and simulates the log-space machine `D` on the **virtual** input

```
  vpad w  =  w # # … #      with 2ⁿ − 1 blanks,  total length  m = n + 2ⁿ − 1.
```

Why `2ⁿ − 1` blanks?

* `⌊log₂ m⌋ = n` (`log_vpad_length`), so `D` runs with **exactly `n` work cells**,
  the same as `E`. `E` can keep `D`'s work tape as it is, cell by cell.
* `vpad w ∈ pad(L) ↔ w ∈ L` (`vpad_mem_padL`).
* `D`'s input head position `p ∈ [0, m + 1]` is stored by `E` as follows. While
  `p ≤ n`, `E`'s own input head is at `p`. Beyond that, `E`'s head waits on its `⊣`
  (cell `n + 1`) and an `n`-bit counter holds `e = p − (n + 1) ∈ [0, 2ⁿ − 1]`. The
  virtual `⊣` sits exactly at `e = 2ⁿ − 1`, the "all ones" value, which `E` can
  test in one scan (`Counter.all_toBits_eq_true`).

This file proves what `D` reads at every position of the virtual input:
`inputAt_vpad_low` (on `w`) and `inputAt_vpad_high` (on the padding).
-/

namespace Automata.Space

variable {α : Type}

/-- The virtual input: `w` followed by `2^|w| − 1` blanks. -/
def vpad (w : List α) : List (Option α) := pad w (2 ^ w.length - 1)

theorem vpad_length (w : List α) : (vpad w).length = w.length + (2 ^ w.length - 1) :=
  pad_length _ _

/-- `⌊log₂ (n + 2ⁿ − 1)⌋ = n`: the simulated machine gets exactly `n` work cells. -/
theorem log_vpad_length (w : List α) : Nat.log 2 (vpad w).length = w.length := by
  rw [vpad_length]
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [h]; simp
  · rw [Nat.log_eq_iff (Or.inl (by omega))]
    have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    have h2 : w.length < 2 ^ w.length := Nat.lt_two_pow_self
    constructor
    · omega
    · rw [pow_succ]; omega

/-- **The virtual input is faithful:** `vpad w ∈ pad(L) ↔ w ∈ L`. -/
theorem vpad_mem_padL (L : Set (List α)) (w : List α) : vpad w ∈ padL L ↔ w ∈ L := by
  change prefixOf (vpad w) ∈ L ∧ (prefixOf (vpad w)).length ≤ Nat.log 2 (vpad w).length ↔ _
  rw [log_vpad_length, vpad, prefixOf_pad]
  simp

/-- An input symbol of `w`, seen as a symbol of the padded alphabet. -/
def liftIn : InSym α → InSym (Option α)
  | .lend => .lend
  | .sym a => .sym (some a)
  | .rend => .rend

/-- **On `w`'s part** (positions `0 … n`), the virtual input shows `w`'s symbols. -/
theorem inputAt_vpad_low (w : List α) (p : ℕ) (hp : p ≤ w.length) :
    inputAt (vpad w) ⟨p, by rw [vpad_length]; omega⟩ = liftIn (inputAt w ⟨p, by omega⟩) := by
  unfold inputAt
  by_cases h0 : p = 0
  · simp [h0, liftIn]
  · have hb : p - 1 < w.length := by omega
    have hb' : p - 1 < (vpad w).length := by rw [vpad_length]; omega
    simp only [h0, ↓reduceIte, hb, hb', ↓reduceDIte, liftIn, List.get_eq_getElem]
    simp [vpad, pad, List.getElem_append_left, hb]

/-- **On the padding** (positions `n + 1 + e`, `e < 2ⁿ`), the virtual input shows a
blank `#`, except at the very end `e = 2ⁿ − 1`, which is the right endmarker `⊣`. -/
theorem inputAt_vpad_high (w : List α) (e : ℕ) (he : e < 2 ^ w.length) :
    inputAt (vpad w) ⟨w.length + 1 + e, by rw [vpad_length]; omega⟩ =
      if e = 2 ^ w.length - 1 then .rend else .sym none := by
  unfold inputAt
  have h0 : w.length + 1 + e ≠ 0 := by omega
  simp only [h0, ↓reduceIte, List.get_eq_getElem]
  by_cases hend : e = 2 ^ w.length - 1
  · have hb : ¬ (w.length + 1 + e - 1 < (vpad w).length) := by rw [vpad_length]; omega
    rw [dite_eq_right hb]
    simp [hend]
  · have hb : w.length + 1 + e - 1 < (vpad w).length := by rw [vpad_length]; omega
    simp only [hb, ↓reduceDIte, hend]
    simp [vpad, pad, List.getElem_append_right]

end Automata.Space
