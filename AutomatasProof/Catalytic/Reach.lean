/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Catalytic.Register
import AutomatasProof.LBA.Savitch
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.ZMod.Basic

/-!
# C2: from walk counts to reachability

`adj E` is the 0/1 adjacency matrix of `E` with a self-loop added at every vertex.

* `walks_ne_zero`: over `ℕ`, the entry `(adj E ^ k) s t` is nonzero iff `t` is reachable from
  `s` in at most `k` steps (`Savitch.Within`).
* `walks_le`: that entry is at most `|V|^k`.

The catalytic test of `Register` runs over `ZMod q`, so it sees the walk count only modulo `q`.

* `modulus_exists`: a count `0 < c < lcm(1..B)` is nonzero modulo some `q ≤ B`.
* Since `2^B ≤ lcm(1..B)` (Mathlib: `Chebyshev.two_pow_le_lcmUpto`), the bound
  `B = k · ⌈log₂ |V|⌉ + 7` suffices. Hence a modulus fits in `O(log k + log log |V|)` bits.

**Theorem (`within_iff_test`).** `t` is reachable from `s` in at most `2^d` steps iff, for some
`q ≤ B`, the catalytic test over `ZMod q` returns a nonzero value. This holds whatever the
initial contents of the borrowed memory are, and every test restores that memory.
-/

namespace Automata.Catalytic

open Matrix Automata.Savitch

variable {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop) [DecidableRel E]

/-- Adjacency matrix with self-loops, over `ℕ`. -/
def adj : Matrix V V ℕ := fun u v => if u = v ∨ E u v then 1 else 0

theorem walks_ne_zero (k : ℕ) (s t : V) : (adj E ^ k) s t ≠ 0 ↔ Within E k s t := by
  induction k generalizing t with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Within]
    split_ifs with h <;> simp [h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Ne, Finset.sum_eq_zero_iff]
    simp only [Finset.mem_univ, true_implies, not_forall, mul_ne_zero_iff, adj, ih]
    simp only [Within, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    constructor
    · rintro ⟨w, hw, rfl | he⟩
      · exact Or.inl hw
      · exact Or.inr ⟨w, hw, he⟩
    · rintro (h | ⟨w, hw, he⟩)
      · exact ⟨t, h, Or.inl rfl⟩
      · exact ⟨w, hw, Or.inr he⟩

theorem walks_le (k : ℕ) (s t : V) : (adj E ^ k) s t ≤ Fintype.card V ^ k := by
  induction k generalizing t with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ, mul_comm _ (Fintype.card V)]
    calc ∑ w, (adj E ^ k) s w * adj E w t
        ≤ ∑ _w : V, Fintype.card V ^ k * 1 := by
          gcongr with w
          · exact ih w
          · simp only [adj]; split_ifs <;> simp
      _ = _ := by simp

/-- The adjacency matrix read in `ZMod q`. -/
def adjMod (q : ℕ) : Matrix V V (ZMod q) := (adj E).map (Nat.cast : ℕ → ZMod q)

theorem adjMod_pow (q k : ℕ) (s t : V) :
    (adjMod E q ^ k) s t = (((adj E ^ k) s t : ℕ) : ZMod q) := by
  change ((Nat.castRingHom (ZMod q)).mapMatrix (adj E) ^ k) s t = _
  rw [← map_pow]; rfl

/-- A count below `lcm(1..B)` that is positive is nonzero modulo some `q ≤ B`. -/
theorem modulus_exists {c B : ℕ} (hc : 0 < c) (hB : c < Nat.lcmUpto B) :
    ∃ q ∈ Finset.Icc 1 B, (c : ZMod q) ≠ 0 := by
  by_contra hno
  push Not at hno
  have hd : Nat.lcmUpto B ∣ c :=
    Finset.lcm_dvd fun q hq => (ZMod.natCast_eq_zero_iff c q).mp (hno q hq)
  exact absurd (Nat.le_of_dvd hc hd) (by omega)

/-- The modulus bound for walks of length `k` on `N` vertices. -/
def modB (k N : ℕ) : ℕ := k * Nat.clog 2 N + 7

omit [DecidableEq V] in
theorem card_pow_lt_lcm (k : ℕ) :
    Fintype.card V ^ k < Nat.lcmUpto (modB k (Fintype.card V)) := by
  calc Fintype.card V ^ k ≤ (2 ^ Nat.clog 2 (Fintype.card V)) ^ k := by
        gcongr; exact Nat.le_pow_clog (by norm_num) _
    _ = 2 ^ (k * Nat.clog 2 (Fintype.card V)) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ modB k (Fintype.card V) := Nat.pow_lt_pow_right (by norm_num) (by simp [modB])
    _ ≤ _ := Chebyshev.two_pow_le_lcmUpto (by simp [modB])

/-- Bounded reachability is decided by walk counts modulo small numbers. -/
theorem within_iff_mod (k : ℕ) (s t : V) :
    Within E k s t ↔ ∃ q ∈ Finset.Icc 1 (modB k (Fintype.card V)), (adjMod E q ^ k) s t ≠ 0 := by
  simp only [adjMod_pow]
  constructor
  · intro h
    exact modulus_exists (Nat.pos_of_ne_zero ((walks_ne_zero E k s t).mpr h))
      ((walks_le E k s t).trans_lt (card_pow_lt_lcm k))
  · rintro ⟨q, _, hq⟩
    refine (walks_ne_zero E k s t).mp fun h0 => hq ?_
    rw [h0, Nat.cast_zero]

/-- **Catalytic reachability.** Fix *any* contents `cat q` of the borrowed memory, one for each
modulus. Then `t` is reachable from `s` in at most `2^d` steps iff some test over `ZMod q`, with
`q ≤ B`, returns a nonzero value. Every test hands the memory back unchanged
(`test_restores`). -/
theorem within_iff_test (d : ℕ) (s t : V) (cat : ∀ q : ℕ, Mem (ZMod q) V) :
    Within E (2 ^ d) s t ↔
      ∃ q ∈ Finset.Icc 1 (modB (2 ^ d) (Fintype.card V)),
        (test (adjMod E q) d s t (cat q)).1 ≠ 0 := by
  simp only [test_spec]
  exact within_iff_mod E _ s t

theorem test_restores (q d : ℕ) (s t : V) (x : Mem (ZMod q) V) :
    (test (adjMod E q) d s t x).2 = x := by
  rw [test_spec]

/-- Sanity check: the path `0 → 1 → 2` on `Fin 3`, over `ZMod 7`. -/
def pathA : Matrix (Fin 3) (Fin 3) (ZMod 7) := fun i j => if (j : ℕ) = i + 1 then 1 else 0

/-- Starting from a nonzero, arbitrary-looking catalyst, the test finds the single walk of length
`2 = 2^1` from `0` to `2`. It finds none from `0` to `1`, and it gives the catalyst back. -/
example : (test pathA 1 0 2 (fun b v => (b + 3 * v.val : ZMod 7))).1 = 1 := by decide
example : (test pathA 1 0 1 (fun b v => (b + 3 * v.val : ZMod 7))).1 = 0 := by decide

end Automata.Catalytic
