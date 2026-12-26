/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.CFG.Pumping
import Mathlib.Tactic.FinCases

/-!
# B2 / M3: `{aⁿbⁿcⁿ}` is not context-free

Over `Fin 3` (`a = 0`, `b = 1`, `c = 2`), `abcL = {aⁿbⁿcⁿ}`.

**Theorem (`abc_not_contextFree`).** No context-free grammar generates `abcL`.

Pump `w = aᵖbᵖcᵖ` once (`u v v z x x y`). The result is again of the form `aᵐbᵐcᵐ`, so it is
sorted. Then `v v` is sorted, so `v` uses a single letter, and likewise `x`. Each letter count
grew by the same `k` (the counts stay equal), and `k > 0` since `vx ≠ ε`. So all three letters
occur in `v` or `x`, which hold at most two different letters. Contradiction.

The same proof also shows the language of the `abcM` example (`LBA/Example.lean`) is a
context-sensitive language that is not context-free.
-/

namespace Automata.CFG

open ContextFreeGrammar

/-- `aⁿbⁿcⁿ`. -/
def abc (n : ℕ) : List (Fin 3) := List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n 2

/-- The language `{aⁿbⁿcⁿ}`. -/
def abcL : Language (Fin 3) := {w | ∃ n, w = abc n}

theorem abc_sorted (n : ℕ) : (abc n).Pairwise (· ≤ ·) := by
  simp only [abc, List.pairwise_append, List.pairwise_replicate, List.mem_append,
    List.mem_replicate]
  refine ⟨⟨Or.inr le_rfl, Or.inr le_rfl, ?_⟩, Or.inr le_rfl, ?_⟩
  · rintro a ⟨-, rfl⟩ b ⟨-, rfl⟩; decide
  · rintro a (⟨-, rfl⟩ | ⟨-, rfl⟩) b ⟨-, rfl⟩ <;> decide

theorem count_abc (n : ℕ) (i : Fin 3) : (abc n).count i = n := by
  fin_cases i <;> simp [abc, List.count_replicate]

theorem length_eq_counts : ∀ l : List (Fin 3), l.length = l.count 0 + l.count 1 + l.count 2
  | [] => rfl
  | a :: l => by
    have := length_eq_counts l
    fin_cases a <;> simp <;> omega

/-- In a sorted `v ++ v`, all letters of `v` are equal. -/
theorem const_of_sorted {v : List (Fin 3)} (h : (v ++ v).Pairwise (· ≤ ·)) :
    ∀ a ∈ v, ∀ b ∈ v, a = b := by
  rw [List.pairwise_append] at h
  intro a ha b hb
  exact le_antisymm (h.2.2 a ha b hb) (h.2.2 b hb a ha)

/-- **A language made of the words `aⁿbⁿcⁿ`, containing all of them with `n ≥ 1`, is not
context-free.** -/
theorem not_contextFree_of {L : Language (Fin 3)} (h1 : ∀ n, 1 ≤ n → abc n ∈ L)
    (h2 : ∀ w ∈ L, ∃ m, w = abc m) : ¬ L.IsContextFree := by
  rintro ⟨g, hg⟩
  obtain ⟨p, hp⟩ := pumping g
  have hw : abc (p + 1) ∈ g.language := by rw [hg]; exact h1 _ (by omega)
  obtain ⟨u, v, z, x, y, heq, hpos, hmem⟩ := hp _ hw (by simp [abc]; omega)
  rw [hg] at hmem
  obtain ⟨m, hm⟩ := h2 _ hmem
  -- `v` and `x` each use one letter
  have hs := abc_sorted m
  rw [← hm] at hs
  have hv : ∀ a ∈ v, ∀ b ∈ v, a = b := const_of_sorted
    (hs.sublist (List.IsInfix.sublist ⟨u, z ++ x ++ x ++ y, by simp⟩))
  have hx : ∀ a ∈ x, ∀ b ∈ x, a = b := const_of_sorted
    (hs.sublist (List.IsInfix.sublist ⟨u ++ v ++ v ++ z, y, by simp⟩))
  -- every count grew by the same `k > 0`
  have hc : ∀ i : Fin 3, m = p + 1 + v.count i + x.count i := by
    intro i
    have h1 := congrArg (List.count i) hm
    have h2 := congrArg (List.count i) heq
    simp only [List.count_append, count_abc] at h1 h2
    omega
  have hlen := length_eq_counts (v ++ x)
  simp only [List.count_append, List.length_append] at hlen
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have hin : ∀ i : Fin 3, i ∈ v ∨ i ∈ x := by
    intro i
    have hi := hc i
    by_contra hn
    simp only [not_or] at hn
    rw [List.count_eq_zero_of_not_mem hn.1, List.count_eq_zero_of_not_mem hn.2] at hi
    omega
  rcases hin 0 with a0 | a0 <;> rcases hin 1 with a1 | a1 <;> rcases hin 2 with a2 | a2
  all_goals first
    | exact absurd (hv _ a0 _ a1) (by decide)
    | exact absurd (hv _ a0 _ a2) (by decide)
    | exact absurd (hv _ a1 _ a2) (by decide)
    | exact absurd (hx _ a0 _ a1) (by decide)
    | exact absurd (hx _ a0 _ a2) (by decide)
    | exact absurd (hx _ a1 _ a2) (by decide)

/-- **`{aⁿbⁿcⁿ}` is not context-free.** -/
theorem abc_not_contextFree : ¬ abcL.IsContextFree :=
  not_contextFree_of (fun n _ => ⟨n, rfl⟩) (fun _ h => h)

end Automata.CFG
