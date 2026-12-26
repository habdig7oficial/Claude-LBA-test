/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Catalytic.CookMertz
import AutomatasProof.LBA.Savitch

/-!
# D2: Savitch's recursion as a Cook–Mertz tree, and what it costs

Savitch's recursion is a tree evaluation. The node `(ℓ, u, v)` has the 1-bit value
"`v` is reachable from `u` within `2^ℓ` steps". It has two children per midpoint `w`, namely
`(ℓ-1, u, w)` and `(ℓ-1, w, v)`, and it computes `OR_w (left_w AND right_w)`.

**Theorem (`savTree_val`).** The root value of `savTree e ℓ u v` is `Savitch.savitch E ℓ u v`.
Hence (`savTree_iff`) it is true iff `Within E (2^ℓ) u v`. Cook–Mertz (`CookMertz.add_spec`) can
therefore decide reachability from this tree.

**The cost (`savTree_cost`).** The tree has fan-in `d = 2N` (with `N = |V|`), bit-length `b = 1` and
height `D = ⌈log₂ N⌉`. Cook–Mertz then needs:
* global storage of at least `2N + 1` registers: exponential for an LBA. This is the same
  register-per-midpoint obstruction as catalytic Savitch (`catalytic_space`);
* local storage of at least `D²` bits: exactly Savitch.

So Cook–Mertz, applied to the obvious tree, beats nothing. It beats Savitch only on trees with
**small fan-in × bit-length** (`d·b = O(n)`) and **short height** (`h·log(d·b) = O(n)`).
The analysis at the end of `Frontier` asks whether configuration graphs have such trees.
-/

namespace Automata.Catalytic.CookMertz

open Automata.Savitch

variable {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop) [DecidableRel E] {N : ℕ}

/-- Savitch's recursion tree. The children of a node are indexed by `(w, side)`, where `w` is a
midpoint and `side` is `0` (left half) or `1` (right half). -/
def savTree (e : V ≃ Fin N) : ℕ → V → V → Tree (N * 2) 1
  | 0, u, v => .leaf fun _ => decide (u = v ∨ E u v)
  | ℓ + 1, u, v => .node
      (fun vals _ => decide (∃ w : Fin N,
        vals (finProdFinEquiv (w, 0)) 0 = true ∧ vals (finProdFinEquiv (w, 1)) 0 = true))
      (fun r => match (finProdFinEquiv.symm r).2 with
        | 0 => savTree e ℓ u (e.symm (finProdFinEquiv.symm r).1)
        | 1 => savTree e ℓ (e.symm (finProdFinEquiv.symm r).1) v)

/-- **Correctness: the tree evaluates Savitch's procedure.** -/
theorem savTree_val (e : V ≃ Fin N) (ℓ : ℕ) (u v : V) :
    (savTree E e ℓ u v).val 0 = savitch E ℓ u v := by
  induction ℓ generalizing u v with
  | zero => rfl
  | succ ℓ ih =>
    simp only [savTree, Tree.val, savitch, Equiv.symm_apply_apply]
    simp only [ih, decide_eq_decide]
    exact ⟨fun ⟨w, h1, h2⟩ => ⟨e.symm w, h1, h2⟩,
      fun ⟨w, h1, h2⟩ => ⟨e w, by simpa using h1, by simpa using h2⟩⟩

omit [Fintype V] in
theorem savTree_iff [Finite V] (e : V ≃ Fin N) (ℓ : ℕ) (u v : V) :
    (savTree E e ℓ u v).val 0 = true ↔ Within E (2 ^ ℓ) u v := by
  have := Fintype.ofFinite V
  rw [savTree_val, savitch_iff]

/-- **The cost of Cook–Mertz on Savitch's tree.** With fan-in `d = 2N`, `b = 1` and depth
`D = ⌈log₂ N⌉`, for any round count `m` and field size `L ≥ 1`:
* the global storage is at least `2N + 1` registers;
* the local storage is at least `D · D` bits, which is Savitch's bound. -/
theorem savTree_cost (m L : ℕ) (hL : 1 ≤ L) :
    let D := Nat.clog 2 N
    2 * N + 1 ≤ cmGlobal (N * 2) 1 L ∧ D * D ≤ cmLocal D m (N * 2) := by
  intro D
  refine ⟨?_, ?_⟩
  · simp only [cmGlobal]; nlinarith
  · simp only [cmLocal]
    have : D ≤ Nat.clog 2 (N * 2) := Nat.clog_mono_right _ (by omega)
    exact Nat.mul_le_mul_left D (by omega)

end Automata.Catalytic.CookMertz
