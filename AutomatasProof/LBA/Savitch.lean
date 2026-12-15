/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Savitch's theorem (the mathematical core)

**Savitch (1970):** `NSPACE(s) ⊆ DSPACE(s²)`. For LBAs:
*every nondeterministic LBA can be simulated deterministically in space `O(n²)`.*

This is the best known upper bound on the cost of removing nondeterminism from an
LBA. The first LBA problem asks whether `O(n²)` can be brought down to `O(n)`.
So Savitch marks exactly the gap that **Path A** (equal) has to close, and it shows
how far **Path B** (different) has to stay away from.

## The idea

An NLBA accepts `w` iff an accepting configuration is **reachable** from the
initial one in the *configuration graph* (`Config Γ σ n`, with edges `M.Next`).
That graph has `N = 2^O(n)` vertices (`config_card`).

A depth-first search would need to remember which vertices it has visited:
`N = 2^O(n)` bits, which is far too many. Savitch instead asks the question

> `savitch k u v`: "can `v` be reached from `u` in **at most `2^k` steps**?"

and answers it by **trying every midpoint `m`** and recursing twice:

```
  u ──── ≤ 2^(k-1) steps ────▶ m ──── ≤ 2^(k-1) steps ────▶ v
```

The two recursive calls run *one after the other*, so they can **reuse the same
memory**. The recursion depth is `k = log₂ N = O(n)`, and each level stores only
three vertices `(u, v, m)`, each `O(n)` bits. Total space: `O(n) · O(n) = O(n²)`.

## What is formalized here

* **Part 1** – `Within E k u v`: "`v` is reachable from `u` in at most `k` steps",
  and the *midpoint lemma* `within_add`.
* **Part 2** – the *pigeonhole bound*: in a graph with `|V|` vertices, anything
  reachable at all is reachable in at most `|V|` steps (`reflTransGen_iff_within_card`).
* **Part 3** – Savitch's algorithm `savitch` (a deterministic, total, Boolean
  function) and its correctness (`savitch_iff`, `reflTransGen_iff_savitch`).
* **Part 4** – the space bound: the recursion needs `O(n²)` bits on LBA
  configuration graphs (`savitch_space_lba`).
* **Part 5** – application: NLBA acceptance is decided by Savitch's algorithm
  (`NLBA.accepts_iff_savitch`).

**What is *not* formalized yet:** compiling `savitch` into an actual deterministic
Turing machine whose tape has `O(n²)` cells. That needs a general model of
space-bounded machines (our LBAs have exactly `n + 2` cells), which is a later
phase. Here, the space cost is an explicit accounting of the recursion stack
(`savitchSpace`), justified in its docstring.
-/

namespace Automata.Savitch

variable {V : Type} (E : V → V → Prop)

/-! ## Part 1 – Reachability in at most `k` steps -/

/-- `Within E k u v`: `v` can be reached from `u` using **at most** `k` edges.
Defined by recursion on `k`, extending paths by one edge **at the end**. -/
def Within : ℕ → V → V → Prop
  | 0,     u, v => u = v
  | k + 1, u, v => Within k u v ∨ ∃ w, Within k u w ∧ E w v

variable {E}

@[simp] theorem within_zero {u v : V} : Within E 0 u v ↔ u = v := Iff.rfl

theorem within_succ {k : ℕ} {u v : V} :
    Within E (k + 1) u v ↔ Within E k u v ∨ ∃ w, Within E k u w ∧ E w v := Iff.rfl

/-- At most one step: stay where you are, or follow one edge. -/
theorem within_one {u v : V} : Within E 1 u v ↔ u = v ∨ E u v := by
  simp [within_succ]

/-- A path of length `≤ k` is also a path of length `≤ k + 1`. -/
theorem Within.succ {k : ℕ} {u v : V} (h : Within E k u v) : Within E (k + 1) u v :=
  Or.inl h

/-- Monotonicity: `≤ j` steps implies `≤ k` steps whenever `j ≤ k`. -/
theorem Within.mono {j k : ℕ} {u v : V} (hjk : j ≤ k) (h : Within E j u v) :
    Within E k u v := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- **The midpoint lemma** (the heart of Savitch's algorithm):
a path of length `≤ a + b` is the same as a path of length `≤ a` to some
midpoint `m`, followed by a path of length `≤ b` from `m`.

Proof by induction on `b`. -/
theorem within_add {a b : ℕ} {u v : V} :
    Within E (a + b) u v ↔ ∃ m, Within E a u m ∧ Within E b m v := by
  induction b generalizing v with
  | zero =>
    -- `≤ a + 0` steps: take the midpoint `m = v`.
    simp
  | succ b ih =>
    -- Unfold the last step on the left, and use the induction hypothesis.
    change Within E (a + b) u v ∨ (∃ w, Within E (a + b) u w ∧ E w v) ↔ _
    simp only [ih]
    -- Now it is pure logic: rearrange the quantifiers.
    constructor
    · rintro (⟨m, hA, hB⟩ | ⟨w, ⟨m, hA, hB⟩, hE⟩)
      · exact ⟨m, hA, Or.inl hB⟩
      · exact ⟨m, hA, Or.inr ⟨w, hB, hE⟩⟩
    · rintro ⟨m, hA, hB | ⟨w, hB, hE⟩⟩
      · exact Or.inl ⟨m, hA, hB⟩
      · exact Or.inr ⟨w, ⟨m, hA, hB⟩, hE⟩

/-! ## Part 2 – Reachable at all ⟹ reachable in at most `|V|` steps

First we connect `Within` to Mathlib's `Relation.ReflTransGen` ("reachable in
finitely many steps"). Then comes the **pigeonhole argument**: let `S k` be the set
of vertices reachable from `u` within `k` steps. Then `S 0 ⊆ S 1 ⊆ S 2 ⊆ ⋯`, and

* once `S (k+1) = S k`, the sets never grow again (`within_stable`);
* while they keep growing, `|S k| ≥ k + 1`, which is impossible beyond `k = |V|`.

So everything reachable is already in `S |V|`. -/

/-- A bounded path is a path. -/
theorem Within.reflTransGen {k : ℕ} {u v : V} (h : Within E k u v) :
    Relation.ReflTransGen E u v := by
  induction k generalizing v with
  | zero => cases h; exact .refl
  | succ k ih =>
    rcases h with h | ⟨w, hw, hE⟩
    · exact ih h
    · exact (ih hw).tail hE

/-- A path has some length `k`. -/
theorem exists_within_of_reflTransGen {u v : V} (h : Relation.ReflTransGen E u v) :
    ∃ k, Within E k u v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hE ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Or.inr ⟨_, hk, hE⟩⟩

/-- **Stabilization:** if one more step reaches nothing new, then no number of
extra steps reaches anything new. -/
theorem within_stable {k : ℕ} {u : V} (hk : ∀ x, Within E (k + 1) u x → Within E k u x) :
    ∀ j x, Within E (k + j) u x → Within E k u x := by
  intro j
  induction j with
  | zero => intro x h; exact h
  | succ j ih =>
    intro x h
    have h' : Within E (k + j + 1) u x := h
    rcases h' with h' | ⟨w, hw, hE⟩
    · exact ih x h'
    · exact hk x (Or.inr ⟨w, ih w hw, hE⟩)

open Classical in
/-- `reachSet E u k`: the (finite) set of vertices reachable from `u` within `k` steps. -/
noncomputable def reachSet [Fintype V] (E : V → V → Prop) (u : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (Within E k u)

/-- **Pigeonhole bound:** anything reachable is reachable within `|V|` steps. -/
theorem within_card [Fintype V] {u v : V} {k : ℕ} (h : Within E k u v) :
    Within E (Fintype.card V) u v := by
  by_cases hstab : ∃ j < Fintype.card V, ∀ x, Within E (j + 1) u x → Within E j u x
  · -- The sets stop growing at some `j < |V|`.
    obtain ⟨j, hj, hjs⟩ := hstab
    have hjk : Within E (j + k) u v := h.mono (Nat.le_add_left k j)
    exact (within_stable hjs k v hjk).mono hj.le
  · -- Otherwise the sets grow at every step up to `|V|`: too many vertices!
    exfalso
    push Not at hstab
    have key : ∀ j ≤ Fintype.card V, j + 1 ≤ (reachSet E u j).card := by
      intro j hj
      induction j with
      | zero => exact Finset.card_pos.mpr ⟨u, by simp [reachSet]⟩
      | succ j ih =>
        obtain ⟨x, hx1, hx0⟩ := hstab j (by omega)
        have hsub : reachSet E u j ⊂ reachSet E u (j + 1) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨x, by simp [reachSet, hx1], by simp [reachSet, hx0]⟩
          · intro y hy
            simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact hy.succ
        have h1 := Finset.card_lt_card hsub
        have h2 := ih (by omega)
        omega
    have h1 := key _ le_rfl
    have h2 := Finset.card_le_univ (reachSet E u (Fintype.card V))
    omega

/-- Reachability in a finite graph is reachability within `|V|` steps. -/
theorem reflTransGen_iff_within_card [Fintype V] {u v : V} :
    Relation.ReflTransGen E u v ↔ Within E (Fintype.card V) u v :=
  ⟨fun h => (exists_within_of_reflTransGen h).elim fun _ hk => within_card hk,
   Within.reflTransGen⟩

/-! ## Part 3 – Savitch's algorithm

`savitch E k u v` is a **deterministic, total** procedure returning a `Bool`.
The case `k + 1` loops over **all** possible midpoints `m` (there are finitely
many, since `V` is a `Fintype`) and makes two recursive calls for each. -/

variable [Fintype V] [DecidableEq V] [DecidableRel E]

variable (E) in
/-- **Savitch's algorithm.** `savitch E k u v = true` iff `v` is reachable from `u`
in at most `2^k` steps. -/
def savitch : ℕ → V → V → Bool
  | 0,     u, v => decide (u = v ∨ E u v)
  | k + 1, u, v => decide (∃ m, savitch k u m = true ∧ savitch k m v = true)

/-- **Correctness of Savitch's algorithm**, by induction on `k`, using
`2^(k+1) = 2^k + 2^k` and the midpoint lemma. -/
theorem savitch_iff (k : ℕ) (u v : V) : savitch E k u v = true ↔ Within E (2 ^ k) u v := by
  induction k generalizing u v with
  | zero => simp [savitch, within_one]
  | succ k ih =>
    rw [pow_succ, mul_two, within_add]
    simp [savitch, ih]

/-- **Savitch decides reachability:** with recursion depth `⌈log₂ |V|⌉`, the
algorithm answers "is `v` reachable from `u`?" exactly. -/
theorem reflTransGen_iff_savitch (u v : V) :
    Relation.ReflTransGen E u v ↔ savitch E (Nat.clog 2 (Fintype.card V)) u v = true := by
  rw [savitch_iff]
  constructor
  · intro h
    exact (reflTransGen_iff_within_card.mp h).mono (Nat.le_pow_clog (by norm_num) _)
  · exact Within.reflTransGen

/-- Sanity check on a concrete graph: the path `0 → 1 → 2 → 3` on `Fin 4`.
Vertex `3` is reachable from `0` in `≤ 2² = 4` steps, but not in `≤ 2¹ = 2`. -/
example : savitch (fun i j : Fin 4 => (j : ℕ) = i + 1) 2 0 3 = true := by decide
example : savitch (fun i j : Fin 4 => (j : ℕ) = i + 1) 1 0 3 = false := by decide

/-! ## Part 4 – The space bound

**Cost model.** To evaluate `savitch E k u v` deterministically, keep a stack with
one *frame* per recursion level. A frame stores three vertices: the endpoints
`u`, `v` and the current midpoint candidate `m` (the loop over `m` just
increments `m`, and the two recursive calls run one after the other and reuse
the frame below). There are `k + 1` levels, and a vertex of `V` is written with
`⌈log₂ |V|⌉` bits. So the space is `(k + 1) · 3 · ⌈log₂ |V|⌉` bits.

*Time*, in contrast, is huge (`|V|^O(k)`): Savitch trades time for space. -/

/-- Bits used by the recursion stack of `savitch` with depth `k`, when each
vertex is written with `b` bits. -/
def savitchSpace (k b : ℕ) : ℕ := (k + 1) * (3 * b)

end Automata.Savitch

namespace Automata.LBA

open Automata.Savitch

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ]

/-- An LBA configuration fits in `O(n)` bits: with `K = 2·|σ|·|Γ|`, there are at
most `K^(n+2)` configurations, so `⌈log₂ #configs⌉ ≤ (n + 2) · ⌈log₂ K⌉`. -/
theorem clog_config_card_le (n : ℕ) :
    Nat.clog 2 (Fintype.card (Config Γ σ n)) ≤
      (n + 2) * Nat.clog 2 (2 * Fintype.card σ * Fintype.card Γ) := by
  set s := Fintype.card σ
  set g := Fintype.card Γ
  set c := Nat.clog 2 (2 * s * g)
  -- Step 1: count configurations crudely, #configs ≤ (2·s·g)^(n+2).
  have hcard : Fintype.card (Config Γ σ n) ≤ (2 * s * g) ^ (n + 2) := by
    rw [config_card, mul_pow, mul_pow]
    have h1 : s ≤ s ^ (n + 2) := Nat.le_self_pow (by omega) s
    have h2 : n + 2 ≤ 2 ^ (n + 2) := Nat.lt_two_pow_self.le
    calc s * ((n + 2) * g ^ (n + 2)) = (n + 2) * s * g ^ (n + 2) := by ring
      _ ≤ 2 ^ (n + 2) * s ^ (n + 2) * g ^ (n + 2) := by gcongr
  -- Step 2: (2·s·g) ≤ 2^c, hence (2·s·g)^(n+2) ≤ 2^((n+2)·c).
  have hK : (2 * s * g) ^ (n + 2) ≤ 2 ^ ((n + 2) * c) := by
    rw [Nat.mul_comm (n + 2) c, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by norm_num) _) _
  exact Nat.clog_le_of_le_pow (hcard.trans hK)

/-- **Savitch's space bound for LBAs:** running `savitch` on the configuration
graph of an NLBA, with recursion depth `⌈log₂ #configs⌉` and vertices of
`⌈log₂ #configs⌉` bits, uses at most `C · (n + 2)²` bits, where the constant `C`
depends only on the machine (its numbers of states and tape symbols), **not on
the input**. That is, space `O(n²)`. -/
theorem savitch_space_lba (n : ℕ) :
    let D := Nat.clog 2 (Fintype.card (Config Γ σ n))
    savitchSpace D D ≤
      3 * (Nat.clog 2 (2 * Fintype.card σ * Fintype.card Γ) + 1) ^ 2 * (n + 2) ^ 2 := by
  intro D
  set c := Nat.clog 2 (2 * Fintype.card σ * Fintype.card Γ)
  have hD : D ≤ (n + 2) * c := clog_config_card_le n
  -- Both the depth `D + 1` and the vertex size `D` are at most `(n+2)(c+1)`.
  have h1 : D + 1 ≤ (n + 2) * (c + 1) := by nlinarith
  have h2 : D ≤ (n + 2) * (c + 1) := by nlinarith
  calc savitchSpace D D = (D + 1) * (3 * D) := rfl
    _ ≤ ((n + 2) * (c + 1)) * (3 * ((n + 2) * (c + 1))) := by gcongr
    _ = 3 * (c + 1) ^ 2 * (n + 2) ^ 2 := by ring

/-! ## Part 5 – Application: NLBA acceptance via Savitch -/

open Classical in
/-- **An NLBA accepts `w` iff Savitch's deterministic procedure finds an accepting
configuration reachable from the initial one** (with recursion depth
`⌈log₂ #configs⌉ = O(n)`, hence `O(n²)` space by `savitch_space_lba`).

(The `open Classical` only provides `Bool`-valued tests for the one-step relation
`M.Next` and for equality of configurations. Each of these is a *local* check
on the two configurations, and a real machine does it in `O(n)` space.) -/
theorem NLBA.accepts_iff_savitch (M : NLBA α Γ σ) (w : List α) :
    w ∈ M.accepts ↔ ∃ c : Config Γ σ w.length,
      savitch (M.Next (n := w.length))
        (Nat.clog 2 (Fintype.card (Config Γ σ w.length))) (M.init w) c = true ∧
      c.1 ∈ M.accept :=
  exists_congr fun _ => and_congr_left' (reflTransGen_iff_savitch _ _)

end Automata.LBA
