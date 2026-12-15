/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Savitch

/-!
# Inductive counting (the heart of Immerman–Szelepcsényi)

**The problem.** A nondeterministic machine can easily *prove* that a vertex `z` is
reachable from `s` in a graph: guess a path. Can it also prove that `z` is
**not** reachable? Immerman (1988) and Szelepcsényi (1987) showed that it can,
with only a constant number of extra counters.

**The idea (inductive counting).** Let `R k` be the set of vertices reachable from `s`
within `k` steps, and `c k = |R k|`.

* If the machine *knows* `c k`, it can recognize `R k` exactly. To decide whether
  `v ∈ R (k+1)`, it walks through **all** vertices `u`, guesses which ones are in
  `R k`, and proves each guess by guessing a path. It counts the proven ones.
  If the count reaches `c k`, then *every* vertex of `R k` was found, so the
  answer "`v ∉ R (k+1)`" can be trusted as well.
* So from `c k` the machine computes `c (k+1)`, by counting the `v` with `v ∈ R (k+1)`.
* Starting from `c 0 = 1` (just `s`), it reaches `c N = |everything reachable|`.
  A last pass over all `u` then certifies that no reachable vertex is accepting.

**This file.** The algorithm is written as an abstract nondeterministic machine
whose registers hold vertices or counts, all of type `Fin (N + 1)` (the graph's
vertices). Each step is simple enough to be one left-to-right pass over a tape
later on. The main theorem, `accept_iff`, says:

> the machine can reach its accepting state **iff** no accepting vertex is reachable.

* **Soundness** (`⇒`): an invariant, `Inv`, holds in every reachable state.
* **Completeness** (`⇐`): we build the accepting run loop by loop.
-/

namespace Automata.Counting

open Automata.Savitch

/-! ## Part 0 – A sharper pigeonhole bound

In a graph with `|V|` vertices, anything reachable is reachable within `|V| - 1`
steps. -/

theorem within_card_pred {V : Type} [Fintype V] {E : V → V → Prop} {u v : V} {k : ℕ}
    (h : Within E k u v) : Within E (Fintype.card V - 1) u v := by
  by_cases hstab : ∃ j < Fintype.card V - 1, ∀ x, Within E (j + 1) u x → Within E j u x
  · obtain ⟨j, hj, hjs⟩ := hstab
    have hjk : Within E (j + k) u v := h.mono (Nat.le_add_left k j)
    exact (within_stable hjs k v hjk).mono hj.le
  · push Not at hstab
    -- otherwise the sets grow at every step, and end up containing every vertex
    have key : ∀ j ≤ Fintype.card V - 1, j + 1 ≤ (reachSet E u j).card := by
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
    have h2 := Finset.card_le_univ (reachSet E u (Fintype.card V - 1))
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    have huniv : reachSet E u (Fintype.card V - 1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by omega)
    have hv : v ∈ reachSet E u (Fintype.card V - 1) := by rw [huniv]; exact Finset.mem_univ v
    simpa [reachSet] using hv

/-! ## Part 1 – The machine -/

/-- Program counters. The flag `f` says whether we are in the **final** phase
(certifying non-acceptance) or in a counting round. -/
inductive PC
  /-- top of the outer loop: is `k` the last round? -/
  | head
  /-- start the `u`-loop for the current `v` (or for the final phase) -/
  | vstart (f : Bool)
  /-- guess: is `u` in `R k`? -/
  | ustart (f : Bool)
  /-- proving `u ∈ R k` by walking a path from `s` (current vertex `x`, length `j`) -/
  | path (f : Bool)
  /-- `u ∈ R k` is proven: count it -/
  | claimed (f : Bool)
  /-- next `u` -/
  | unext (f : Bool)
  /-- end of the `u`-loop: check the count, then next `v` -/
  | vend
  /-- end of a round: `c := c2`, `k := k + 1` -/
  | oend
  /-- end of the final phase: check the count -/
  | fend
  /-- accept: nothing reachable is accepting -/
  | acc

/-- The machine's state: a program counter, a flag `b` ("`v ∈ R (k+1)` seen") and
eight registers. -/
structure St (N : ℕ) where
  pc : PC
  /-- has some counted `u` an edge into `v` (or `u = v`)? -/
  b : Bool
  /-- the round: we know `c = |R k|` -/
  k : Fin (N + 1)
  /-- `|R k|` -/
  c : Fin (N + 1)
  /-- running count of `R (k+1)` -/
  c2 : Fin (N + 1)
  /-- the vertex being tested for `R (k+1)` -/
  v : Fin (N + 1)
  /-- the vertex being guessed in or out of `R k` -/
  u : Fin (N + 1)
  /-- how many `u` were proven to be in `R k` -/
  m : Fin (N + 1)
  /-- the current vertex of a guessed path -/
  x : Fin (N + 1)
  /-- the length of the guessed path so far -/
  j : Fin (N + 1)

variable {N : ℕ} (E : Fin (N + 1) → Fin (N + 1) → Prop) (s : Fin (N + 1))
  (Acc : Fin (N + 1) → Prop)

/-- One step of the machine. Each step is one simple operation on the registers
(the only guesses: claim/skip `u`, stop/extend the path, and the next path vertex). -/
inductive Step : St N → St N → Prop
  | headLast (st : St N) : st.pc = .head → st.k = Fin.last N →
      Step st {st with pc := .vstart true, c2 := 0, v := 0}
  | headGo (st : St N) : st.pc = .head → st.k ≠ Fin.last N →
      Step st {st with pc := .vstart false, c2 := 0, v := 0}
  | vstart (st : St N) (f : Bool) : st.pc = .vstart f →
      Step st {st with pc := .ustart f, m := 0, u := 0, b := false}
  | skip (st : St N) (f : Bool) : st.pc = .ustart f → Step st {st with pc := .unext f}
  | claim (st : St N) (f : Bool) : st.pc = .ustart f →
      Step st {st with pc := .path f, x := s, j := 0}
  | stop (st : St N) (f : Bool) : st.pc = .path f → st.x = st.u →
      Step st {st with pc := .claimed f}
  | step (st : St N) (f : Bool) (x' : Fin (N + 1)) : st.pc = .path f → st.j ≠ st.k →
      st.j ≠ Fin.last N → E st.x x' → Step st {st with x := x', j := st.j + 1}
  | claimedF (st : St N) (b' : Bool) : st.pc = .claimed false → st.m ≠ Fin.last N →
      (b' = true ↔ (st.b = true ∨ st.u = st.v ∨ E st.u st.v)) →
      Step st {st with pc := .unext false, m := st.m + 1, b := b'}
  | claimedT (st : St N) : st.pc = .claimed true → st.m ≠ Fin.last N → ¬ Acc st.u →
      Step st {st with pc := .unext true, m := st.m + 1}
  | unextGo (st : St N) (f : Bool) : st.pc = .unext f → st.u ≠ Fin.last N →
      Step st {st with pc := .ustart f, u := st.u + 1}
  | unextEnd (st : St N) (f : Bool) : st.pc = .unext f → st.u = Fin.last N →
      Step st {st with pc := if f then .fend else .vend, u := st.u + 1}
  | vendGo (st : St N) : st.pc = .vend → st.m = st.c → (st.b = true → st.c2 ≠ Fin.last N) →
      st.v ≠ Fin.last N →
      Step st
        {st with pc := .vstart false, v := st.v + 1, c2 := (if st.b then st.c2 + 1 else st.c2)}
  | vendEnd (st : St N) : st.pc = .vend → st.m = st.c → (st.b = true → st.c2 ≠ Fin.last N) →
      st.v = Fin.last N →
      Step st {st with pc := .oend, v := st.v + 1, c2 := (if st.b then st.c2 + 1 else st.c2)}
  | oend (st : St N) : st.pc = .oend → st.k ≠ Fin.last N →
      Step st {st with pc := .head, c := st.c2, k := st.k + 1}
  | fend (st : St N) : st.pc = .fend → st.m = st.c → Step st {st with pc := .acc}

/-- The initial state: round `k = 0`, with `c = |R 0| = |{s}| = 1`. -/
def init : St N := ⟨.head, false, 0, 1, 0, 0, 0, 0, 0, 0⟩

/-! ## Part 2 – The sets being counted -/

open Classical in
/-- `R k`: the vertices reachable from `s` within `k` steps. -/
noncomputable def R (k : ℕ) : Finset (Fin (N + 1)) := Finset.univ.filter (fun z => Within E k s z)

open Classical in
/-- The vertices of `R k` below `u`. -/
noncomputable def Rlt (k : ℕ) (u : Fin (N + 1)) : Finset (Fin (N + 1)) :=
  (R E s k).filter (· < u)

open Classical in
/-- The vertices of `R k` up to `u`. -/
noncomputable def Rle (k : ℕ) (u : Fin (N + 1)) : Finset (Fin (N + 1)) :=
  (R E s k).filter (· ≤ u)

open Classical in
/-- The vertices `< u`. -/
noncomputable def below (u : Fin (N + 1)) : Finset (Fin (N + 1)) := Finset.univ.filter (· < u)

open Classical in
/-- The vertices `≤ u`. -/
noncomputable def upto (u : Fin (N + 1)) : Finset (Fin (N + 1)) := Finset.univ.filter (· ≤ u)

variable {E s}

theorem mem_R {k : ℕ} {z : Fin (N + 1)} : z ∈ R E s k ↔ Within E k s z := by simp [R]

theorem mem_Rlt {k : ℕ} {u z : Fin (N + 1)} : z ∈ Rlt E s k u ↔ Within E k s z ∧ z < u := by
  simp [Rlt, R]

theorem mem_below {u z : Fin (N + 1)} : z ∈ below u ↔ z < u := by simp [below]

theorem mem_upto {u z : Fin (N + 1)} : z ∈ upto u ↔ z ≤ u := by simp [upto]

/-- Adding one to a register that is not at its maximum. -/
theorem val_succ {i : Fin (N + 1)} (h : i ≠ Fin.last N) : (i + 1).val = i.val + 1 :=
  Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr h)

theorem lt_succ_iff {i z : Fin (N + 1)} (h : i ≠ Fin.last N) : z < i + 1 ↔ z ≤ i := by
  rw [Fin.lt_def, Fin.le_iff_val_le_val, val_succ h]; omega

theorem mem_Rle {k : ℕ} {u z : Fin (N + 1)} : z ∈ Rle E s k u ↔ Within E k s z ∧ z ≤ u := by
  simp [Rle, R]

theorem Rlt_zero (k : ℕ) : Rlt E s k 0 = ∅ := by
  ext z; simp [mem_Rlt]

theorem not_mem_Rlt_self (k : ℕ) (u : Fin (N + 1)) : u ∉ Rlt E s k u := by
  simp [mem_Rlt]

/-- If `u ∈ R k`, then `Rle k u` is `Rlt k u` plus `u`. -/
theorem Rle_of_within {k : ℕ} {u : Fin (N + 1)} (hw : Within E k s u) :
    Rle E s k u = insert u (Rlt E s k u) := by
  ext z
  simp only [Finset.mem_insert, mem_Rle, mem_Rlt]
  constructor
  · rintro ⟨hz, hle⟩
    rcases lt_or_eq_of_le hle with h | rfl
    · exact Or.inr ⟨hz, h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨hz, h⟩)
    · exact ⟨hw, le_rfl⟩
    · exact ⟨hz, h.le⟩

/-- If `u ∉ R k`, then `Rle k u = Rlt k u`. -/
theorem Rle_of_not_within {k : ℕ} {u : Fin (N + 1)} (hw : ¬ Within E k s u) :
    Rle E s k u = Rlt E s k u := by
  ext z
  simp only [mem_Rle, mem_Rlt]
  constructor
  · rintro ⟨hz, hle⟩
    rcases lt_or_eq_of_le hle with h | rfl
    · exact ⟨hz, h⟩
    · exact absurd hz hw
  · rintro ⟨hz, h⟩; exact ⟨hz, h.le⟩

/-- Below the last vertex, "up to `u`" is "below `u + 1`". -/
theorem Rle_eq_Rlt_succ (k : ℕ) {u : Fin (N + 1)} (hu : u ≠ Fin.last N) :
    Rle E s k u = Rlt E s k (u + 1) := by
  ext z; simp only [mem_Rle, mem_Rlt, lt_succ_iff hu]

/-- Up to the last vertex is everything. -/
theorem Rle_last (k : ℕ) : Rle E s k (Fin.last N) = R E s k := by
  ext z; simp [mem_Rle, mem_R, Fin.le_last]

theorem card_Rle_of_within {k : ℕ} {u : Fin (N + 1)} (hw : Within E k s u) :
    (Rle E s k u).card = (Rlt E s k u).card + 1 := by
  rw [Rle_of_within hw, Finset.card_insert_of_notMem (not_mem_Rlt_self k u)]

theorem Rle_subset_R (k : ℕ) (u : Fin (N + 1)) : Rle E s k u ⊆ R E s k :=
  Finset.filter_subset _ _

/-- The register update at the end of the `u`-loop: `c2 := c2 + [v ∈ R (k+1)]`. -/
theorem c2_val {K : ℕ} {v c2 : Fin (N + 1)} {b : Bool} (hb : b = true ↔ Within E K s v)
    (hc2 : c2.val = (Rlt E s K v).card) (hcl : b = true → c2 ≠ Fin.last N) :
    (if b then c2 + 1 else c2).val = (Rle E s K v).card := by
  cases hbb : b
  · have hw : ¬ Within E K s v := fun h => Bool.false_ne_true (hbb ▸ hb.mpr h)
    simp [Rle_of_not_within hw, hc2]
  · have hw : Within E K s v := hb.mp hbb
    simp [card_Rle_of_within hw, hc2, val_succ (hcl hbb)]

/-- No overflow: a count strictly below `|R K| ≤ N` is not the last value. -/
theorem ne_last_of_lt {K : ℕ} {c : Fin (N + 1)} (hbound : (R E s K).card ≤ N)
    (h : c.val < (R E s K).card) : c ≠ Fin.last N := by
  intro he; rw [he, Fin.val_last] at h; omega

/-- **One more step:** `v ∈ R (k+1)` iff some `z ∈ R k` is `v` or has an edge to `v`. -/
theorem within_succ_iff (k : ℕ) (v : Fin (N + 1)) :
    Within E (k + 1) s v ↔ ∃ z ∈ R E s k, z = v ∨ E z v := by
  rw [within_succ]
  constructor
  · rintro (h | ⟨w, hw, hE⟩)
    · exact ⟨v, mem_R.mpr h, Or.inl rfl⟩
    · exact ⟨w, mem_R.mpr hw, Or.inr hE⟩
  · rintro ⟨z, hz, rfl | hE⟩
    · exact Or.inl (mem_R.mp hz)
    · exact Or.inr ⟨z, mem_R.mp hz, hE⟩

/-- If the counted subset `C ⊆ R k` has the full size, it is all of `R k`. -/
theorem eq_R_of_card {k : ℕ} {C : Finset (Fin (N + 1))} (hC : C ⊆ R E s k)
    (hcard : (R E s k).card ≤ C.card) : C = R E s k :=
  Finset.eq_of_subset_of_card_le hC hcard

/-! ## Part 3 – Soundness: the invariant -/

variable (E s)

/-- What the outer loops know: `c = |R k|`; in the final phase `k` is the last round;
in a counting round `c2` counts `R (k+1)` below `v`. -/
def Outer (f : Bool) (st : St N) : Prop :=
  st.c.val = (R E s st.k).card ∧ (f = true → st.k = Fin.last N) ∧
    (f = false → st.c2.val = (Rlt E s (st.k.val + 1) st.v).card)

/-- What the `u`-loop knows: the proven vertices form a set `C ⊆ R k` inside `D`,
`m = |C|`, and `b` records whether some vertex of `C` leads to `v` (counting round),
or no vertex of `C` is accepting (final phase). -/
def UInv (f : Bool) (st : St N) (D : Finset (Fin (N + 1))) : Prop :=
  ∃ C ⊆ D, C ⊆ R E s st.k ∧ st.m.val = C.card ∧
    (f = true → ∀ z ∈ C, ¬ Acc z) ∧
    (f = false → (st.b = true ↔ ∃ z ∈ C, z = st.v ∨ E z st.v))

/-- The invariant, program counter by program counter. -/
def InvAt : PC → St N → Prop
  | .head, st => st.c.val = (R E s st.k).card
  | .vstart f, st => Outer E s f st
  | .ustart f, st => Outer E s f st ∧ UInv E s Acc f st (below st.u)
  | .path f, st => Outer E s f st ∧ UInv E s Acc f st (below st.u) ∧
      Within E st.j s st.x ∧ st.j ≤ st.k
  | .claimed f, st => Outer E s f st ∧ UInv E s Acc f st (below st.u) ∧ st.u ∈ R E s st.k
  | .unext f, st => Outer E s f st ∧ UInv E s Acc f st (upto st.u)
  | .vend, st => Outer E s false st ∧ UInv E s Acc false st Finset.univ
  | .oend, st => st.c2.val = (R E s (st.k.val + 1)).card
  | .fend, st => Outer E s true st ∧ UInv E s Acc true st Finset.univ
  | .acc, _ => ∀ z, Within E N s z → ¬ Acc z

/-- The invariant. -/
def Inv (st : St N) : Prop := InvAt E s Acc st.pc st

variable {E s Acc}

/-- In the `u`-loop with a full count, the proven set is all of `R k`. -/
theorem uinv_full {f : Bool} {st : St N} (ho : Outer E s f st)
    (hu : UInv E s Acc f st Finset.univ) (hmc : st.m = st.c) :
    (f = true → ∀ z ∈ R E s st.k, ¬ Acc z) ∧
      (f = false → (st.b = true ↔ Within E (st.k.val + 1) s st.v)) := by
  obtain ⟨C, -, hCR, hm, hA, hB⟩ := hu
  have hC : C = R E s st.k := eq_R_of_card hCR (by rw [← ho.1, ← hm, hmc])
  subst hC
  exact ⟨hA, fun hf => (hB hf).trans (within_succ_iff _ _).symm⟩

/-- **The invariant is preserved by every step.** -/
theorem inv_step {st st' : St N} (hinv : Inv E s Acc st) (h : Step E s Acc st st') :
    Inv E s Acc st' := by
  cases h with
  | headLast hpc hk =>
    simp only [Inv, hpc, InvAt] at hinv
    exact ⟨hinv, fun _ => hk, fun h => absurd h (by simp)⟩
  | headGo hpc hk =>
    simp only [Inv, hpc, InvAt] at hinv
    refine ⟨hinv, fun h => absurd h (by simp), fun _ => ?_⟩
    simp [Rlt_zero]
  | vstart f hpc =>
    simp only [Inv, hpc, InvAt] at hinv
    refine ⟨hinv, ∅, by simp, by simp, by simp, by simp, by simp⟩
  | skip f hpc =>
    simp only [Inv, hpc, InvAt] at hinv
    obtain ⟨ho, C, hCD, hCR, hm, hA, hB⟩ := hinv
    refine ⟨ho, C, fun z hz => ?_, hCR, hm, hA, hB⟩
    exact mem_upto.mpr (mem_below.mp (hCD hz)).le
  | claim f hpc =>
    simp only [Inv, hpc, InvAt] at hinv
    exact ⟨hinv.1, hinv.2, rfl, Fin.zero_le _⟩
  | stop f hpc hxu =>
    simp only [Inv, hpc, InvAt] at hinv
    obtain ⟨ho, hu, hw, hjk⟩ := hinv
    refine ⟨ho, hu, mem_R.mpr ?_⟩
    rw [← hxu]
    exact hw.mono hjk
  | step f x' hpc hjk hjl hE =>
    simp only [Inv, hpc, InvAt] at hinv
    obtain ⟨ho, hu, hw, hle⟩ := hinv
    simp only [Inv, InvAt, hpc]
    refine ⟨ho, hu, ?_, ?_⟩
    · rw [val_succ hjl]
      exact Or.inr ⟨st.x, hw, hE⟩
    · rw [Fin.le_iff_val_le_val, val_succ hjl]
      have : st.j.val ≠ st.k.val := fun h => hjk (Fin.ext h)
      rw [Fin.le_iff_val_le_val] at hle
      omega
  | claimedF b' hpc hml hb' =>
    simp only [Inv, hpc, InvAt] at hinv
    obtain ⟨ho, ⟨C, hCD, hCR, hm, -, hB⟩, huR⟩ := hinv
    have hnot : st.u ∉ C := fun h => lt_irrefl _ (mem_below.mp (hCD h))
    refine ⟨ho, insert st.u C, ?_, ?_, ?_, fun h => absurd h (by simp), fun _ => ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact mem_upto.mpr le_rfl
      · exact mem_upto.mpr (mem_below.mp (hCD hz)).le
    · exact Finset.insert_subset huR hCR
    · change (st.m + 1).val = _
      rw [val_succ hml, Finset.card_insert_of_notMem hnot, hm]
    · change b' = true ↔ _
      rw [hb', hB rfl]
      simp only [Finset.mem_insert, exists_eq_or_imp]
      exact or_comm
  | claimedT hpc hml hacc =>
    simp only [Inv, hpc, InvAt] at hinv
    obtain ⟨ho, ⟨C, hCD, hCR, hm, hA, -⟩, huR⟩ := hinv
    have hnot : st.u ∉ C := fun h => lt_irrefl _ (mem_below.mp (hCD h))
    refine ⟨ho, insert st.u C, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h (by simp)⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact mem_upto.mpr le_rfl
      · exact mem_upto.mpr (mem_below.mp (hCD hz)).le
    · exact Finset.insert_subset huR hCR
    · change (st.m + 1).val = _
      rw [val_succ hml, Finset.card_insert_of_notMem hnot, hm]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hacc
      · exact hA rfl z hz
  | unextGo f hpc hul =>
    simp only [Inv, hpc, InvAt] at hinv
    obtain ⟨ho, C, hCD, hCR, hm, hA, hB⟩ := hinv
    refine ⟨ho, C, fun z hz => ?_, hCR, hm, hA, hB⟩
    exact mem_below.mpr ((lt_succ_iff hul).mpr (mem_upto.mp (hCD hz)))
  | unextEnd f hpc hul =>
    simp only [Inv, hpc, InvAt] at hinv
    obtain ⟨ho, C, hCD, hCR, hm, hA, hB⟩ := hinv
    cases f
    · exact ⟨ho, C, Finset.subset_univ _, hCR, hm, hA, hB⟩
    · exact ⟨ho, C, Finset.subset_univ _, hCR, hm, hA, hB⟩
  | vendGo hpc hmc hcl hvl =>
    simp only [Inv, hpc, InvAt] at hinv
    obtain ⟨ho, hu⟩ := hinv
    have hb := (uinv_full ho hu hmc).2 rfl
    refine ⟨ho.1, fun h => absurd h (by simp), fun _ => ?_⟩
    change (if st.b then st.c2 + 1 else st.c2).val = (Rlt E s (st.k.val + 1) (st.v + 1)).card
    rw [c2_val hb (ho.2.2 rfl) hcl, Rle_eq_Rlt_succ _ hvl]
  | vendEnd hpc hmc hcl hvl =>
    simp only [Inv, hpc, InvAt] at hinv
    obtain ⟨ho, hu⟩ := hinv
    have hb := (uinv_full ho hu hmc).2 rfl
    change (if st.b then st.c2 + 1 else st.c2).val = (R E s (st.k.val + 1)).card
    rw [c2_val hb (ho.2.2 rfl) hcl, hvl, Rle_last]
  | oend hpc hkl =>
    simp only [Inv, hpc, InvAt] at hinv
    change st.c2.val = (R E s (st.k + 1).val).card
    rw [val_succ hkl]
    exact hinv
  | fend hpc hmc =>
    simp only [Inv, hpc, InvAt] at hinv
    obtain ⟨ho, hu⟩ := hinv
    have hA := (uinv_full ho hu hmc).1 rfl
    intro z hz
    have hk : st.k.val = N := by rw [ho.2.1 rfl]; simp
    exact hA z (mem_R.mpr (by rw [hk]; exact hz))

/-! ## Part 4 – Completeness: building the accepting run -/

variable (E s Acc) in
/-- Runs of the machine. -/
abbrev Reach := Relation.ReflTransGen (Step E s Acc)

/-- **Proving `u ∈ R k` by walking a path.** If `u` is reachable from the current
vertex `x` in `d` steps and `j + d ≤ k`, the walk reaches `claimed`. -/
theorem path_run (f : Bool) : ∀ (d : ℕ) (st : St N), st.pc = .path f →
    Within E d st.x st.u → st.j.val + d ≤ st.k.val →
    ∃ x' j', Reach E s Acc st {st with pc := .claimed f, x := x', j := j'} := by
  intro d
  induction d with
  | zero =>
    intro st hpc hw _
    exact ⟨st.x, st.j, .single (Step.stop st f hpc hw)⟩
  | succ d ih =>
    intro st hpc hw hjk
    rw [show d + 1 = 1 + d by omega] at hw
    obtain ⟨y, h1, h2⟩ := (within_add (a := 1) (b := d)).mp hw
    rcases within_one.mp h1 with rfl | hE
    · exact ih st hpc h2 (by omega)
    · have hjne : st.j ≠ st.k := by
        intro h; rw [h] at hjk; omega
      have hjl : st.j ≠ Fin.last N := by
        intro h; have := st.k.isLt; rw [h, Fin.val_last] at hjk; omega
      obtain ⟨x', j', hr⟩ := ih {st with x := y, j := st.j + 1} hpc h2
        (by change (st.j + 1).val + d ≤ st.k.val; rw [val_succ hjl]; omega)
      exact ⟨x', j', .head (Step.step st f y hpc hjne hjl hE) hr⟩

/-- **One iteration of the `u`-loop:** guess correctly whether `u ∈ R k`. -/
theorem process_run (f : Bool) (st : St N) (hpc : st.pc = .ustart f)
    (hm : st.m.val = (Rlt E s st.k st.u).card)
    (hb : f = false → (st.b = true ↔ ∃ z ∈ Rlt E s st.k st.u, z = st.v ∨ E z st.v))
    (hacc : f = true → ∀ z ∈ R E s st.k, ¬ Acc z) (hbound : (R E s st.k).card ≤ N) :
    ∃ m' b' x' j',
      Reach E s Acc st {st with pc := .unext f, m := m', b := b', x := x', j := j'} ∧
      m'.val = (Rle E s st.k st.u).card ∧
      (f = false → (b' = true ↔ ∃ z ∈ Rle E s st.k st.u, z = st.v ∨ E z st.v)) := by
  by_cases hw : Within E st.k s st.u
  · -- `u ∈ R k`: claim it and prove it with a path
    have hcard := card_Rle_of_within hw
    have hml : st.m ≠ Fin.last N := ne_last_of_lt hbound (by
      have := Finset.card_le_card (Rle_subset_R (E := E) (s := s) st.k st.u); omega)
    obtain ⟨x', j', hr⟩ := path_run (Acc := Acc) f st.k {st with pc := .path f, x := s, j := 0}
      rfl hw (by simp)
    have h1 := (Relation.ReflTransGen.single (Step.claim st f hpc)).trans hr
    rw [Rle_of_within hw]
    cases f
    · classical
      refine ⟨st.m + 1, decide (st.b = true ∨ st.u = st.v ∨ E st.u st.v), x', j',
        h1.tail (Step.claimedF _ _ rfl hml (by simp)), ?_, fun _ => ?_⟩
      · rw [val_succ hml, hm, Finset.card_insert_of_notMem (not_mem_Rlt_self _ _)]
      · rw [decide_eq_true_iff, hb rfl]
        simp only [Finset.mem_insert, exists_eq_or_imp]
        exact or_comm
    · refine ⟨st.m + 1, st.b, x', j',
        h1.tail (Step.claimedT _ rfl hml (hacc rfl _ (mem_R.mpr hw))), ?_,
        fun h => absurd h (by simp)⟩
      rw [val_succ hml, hm, Finset.card_insert_of_notMem (not_mem_Rlt_self _ _)]
  · -- `u ∉ R k`: skip it
    rw [Rle_of_not_within hw]
    exact ⟨st.m, st.b, st.x, st.j, .single (Step.skip st f hpc), hm, hb⟩

/-- **The whole `u`-loop**, from the current `u` to the last vertex. -/
theorem uloop_run (f : Bool) (hbound : ∀ k, (R E s k).card ≤ N) :
    ∀ (r : ℕ) (st : St N), st.pc = .ustart f → st.u.val + r = N →
    (f = true → ∀ z ∈ R E s st.k, ¬ Acc z) →
    st.m.val = (Rlt E s st.k st.u).card →
    (f = false → (st.b = true ↔ ∃ z ∈ Rlt E s st.k st.u, z = st.v ∨ E z st.v)) →
    ∃ m' b' u' x' j', Reach E s Acc st
        {st with pc := if f then .fend else .vend, m := m', b := b', u := u', x := x', j := j'} ∧
      m'.val = (R E s st.k).card ∧
      (f = false → (b' = true ↔ Within E (st.k.val + 1) s st.v)) := by
  intro r
  induction r with
  | zero =>
    intro st hpc hr hacc hm hb
    have hul : st.u = Fin.last N := Fin.ext (by simp; omega)
    obtain ⟨m1, b1, x1, j1, hr1, hm1, hb1⟩ := process_run f st hpc hm hb hacc (hbound _)
    rw [hul, Rle_last] at hm1 hb1
    refine ⟨m1, b1, st.u + 1, x1, j1, hr1.tail (Step.unextEnd _ f rfl hul), hm1, fun hf => ?_⟩
    rw [hb1 hf, within_succ_iff]
  | succ r ih =>
    intro st hpc hr hacc hm hb
    have hul : st.u ≠ Fin.last N := by
      intro h; rw [h, Fin.val_last] at hr; omega
    obtain ⟨m1, b1, x1, j1, hr1, hm1, hb1⟩ := process_run f st hpc hm hb hacc (hbound _)
    rw [Rle_eq_Rlt_succ _ hul] at hm1 hb1
    obtain ⟨m', b', u', x', j', hr2, hm', hb'⟩ :=
      ih {st with pc := .ustart f, m := m1, b := b1, x := x1, j := j1, u := st.u + 1} rfl
        (by change (st.u + 1).val + r = N; rw [val_succ hul]; omega) hacc hm1 hb1
    exact ⟨m', b', u', x', j', hr1.trans (.head (Step.unextGo _ f rfl hul) hr2), hm', hb'⟩

/-- **The whole `v`-loop** of a counting round: it computes `c2 = |R (k+1)|`. -/
theorem vloop_run (hbound : ∀ k, (R E s k).card ≤ N) :
    ∀ (r : ℕ) (st : St N), st.pc = .vstart false → st.v.val + r = N →
    st.c.val = (R E s st.k).card → st.c2.val = (Rlt E s (st.k.val + 1) st.v).card →
    ∃ st', Reach E s Acc st st' ∧ st'.pc = .oend ∧ st'.k = st.k ∧
      st'.c2.val = (R E s (st.k.val + 1)).card := by
  intro r
  induction r with
  | zero =>
    intro st hpc hr hc hc2
    have hvl : st.v = Fin.last N := Fin.ext (by simp; omega)
    obtain ⟨m', b', u', x', j', hr1, hm', hb'⟩ := uloop_run (Acc := Acc) false hbound N
      {st with pc := .ustart false, m := 0, u := 0, b := false} rfl (by simp)
      (fun h => absurd h (by simp)) (by simp [Rlt_zero]) (fun _ => by simp [Rlt_zero])
    dsimp only at hm' hb'
    have hb := hb' rfl
    have hcl : b' = true → st.c2 ≠ Fin.last N := by
      intro hbb
      have h1 := card_Rle_of_within (hb.mp hbb)
      have h2 := Finset.card_le_card (Rle_subset_R (E := E) (s := s) (st.k.val + 1) st.v)
      have hlt : st.c2.val < (R E s (st.k.val + 1)).card := by omega
      exact ne_last_of_lt (hbound (st.k.val + 1)) hlt
    let st2 : St N := {st with pc := .vend, m := m', b := b', u := u', x := x', j := j'}
    have hr1' : Reach E s Acc {st with pc := .ustart false, m := 0, u := 0, b := false} st2 := hr1
    refine ⟨_, ((Relation.ReflTransGen.single (Step.vstart st false hpc)).trans hr1').tail
      (Step.vendEnd st2 rfl (Fin.ext (hm'.trans hc.symm)) hcl hvl), rfl, rfl, ?_⟩
    change (if b' then st.c2 + 1 else st.c2).val = _
    rw [c2_val hb hc2 hcl, hvl, Rle_last]
  | succ r ih =>
    intro st hpc hr hc hc2
    have hvl : st.v ≠ Fin.last N := by
      intro h; rw [h, Fin.val_last] at hr; omega
    obtain ⟨m', b', u', x', j', hr1, hm', hb'⟩ := uloop_run (Acc := Acc) false hbound N
      {st with pc := .ustart false, m := 0, u := 0, b := false} rfl (by simp)
      (fun h => absurd h (by simp)) (by simp [Rlt_zero]) (fun _ => by simp [Rlt_zero])
    dsimp only at hm' hb'
    have hb := hb' rfl
    have hcl : b' = true → st.c2 ≠ Fin.last N := by
      intro hbb
      have h1 := card_Rle_of_within (hb.mp hbb)
      have h2 := Finset.card_le_card (Rle_subset_R (E := E) (s := s) (st.k.val + 1) st.v)
      have hlt : st.c2.val < (R E s (st.k.val + 1)).card := by omega
      exact ne_last_of_lt (hbound (st.k.val + 1)) hlt
    let st2 : St N := {st with pc := .vend, m := m', b := b', u := u', x := x', j := j'}
    have hr1' : Reach E s Acc {st with pc := .ustart false, m := 0, u := 0, b := false} st2 := hr1
    have hstep := Step.vendGo (E := E) (s := s) (Acc := Acc) st2 rfl
      (Fin.ext (hm'.trans hc.symm)) hcl hvl
    obtain ⟨st', hr2, hpc', hk', hc2'⟩ := ih
      {st2 with pc := .vstart false, v := st2.v + 1, c2 := (if st2.b then st2.c2 + 1 else st2.c2)}
      rfl
      (by change (st.v + 1).val + r = N; rw [val_succ hvl]; omega) hc
      (by
        change (if b' then st.c2 + 1 else st.c2).val = _
        rw [c2_val hb hc2 hcl, Rle_eq_Rlt_succ _ hvl])
    exact ⟨st', (((Relation.ReflTransGen.single (Step.vstart st false hpc)).trans hr1').tail
      hstep).trans hr2, hpc', hk', hc2'⟩

/-- **The outer loop:** from round `k` (knowing `c = |R k|`) to acceptance. -/
theorem outer_run (hacc : ∀ z, Relation.ReflTransGen E s z → ¬ Acc z)
    (hbound : ∀ k, (R E s k).card ≤ N) :
    ∀ (r : ℕ) (st : St N), st.pc = .head → st.k.val + r = N → st.c.val = (R E s st.k).card →
    ∃ st', Reach E s Acc st st' ∧ st'.pc = .acc := by
  intro r
  induction r with
  | zero =>
    intro st hpc hr hc
    have hkl : st.k = Fin.last N := Fin.ext (by simp; omega)
    obtain ⟨m', b', u', x', j', hr1, hm', -⟩ := uloop_run (Acc := Acc) true hbound N
      {st with pc := .ustart true, c2 := 0, v := 0, m := 0, u := 0, b := false} rfl (by simp)
      (fun _ z hz => hacc z (Within.reflTransGen (mem_R.mp hz))) (by simp [Rlt_zero])
      (fun h => absurd h (by simp))
    dsimp only at hm'
    refine ⟨_, (((Relation.ReflTransGen.single (Step.headLast st hpc hkl)).tail
      (Step.vstart _ true rfl)).trans hr1).tail (Step.fend _ rfl (Fin.ext (hm'.trans hc.symm))),
      rfl⟩
  | succ r ih =>
    intro st hpc hr hc
    have hkl : st.k ≠ Fin.last N := by
      intro h; rw [h, Fin.val_last] at hr; omega
    obtain ⟨st2, hr2, hpc2, hk2, hc2⟩ := vloop_run (Acc := Acc) hbound N
      {st with pc := .vstart false, c2 := 0, v := 0} rfl (by simp) hc (by simp [Rlt_zero])
    dsimp only at hk2 hc2
    have hkl2 : st2.k ≠ Fin.last N := by rw [hk2]; exact hkl
    obtain ⟨st', hr3, hacc'⟩ := ih {st2 with pc := .head, c := st2.c2, k := st2.k + 1} rfl
      (by change (st2.k + 1).val + r = N; rw [val_succ hkl2, hk2]; omega)
      (by change st2.c2.val = (R E s (st2.k + 1).val).card; rw [val_succ hkl2, hk2]; exact hc2)
    exact ⟨st', (((Relation.ReflTransGen.single (Step.headGo st hpc hkl)).trans hr2).tail
      (Step.oend _ hpc2 hkl2)).trans hr3, hacc'⟩

/-! ## Part 5 – The main theorem -/

theorem R_zero : R E s 0 = {s} := by
  ext z; simp [mem_R, eq_comm]

/-- The invariant holds along every run from `init`. -/
theorem inv_reach (hN : 1 ≤ N) {st : St N} (h : Reach E s Acc init st) : Inv E s Acc st := by
  induction h with
  | refl =>
    change (1 : Fin (N + 1)).val = (R E s (0 : Fin (N + 1)).val).card
    rw [Fin.val_zero, R_zero, Finset.card_singleton, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  | tail _ hs ih => exact inv_step ih hs

/-- **Inductive counting is correct.** Assume some vertex is unreachable (so the
counters never overflow). Then the machine can reach its accepting state **iff** no
reachable vertex is accepting. -/
theorem accept_iff (hz : ∃ z, ¬ Relation.ReflTransGen E s z) :
    (∃ st, Reach E s Acc init st ∧ st.pc = .acc) ↔
      ∀ z, Relation.ReflTransGen E s z → ¬ Acc z := by
  obtain ⟨z0, hz0⟩ := hz
  have hN : 1 ≤ N := by
    have : z0 ≠ s := fun h => hz0 (h ▸ .refl)
    have := Fin.ext_iff.not.mp this
    omega
  constructor
  · rintro ⟨st, hr, hpc⟩ z hz
    have hinv := inv_reach hN hr
    simp only [Inv, hpc, InvAt] at hinv
    obtain ⟨k, hk⟩ := exists_within_of_reflTransGen hz
    have := within_card_pred hk
    simp only [Fintype.card_fin, Nat.add_sub_cancel] at this
    exact hinv z this
  · intro hacc
    have hbound : ∀ k, (R E s k).card ≤ N := by
      intro k
      have hsub : R E s k ⊆ Finset.univ.erase z0 := by
        intro z hz
        refine Finset.mem_erase.mpr ⟨fun h => hz0 ?_, Finset.mem_univ _⟩
        rw [← h]; exact Within.reflTransGen (mem_R.mp hz)
      have := Finset.card_le_card hsub
      simpa using this
    exact outer_run hacc hbound N init rfl (by simp [init]) (by
      change (1 : Fin (N + 1)).val = (R E s (0 : Fin (N + 1)).val).card
      rw [Fin.val_zero, R_zero, Finset.card_singleton, Fin.val_one', Nat.mod_eq_of_lt (by omega)])

end Automata.Counting
