/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.TwoWay.Crossing

/-!
# A3: one-limited LBAs (Wagner–Wechsung)

A **one-limited** LBA may rewrite a cell only the first time it works on it. Formally
(`OneLimited M F`), some tape symbols are **fresh** (the set `F`):

* reading a fresh symbol, every move writes a non-fresh one;
* reading a non-fresh symbol, every move writes it back unchanged;
* the left endmarker is not fresh.

So a cell is rewritten at most once, on its first visit, and is read-only from then on.
Read-only machines are the case `F = ∅` (`readOnly_oneLimited`). Unlike crossing-bounded
machines, a one-limited machine may cross a boundary any number of times. Unlike read-only
machines, it writes.

**Theorem (Wagner–Wechsung 1986).** One-limited NLBAs accept only regular languages
(`ol_regular`). Hence for them, too, determinism = nondeterminism (`olcsl_eq_oldcsl`,
`olcsl_eq_regular`).

## The proof

Cut `⊢ u v ⊣` after `u`.

* **Phase 1**, until the head first crosses the cut, happens inside `⊢ u` (`P1`). When it
  first crosses, the head has been on every left cell, so every left cell is non-fresh
  (`p1_exit_old`). From then on the left part is a **frozen read-only tape** `x`.
* **Phase 2**: on the right part the machine runs freely and writes (`RW`). Each visit to the
  left part is a read-only excursion on `x`. Shepherdson's summary of `x` (`summ` of the
  machine `frozenM M`, run on the frozen content) tells where such an excursion can come
  back.

So the summary of `u` is: can phase 1 accept on its own, and which pairs
(exit state, Shepherdson summary of the frozen tape) can it produce (`osumm`). That is finite
data, and acceptance depends only on it and `v` (`o_split`).
-/

namespace Automata.TwoWay

open Automata.LBA

variable {α Γ σ : Type}

/-- **One-limited**: fresh symbols are rewritten to non-fresh ones on the first move, and
non-fresh symbols are never changed. -/
structure OneLimited (M : NLBA α Γ σ) (F : Set Γ) : Prop where
  lmark_old : M.lmark ∉ F
  fresh : ∀ q g x, x ∈ M.step q g → g ∈ F → x.2.1 ∉ F
  old : ∀ q g x, x ∈ M.step q g → g ∉ F → x.2.1 = g

variable {M : NLBA α Γ σ} {F : Set Γ}

/-- Every move writes a non-fresh symbol. -/
theorem OneLimited.write_old (h : OneLimited M F) {q : σ} {g : Γ} {x : σ × Γ × Dir}
    (hx : x ∈ M.step q g) : x.2.1 ∉ F := by
  by_cases hg : g ∈ F
  · exact h.fresh q g x hx hg
  · rw [h.old q g x hx hg]
    exact hg

/-- Read-only machines are one-limited (nothing is fresh). -/
theorem readOnly_oneLimited (h : ReadOnly M) : OneLimited M ∅ :=
  ⟨fun h => h, fun _ _ _ _ hg => False.elim hg, fun q g x hx _ => h q g x hx⟩

/-! ## From runs of `M` to runs over `ℕ` -/

/-- Extend a `Fin` tape to `ℕ` (by `⊣`). -/
def ext (M : NLBA α Γ σ) {n : ℕ} (t : Fin (n + 2) → Γ) : ℕ → Γ :=
  fun j => if h : j < n + 2 then t ⟨j, h⟩ else M.rmark

theorem ext_update {n : ℕ} (t : Fin (n + 2) → Γ) (i : Fin (n + 2)) (g : Γ) :
    ext M (Function.update t i g) = Function.update (ext M t) i g := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [ext]
  · rw [Function.update_of_ne hj]
    unfold ext
    split_ifs with h
    · exact Function.update_of_ne (fun e => hj (by rw [← e])) _ _
    · rfl

theorem tsys_of_accepts {w : List α} (h : w ∈ M.accepts) :
    ∃ c, Relation.ReflTransGen (TStep M w) (M.start, 0, cell M w) c ∧ c.1 ∈ M.accept := by
  obtain ⟨c, hc, hacc⟩ := h
  have key : ∀ c, Relation.ReflTransGen M.Next (M.init w) c →
      Relation.ReflTransGen (TStep M w) (M.start, 0, cell M w) (c.1, c.2.1, ext M c.2.2) := by
    intro c hc
    induction hc with
    | refl =>
      have : ext M (M.initTape w) = cell M w := by
        funext j
        unfold ext
        split_ifs with hj
        · exact initTape_eq M w ⟨j, hj⟩
        · have h0 : j ≠ 0 := by omega
          simp only [cell, h0, ↓reduceIte]
          rw [List.getElem?_eq_none (by omega)]
          rfl
      simp only [NLBA.init, Fin.val_zero, this]
      exact .refl
    | @tail b c _ hn ih =>
      obtain ⟨q', g', d, hs, rfl⟩ := hn
      refine ih.tail ⟨g', d, ?_, move_val _ _, ext_update _ _ _⟩
      simp only [ext, b.2.1.isLt, ↓reduceDIte, Fin.eta]
      exact hs
  exact ⟨_, key c hc, hacc⟩

/-! ## Phase 1 and the frozen tape -/

/-- Phase-1 steps: inside `⊢ u`, writing. -/
def P1 (M : NLBA α Γ σ) (u : List α) (a b : TC Γ σ) : Prop :=
  a.2.1 ≤ u.length ∧ b.2.1 ≤ u.length ∧
    ∃ g' d, (b.1, g', d) ∈ M.step a.1 (a.2.2 a.2.1) ∧ b.2.1 = pmv (u.length + 1) a.2.1 d ∧
      b.2.2 = Function.update a.2.2 a.2.1 g'

/-- The first crossing: leave `⊢ u` in state `q`, leaving the left tape `x` behind. -/
def P1Exit (M : NLBA α Γ σ) (u : List α) (a : TC Γ σ) (q : σ) (x : ℕ → Γ) : Prop :=
  a.2.1 = u.length ∧ ∃ g', (q, g', Dir.right) ∈ M.step a.1 (a.2.2 u.length) ∧
    x = Function.update a.2.2 u.length g'

/-- The same machine, reading its tape symbols directly as input. -/
def frozenM (M : NLBA α Γ σ) : NLBA Γ Γ σ :=
  ⟨id, M.lmark, M.rmark, M.step, M.start, M.accept⟩

/-- The frozen left tape as a word. -/
def frz (u : List α) (x : ℕ → Γ) : List Γ := (List.range u.length).map fun j => x (j + 1)

theorem frz_length (u : List α) (x : ℕ → Γ) : (frz u x).length = u.length := by
  simp [frz]

theorem frz_cell {u : List α} {x : ℕ → Γ} (h0 : x 0 = M.lmark) {i : ℕ}
    (hi : i ≤ u.length) :
    cell (frozenM M) (frz u x) i = x i := by
  rcases i with _ | j
  · simp [cell, frozenM, h0]
  · simp [cell, frz, frozenM, List.getElem?_range (show j < u.length by omega)]

/-- Phase 1 keeps `⊢` and leaves non-fresh symbols behind it. -/
theorem p1_inv (hOL : OneLimited M F) {u : List α} {c : TC Γ σ}
    (h : Relation.ReflTransGen (P1 M u) (M.start, 0, cell M u) c) :
    c.2.2 0 = M.lmark ∧ ∃ m, c.2.1 ≤ m ∧ m ≤ u.length ∧ ∀ j < m, c.2.2 j ∉ F := by
  induction h with
  | refl => exact ⟨by simp [cell], 0, le_rfl, Nat.zero_le _, fun j hj => absurd hj (by omega)⟩
  | @tail b c _ hs ih =>
    obtain ⟨hl0, m, hm, hmu, hold⟩ := ih
    obtain ⟨hb, hc, g', d, hst, hp, ht⟩ := hs
    have hw : g' ∉ F := hOL.write_old hst
    refine ⟨?_, max m c.2.1, le_max_right _ _, max_le hmu hc, fun j hj => ?_⟩
    · rw [ht]
      by_cases h0 : b.2.1 = 0
      · have hg : g' = b.2.2 b.2.1 :=
          hOL.old _ _ _ hst (by rw [h0, hl0]; exact hOL.lmark_old)
        rw [hg, h0, Function.update_self, hl0]
      · rw [Function.update_of_ne (fun e => h0 e.symm)]
        exact hl0
    · rw [ht]
      by_cases hji : j = b.2.1
      · subst hji
        rw [Function.update_self]
        exact hw
      · rw [Function.update_of_ne hji]
        apply hold
        have : c.2.1 ≤ b.2.1 + 1 := by
          rw [hp]
          cases d <;> simp only [pmv] <;> omega
        omega

/-- **At the first crossing, the whole left part is non-fresh.** -/
theorem p1_exit_old (hOL : OneLimited M F) {u : List α} {c : TC Γ σ} {q : σ} {x : ℕ → Γ}
    (h : Relation.ReflTransGen (P1 M u) (M.start, 0, cell M u) c) (he : P1Exit M u c q x) :
    x 0 = M.lmark ∧ ∀ j ≤ u.length, x j ∉ F := by
  obtain ⟨hl0, m, hm, hmu, hold⟩ := p1_inv hOL h
  obtain ⟨hi, g', hst, rfl⟩ := he
  have hw : g' ∉ F := hOL.write_old hst
  refine ⟨?_, fun j hj => ?_⟩
  · by_cases h0 : u.length = 0
    · have hg : g' = c.2.2 u.length :=
        hOL.old _ _ _ hst (by rw [h0, hl0]; exact hOL.lmark_old)
      rw [hg, h0, Function.update_self, hl0]
    · rw [Function.update_of_ne (fun e => h0 e.symm)]
      exact hl0
  · by_cases hj' : j = u.length
    · subst hj'
      rw [Function.update_self]
      exact hw
    · rw [Function.update_of_ne hj']
      exact hold j (by omega)

/-! ## Summaries -/

/-- Phase-2 steps on the right part: ordinary steps (writing), or a read-only excursion to
the frozen left part, read off the Shepherdson summary `S`. -/
def RW (M : NLBA α Γ σ) (S : Summ σ) (v : List α) (a b : TC Γ σ) : Prop :=
  (∃ g' d, (b.1, g', d) ∈ M.step a.1 (a.2.2 a.2.1) ∧ ¬ (a.2.1 = 0 ∧ d = .left) ∧
      b.2.1 = pmv v.length a.2.1 d ∧ b.2.2 = Function.update a.2.2 a.2.1 g') ∨
    (a.2.1 = 0 ∧ b.2.1 = 0 ∧ ∃ g' p, (p, g', Dir.left) ∈ M.step a.1 (a.2.2 0) ∧
      (p, b.1) ∈ S.1 ∧ b.2.2 = Function.update a.2.2 0 g')

/-- Summaries of one-limited prefixes. -/
abbrev OSumm (σ : Type) : Type := Prop × Set (σ × Summ σ)

/-- **The summary of `⊢ u`**: can phase 1 accept by itself, and which (exit state, frozen
summary) pairs can it produce. -/
def osumm (M : NLBA α Γ σ) (u : List α) : OSumm σ :=
  (∃ c, Relation.ReflTransGen (P1 M u) (M.start, 0, cell M u) c ∧ c.1 ∈ M.accept,
    {y | ∃ c x, Relation.ReflTransGen (P1 M u) (M.start, 0, cell M u) c ∧ P1Exit M u c y.1 x ∧
      y.2 = summ (frozenM M) (frz u x)})

/-- **Acceptance from the summary and the right part.** -/
def OAcc (M : NLBA α Γ σ) (s : OSumm σ) (v : List α) : Prop :=
  s.1 ∨ ∃ y ∈ s.2, ∃ b, Relation.ReflTransGen (RW M y.2 v) (y.1, 0, rcell M v) b ∧
    (b.1 ∈ M.accept ∨
      (b.2.1 = 0 ∧ ∃ g' p, (p, g', Dir.left) ∈ M.step b.1 (b.2.2 0) ∧ p ∈ y.2.2.2.1))

/-! ## Soundness -/

section Sound

variable {u v : List α}

theorem p1_lift_run (tr : ℕ → Γ) {a b : TC Γ σ}
    (h : Relation.ReflTransGen (P1 M u) a b) :
    Relation.ReflTransGen (TStep M (u ++ v)) (a.1, a.2.1, merge u a.2.2 tr)
      (b.1, b.2.1, merge u b.2.2 tr) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hs ih =>
    obtain ⟨ha, hb, g', d, hst, hp, ht⟩ := hs
    refine ih.tail ⟨g', d, ?_, ?_, ?_⟩
    · dsimp only
      rw [merge_le ha]
      exact hst
    · dsimp only
      rw [hp]
      exact pmv_lim d (by omega) (by rw [List.length_append]; omega)
    · dsimp only
      rw [ht]
      exact merge_upd_l ha g'

theorem exit_lift (tr : ℕ → Γ) {c : TC Γ σ} {q : σ} {x : ℕ → Γ}
    (h : P1Exit M u c q x) :
    TStep M (u ++ v) (c.1, c.2.1, merge u c.2.2 tr) (q, u.length + 1 + 0, merge u x tr) := by
  obtain ⟨hi, g', hst, rfl⟩ := h
  refine ⟨g', .right, ?_, ?_, ?_⟩
  · dsimp only
    rw [hi, merge_le le_rfl]
    exact hst
  · dsimp only
    rw [hi]
    simp only [pmv, List.length_append]
    omega
  · dsimp only
    rw [hi]
    exact merge_upd_l le_rfl g'

theorem frozen_lift_run (hOL : OneLimited M F) {x : ℕ → Γ} (h0 : x 0 = M.lmark)
    (hold : ∀ j ≤ u.length, x j ∉ F) (tr : ℕ → Γ) {a b : σ × ℕ}
    (h : Relation.ReflTransGen (LStep (frozenM M) (frz u x)) a b) :
    Relation.ReflTransGen (TStep M (u ++ v)) (a.1, a.2, merge u x tr)
      (b.1, b.2, merge u x tr) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hs ih =>
    obtain ⟨hb, hc, g', d, hst, hp⟩ := hs
    rw [frz_length] at hb hc hp
    rw [frz_cell h0 hb] at hst
    have hg : g' = x b.2 := hOL.old _ _ _ hst (hold _ hb)
    refine ih.tail ⟨g', d, ?_, ?_, ?_⟩
    · dsimp only
      rw [merge_le hb]
      exact hst
    · dsimp only
      rw [hp]
      exact pmv_lim d (by omega) (by rw [List.length_append]; omega)
    · dsimp only
      rw [hg, ← merge_le (tl := x) (tr := tr) hb, Function.update_eq_self]

theorem frozen_exit_lift (hOL : OneLimited M F) {x : ℕ → Γ} (h0 : x 0 = M.lmark)
    (hold : ∀ j ≤ u.length, x j ∉ F) (tr : ℕ → Γ) {a : σ × ℕ} {q : σ}
    (h : LExit (frozenM M) (frz u x) a q) :
    TStep M (u ++ v) (a.1, a.2, merge u x tr) (q, u.length + 1 + 0, merge u x tr) := by
  obtain ⟨ha, g', hst⟩ := h
  rw [frz_length] at ha
  rw [ha, frz_cell h0 le_rfl] at hst
  have hg : g' = x u.length := hOL.old _ _ _ hst (hold _ le_rfl)
  refine ⟨g', .right, ?_, ?_, ?_⟩
  · dsimp only
    rw [ha, merge_le le_rfl]
    exact hst
  · dsimp only
    rw [ha]
    simp only [pmv, List.length_append]
    omega
  · dsimp only
    rw [ha, hg, ← merge_le (tl := x) (tr := tr) (le_refl u.length), Function.update_eq_self]

theorem rw_lift_run (hOL : OneLimited M F) {x : ℕ → Γ} (h0 : x 0 = M.lmark)
    (hold : ∀ j ≤ u.length, x j ∉ F) {a b : TC Γ σ}
    (h : Relation.ReflTransGen (RW M (summ (frozenM M) (frz u x)) v) a b) :
    Relation.ReflTransGen (TStep M (u ++ v)) (a.1, u.length + 1 + a.2.1, merge u x a.2.2)
      (b.1, u.length + 1 + b.2.1, merge u x b.2.2) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hs ih =>
    refine ih.trans ?_
    rcases hs with ⟨g', d, hst, hn, hp, ht⟩ | ⟨ha, hb, g', p, hst, ⟨e, he, hx⟩, ht⟩
    · refine .single ⟨g', d, ?_, ?_, ?_⟩
      · dsimp only
        rw [merge_gt]
        exact hst
      · dsimp only
        rw [hp, List.length_append]
        cases d with
        | left =>
          have : b.2.1 ≠ 0 := fun e => hn ⟨e, rfl⟩
          simp only [pmv]
          omega
        | stay => rfl
        | right =>
          simp only [pmv]
          omega
      · dsimp only
        rw [ht]
        exact merge_upd_r _ g'
    · have h1 : TStep M (u ++ v) (b.1, u.length + 1 + b.2.1, merge u x b.2.2)
          (p, u.length, merge u x (Function.update b.2.2 0 g')) := by
        refine ⟨g', .left, ?_, ?_, ?_⟩
        · dsimp only
          rw [ha, merge_gt]
          exact hst
        · dsimp only
          simp only [pmv]
          omega
        · dsimp only
          rw [ha]
          exact merge_upd_r 0 g'
      rw [frz_length] at he
      have h2 := frozen_lift_run (v := v) hOL h0 hold (Function.update b.2.2 0 g') he
      have h3 := frozen_exit_lift (v := v) hOL h0 hold (Function.update b.2.2 0 g') hx
      rw [hb, ← ht] at *
      exact ((Relation.ReflTransGen.single h1).trans h2).tail h3

/-- **Soundness of the summary view.** -/
theorem o_sound (hOL : OneLimited M F) (h : OAcc M (osumm M u) v) : u ++ v ∈ M.accepts := by
  rcases h with ⟨c, hc, hacc⟩ | ⟨⟨q0, S⟩, ⟨c, x, hc, hx, hS⟩, b, hb, hfin⟩
  · have := p1_lift_run (v := v) (rcell M v) hc
    dsimp only at this
    rw [merge_start] at this
    exact accepts_of_tsys M _ this hacc
  · dsimp only at hx hS hb hfin
    subst hS
    obtain ⟨h0, hold⟩ := p1_exit_old hOL hc hx
    have r1 := p1_lift_run (v := v) (rcell M v) hc
    dsimp only at r1
    rw [merge_start] at r1
    have r2 := r1.tail (exit_lift (rcell M v) hx)
    have r3 := r2.trans (rw_lift_run hOL h0 hold hb)
    rcases hfin with hacc | ⟨hb0, g', p, hst, ⟨e, he, hacc⟩⟩
    · exact accepts_of_tsys M _ r3 hacc
    · have h1 : TStep M (u ++ v) (b.1, u.length + 1 + b.2.1, merge u x b.2.2)
          (p, u.length, merge u x (Function.update b.2.2 0 g')) := by
        refine ⟨g', .left, ?_, ?_, ?_⟩
        · dsimp only
          rw [hb0, merge_gt]
          exact hst
        · dsimp only
          simp only [pmv]
          omega
        · dsimp only
          rw [hb0]
          exact merge_upd_r 0 g'
      rw [frz_length] at he
      exact accepts_of_tsys M _
        ((r3.tail h1).trans (frozen_lift_run hOL h0 hold _ he)) hacc

end Sound

/-! ## Completeness -/

/-- **The invariant for completeness**: in phase 1 the run is a phase-1 run (and the right part
is untouched). In phase 2 the left part is the frozen tape, and the run is a phase-2 run on
the right, possibly in the middle of a read-only excursion to the left. -/
def OInv (M : NLBA α Γ σ) (u v : List α) (c : TC Γ σ) : Prop :=
  (c.2.1 ≤ u.length ∧ (∀ k, c.2.2 (u.length + 1 + k) = rcell M v k) ∧
    ∃ tl, (∀ j ≤ u.length, tl j = c.2.2 j) ∧
      Relation.ReflTransGen (P1 M u) (M.start, 0, cell M u) (c.1, c.2.1, tl)) ∨
  ∃ q0 x c0, Relation.ReflTransGen (P1 M u) (M.start, 0, cell M u) c0 ∧ P1Exit M u c0 q0 x ∧
    (∀ j ≤ u.length, c.2.2 j = x j) ∧
    ((u.length + 1 ≤ c.2.1 ∧
        Relation.ReflTransGen (RW M (summ (frozenM M) (frz u x)) v) (q0, 0, rcell M v)
          (c.1, c.2.1 - (u.length + 1), fun k => c.2.2 (u.length + 1 + k))) ∨
      (c.2.1 ≤ u.length ∧ ∃ r p g',
        Relation.ReflTransGen (RW M (summ (frozenM M) (frz u x)) v) (q0, 0, rcell M v) r ∧
        r.2.1 = 0 ∧ (p, g', Dir.left) ∈ M.step r.1 (r.2.2 0) ∧
        (fun k => c.2.2 (u.length + 1 + k)) = Function.update r.2.2 0 g' ∧
        Relation.ReflTransGen (LStep (frozenM M) (frz u x)) (p, (frz u x).length)
          (c.1, c.2.1)))

theorem oinv_step (hOL : OneLimited M F) {u v : List α} {a b : TC Γ σ}
    (hI : OInv M u v a) (hT : TStep M (u ++ v) a b) : OInv M u v b := by
  obtain ⟨q, i, t⟩ := a
  obtain ⟨q', i', t'⟩ := b
  obtain ⟨g', d, hst, hp, ht⟩ := hT
  unfold OInv at hI ⊢
  dsimp only at hI hst hp ht ⊢
  subst ht
  rw [List.length_append] at hp
  rcases hI with ⟨hi, hright, tl, hag, hrun⟩ | ⟨q0, x, c0, hc0, hx, hag, hrest⟩
  · -- phase 1
    have hst' : (q', g', d) ∈ M.step q (tl i) := by rw [hag i hi]; exact hst
    by_cases hi' : i' ≤ u.length
    · have hpe : i' = pmv (u.length + 1) i d := by
        rw [hp]
        exact pmv_lim d (by omega) (by omega)
      refine Or.inl ⟨hi', fun k => ?_, Function.update tl i g', fun j hj => ?_,
        hrun.tail ⟨hi, hi', g', d, hst', hpe, rfl⟩⟩
      · rw [Function.update_of_ne (by omega)]
        exact hright k
      · by_cases hji : j = i
        · subst hji
          simp
        · rw [Function.update_of_ne hji, Function.update_of_ne hji]
          exact hag j hj
    · cases d with
      | left => simp only [pmv] at hp; omega
      | stay => simp only [pmv] at hp; omega
      | right =>
        simp only [pmv] at hp
        have hiu : i = u.length := by omega
        have hiu' : i' = u.length + 1 := by omega
        subst hiu hiu'
        refine Or.inr ⟨q', Function.update tl u.length g', (q, u.length, tl), hrun,
          ⟨rfl, g', hst', rfl⟩, fun j hj => ?_, Or.inl ⟨le_rfl, ?_⟩⟩
        · by_cases hji : j = u.length
          · subst hji
            simp
          · rw [Function.update_of_ne hji, Function.update_of_ne hji]
            exact (hag j hj).symm
        · have : (fun k => Function.update t u.length g' (u.length + 1 + k)) = rcell M v :=
            funext fun k => by rw [Function.update_of_ne (by omega)]; exact hright k
          rw [this, Nat.sub_self]
  · -- phase 2
    obtain ⟨h0, hold⟩ := p1_exit_old hOL hc0 hx
    rcases hrest with ⟨hi, hr⟩ | ⟨hi, r, p, g0, hr, hr0, hst0, hT, hl⟩
    · -- on the right
      have hagr : ∀ j ≤ u.length, Function.update t i g' j = x j := fun j hj => by
        rw [Function.update_of_ne (by omega)]
        exact hag j hj
      have hk : i = u.length + 1 + (i - (u.length + 1)) := by omega
      by_cases hi' : u.length + 1 ≤ i'
      · refine Or.inr ⟨q0, x, c0, hc0, hx, hagr,
          Or.inl ⟨hi', hr.tail (Or.inl ⟨g', d, ?_, ?_, ?_, ?_⟩)⟩⟩
        · dsimp only
          rw [← hk]
          exact hst
        · rintro ⟨h0', rfl⟩
          dsimp only at h0'
          simp only [pmv] at hp
          omega
        · dsimp only
          cases d <;> simp only [pmv] at hp ⊢ <;> omega
        · dsimp only
          funext k
          by_cases hk0 : k = i - (u.length + 1)
          · subst hk0
            rw [← hk]
            simp
          · rw [Function.update_of_ne (by omega), Function.update_of_ne hk0]
      · cases d with
        | stay => simp only [pmv] at hp; omega
        | right => simp only [pmv] at hp; omega
        | left =>
          simp only [pmv] at hp
          have hiu : i = u.length + 1 := by omega
          have hiu' : i' = u.length := by omega
          subst hiu hiu'
          rw [Nat.sub_self] at hr
          refine Or.inr ⟨q0, x, c0, hc0, hx, hagr, Or.inr ⟨le_rfl, _, q', g', hr, rfl,
            by rw [Nat.add_zero]; exact hst, ?_, by rw [frz_length]⟩⟩
          funext k
          by_cases hk0 : k = 0
          · subst hk0
            simp
          · rw [Function.update_of_ne (by omega), Function.update_of_ne hk0]
    · -- on a read-only excursion to the left
      have hxi : t i = x i := hag i hi
      have hg : g' = t i := hOL.old _ _ _ hst (by rw [hxi]; exact hold i hi)
      rw [hg, Function.update_eq_self]
      have hstx : (q', g', d) ∈ (frozenM M).step q (cell (frozenM M) (frz u x) i) := by
        rw [frz_cell h0 hi, ← hxi]
        exact hst
      by_cases hi' : i' ≤ u.length
      · have hpe : i' = pmv ((frz u x).length + 1) i d := by
          rw [hp, frz_length]
          exact pmv_lim d (by omega) (by omega)
        refine Or.inr ⟨q0, x, c0, hc0, hx, hag, Or.inr ⟨hi', r, p, g0, hr, hr0, hst0, hT,
          hl.tail ⟨by rw [frz_length]; exact hi, by rw [frz_length]; exact hi', g', d, hstx,
            hpe⟩⟩⟩
      · cases d with
        | left => simp only [pmv] at hp; omega
        | stay => simp only [pmv] at hp; omega
        | right =>
          simp only [pmv] at hp
          have hiu : i = u.length := by omega
          have hiu' : i' = u.length + 1 := by omega
          subst hiu hiu'
          have hT1 : (p, q') ∈ (summ (frozenM M) (frz u x)).1 :=
            ⟨(q, u.length), hl, by rw [frz_length], g', hstx⟩
          refine Or.inr ⟨q0, x, c0, hc0, hx, hag, Or.inl ⟨le_rfl, ?_⟩⟩
          rw [Nat.sub_self, hT]
          exact hr.tail (Or.inr ⟨hr0, rfl, g0, p, hst0, hT1, rfl⟩)

/-- **Completeness of the summary view.** -/
theorem o_complete (hOL : OneLimited M F) {u v : List α} (h : u ++ v ∈ M.accepts) :
    OAcc M (osumm M u) v := by
  obtain ⟨c, hc, hacc⟩ := tsys_of_accepts h
  have key : ∀ c, Relation.ReflTransGen (TStep M (u ++ v)) (M.start, 0, cell M (u ++ v)) c →
      OInv M u v c := by
    intro c hc
    induction hc with
    | refl =>
      exact Or.inl ⟨Nat.zero_le _, fun k => cell_right M u v k, cell M u,
        fun j hj => (cell_left M v hj).symm, .refl⟩
    | tail _ hn ih => exact oinv_step hOL ih hn
  rcases key c hc with ⟨-, -, tl, -, hrun⟩ |
    ⟨q0, x, c0, hc0, hx, -, ⟨-, hr⟩ | ⟨-, r, p, g', hr, hr0, hst, -, hl⟩⟩
  · exact Or.inl ⟨_, hrun, hacc⟩
  · exact Or.inr ⟨(q0, summ (frozenM M) (frz u x)), ⟨c0, x, hc0, hx, rfl⟩, _, hr,
      Or.inl hacc⟩
  · exact Or.inr ⟨(q0, summ (frozenM M) (frz u x)), ⟨c0, x, hc0, hx, rfl⟩, r, hr,
      Or.inr ⟨hr0, g', p, hst, _, hl, hacc⟩⟩

/-- **Acceptance depends only on the summary of the prefix.** -/
theorem o_split (hOL : OneLimited M F) (u v : List α) :
    u ++ v ∈ M.accepts ↔ OAcc M (osumm M u) v :=
  ⟨o_complete hOL, o_sound hOL⟩

/-- **Wagner–Wechsung: one-limited NLBAs with finitely many states accept regular
languages.** -/
theorem ol_regular [Finite σ] (hOL : OneLimited M F) : IsDFALanguage M.accepts :=
  regular_of_finite_index (osumm M) fun u u' h v => by
    rw [o_split hOL, o_split hOL, h]

/-! ## The classes -/

/-- Languages of one-limited NLBAs. -/
def OLCSL (α : Type) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ) (F : Set Γ),
    OneLimited M F ∧ M.accepts = L}

/-- Languages of one-limited DLBAs. -/
def OLDCSL (α : Type) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : DLBA α Γ σ) (F : Set Γ),
    OneLimited M.toNLBA F ∧ M.accepts = L}

theorem olcsl_regular {L : Set (List α)} (h : L ∈ OLCSL α) : IsDFALanguage L := by
  obtain ⟨Γ, σ, _, _, M, F, hF, rfl⟩ := h
  exact ol_regular hF

theorem regular_oldcsl {L : Set (List α)} (h : IsDFALanguage L) : L ∈ OLDCSL α := by
  obtain ⟨τ, _, D, rfl⟩ := h
  exact ⟨_, _, Fintype.ofFinite _, Fintype.ofFinite _, dfaLBA D, ∅,
    readOnly_oneLimited (dfaLBA_ro D), dfaLBA_accepts D⟩

theorem oldcsl_subset_olcsl : OLDCSL α ⊆ OLCSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, F, hF, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M.toNLBA, F, hF, h⟩

/-- **The LBA problem for one-limited machines: determinism = nondeterminism.** -/
theorem olcsl_eq_oldcsl : OLCSL α = OLDCSL α :=
  Set.Subset.antisymm (fun _ h => regular_oldcsl (olcsl_regular h)) oldcsl_subset_olcsl

/-- **… and both are exactly the regular languages.** -/
theorem olcsl_eq_regular : OLCSL α = {L | IsDFALanguage L} :=
  Set.Subset.antisymm (fun _ h => olcsl_regular h)
    (fun _ h => oldcsl_subset_olcsl (regular_oldcsl h))

/-- One-limited machines generalize read-only ones. -/
theorem rocsl_subset_olcsl : ROCSL α ⊆ OLCSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, hM, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M, ∅, readOnly_oneLimited hM, h⟩

/-- One-limited nondeterministic LBAs stay inside `DCSL`. -/
theorem olcsl_subset_dcsl : OLCSL α ⊆ DCSL α := by
  intro L h
  rw [olcsl_eq_oldcsl] at h
  obtain ⟨Γ, σ, hΓ, hσ, M, -, -, h⟩ := h
  exact ⟨Γ, σ, hΓ, hσ, M, h⟩

end Automata.TwoWay
