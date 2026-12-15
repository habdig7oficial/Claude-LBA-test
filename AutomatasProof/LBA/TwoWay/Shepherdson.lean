/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Basic
import AutomatasProof.LBA.TwoWay.Nerode

/-!
# Shepherdson's theorem: read-only LBAs accept only regular languages

An NLBA is **read-only** when every move writes back the symbol it read. Such a machine is a
two-way nondeterministic finite automaton: its tape always stays `⊢ w ⊣`, and only the state
and the head position change.

**Theorem (Shepherdson 1959, Rabin–Scott).** Every read-only NLBA with finitely many states
accepts a regular language (`ro_regular`).

## The proof

Cut the tape `⊢ u v ⊣` between `u` and `v`. Everything the machine can do on the left part
`⊢ u` is recorded by a **summary** `summ u`, which is finite data:

* `T`: pairs `(p, q)` such that, entering `⊢ u` from the right in state `p`, the machine can
  come back out in state `q`;
* `S`: states in which the machine, started at `⊢`, can first leave `⊢ u`;
* `A`: states `p` such that, entering `⊢ u` in state `p`, the machine can accept without
  leaving;
* `A0`: whether the machine can accept from the start without ever leaving `⊢ u`.

A run on `⊢ u v ⊣` is a sequence of visits to the two parts. Replace each visit to the left
part by one *macro step* through the summary (`RStep`). Then acceptance depends only on
`summ u` and `v` (`split_accepts`). Prefixes with the same summary are therefore
interchangeable, and there are only finitely many summaries, so Myhill–Nerode
(`regular_of_finite_index`) gives a DFA.

Positions are natural numbers here: `0` is `⊢`, `i` is the `i`-th letter, `|w| + 1` is `⊣`.
-/

namespace Automata.TwoWay

open Automata.LBA

variable {α Γ σ : Type} (M : NLBA α Γ σ)

/-! ## Part 1: a read-only machine is a walk on positions -/

/-- **Read-only**: every move writes back the symbol that was read. -/
def ReadOnly : Prop := ∀ q g x, x ∈ M.step q g → x.2.1 = g

/-- The symbol at position `i` of `⊢ w ⊣`. -/
def cell (w : List α) (i : ℕ) : Γ :=
  if i = 0 then M.lmark else ((w[i - 1]?).map M.embed).getD M.rmark

/-- The new position after a move, on a tape whose last position is `lim`. -/
def pmv (lim i : ℕ) : Dir → ℕ
  | .left => i - 1
  | .stay => i
  | .right => min (i + 1) lim

/-- One step of the position walk: state and position only. -/
def PStep (w : List α) (a b : σ × ℕ) : Prop :=
  ∃ g' d, (b.1, g', d) ∈ M.step a.1 (cell M w a.2) ∧ b.2 = pmv (w.length + 1) a.2 d

theorem initTape_eq (w : List α) (i : Fin (w.length + 2)) :
    M.initTape w i = cell M w i := by
  unfold NLBA.initTape cell
  split_ifs with h0 h1
  · rfl
  · rw [List.getElem?_eq_getElem h1]
    rfl
  · rw [List.getElem?_eq_none (by omega)]
    rfl

theorem move_val {m : ℕ} (i : Fin (m + 1)) (d : Dir) : (move i d : ℕ) = pmv m i d := by
  cases d with
  | left => rfl
  | stay => rfl
  | right =>
    simp only [move, pmv]
    split_ifs with h
    · exact (Nat.min_eq_left (by omega)).symm
    · have := i.isLt
      change (i : ℕ) = _
      omega

theorem pmv_le {lim i : ℕ} (d : Dir) (h : i ≤ lim) : pmv lim i d ≤ lim := by
  cases d <;> simp only [pmv] <;> omega

theorem pmv_lim {lim lim' i : ℕ} (d : Dir) (h : i < lim) (h' : i < lim') :
    pmv lim i d = pmv lim' i d := by
  cases d <;> simp only [pmv]
  omega

/-- **A read-only machine accepts iff the position walk reaches an accepting state.** -/
theorem ro_accepts (hM : ReadOnly M) (w : List α) :
    w ∈ M.accepts ↔
      ∃ b, Relation.ReflTransGen (PStep M w) (M.start, 0) b ∧ b.1 ∈ M.accept := by
  constructor
  · rintro ⟨c, hc, hacc⟩
    have key : ∀ c, Relation.ReflTransGen M.Next (M.init w) c →
        c.2.2 = M.initTape w ∧
          Relation.ReflTransGen (PStep M w) (M.start, 0) (c.1, (c.2.1 : ℕ)) := by
      intro c hc
      induction hc with
      | refl =>
        refine ⟨rfl, ?_⟩
        simp only [NLBA.init, Fin.val_zero]
        exact .refl
      | @tail b c' _ hn ih =>
        obtain ⟨ht, hr⟩ := ih
        obtain ⟨q', g', d, hs, rfl⟩ := hn
        have hg : g' = b.2.2 b.2.1 := hM _ _ _ hs
        refine ⟨?_, hr.tail ⟨g', d, ?_, move_val _ _⟩⟩
        · change Function.update b.2.2 b.2.1 g' = M.initTape w
          rw [hg, Function.update_eq_self]
          exact ht
        · rw [ht, initTape_eq] at hs
          exact hs
    exact ⟨_, (key c hc).2, hacc⟩
  · rintro ⟨b, hb, hacc⟩
    have key : ∀ b, Relation.ReflTransGen (PStep M w) (M.start, 0) b →
        ∃ h : b.2 < w.length + 2,
          Relation.ReflTransGen M.Next (M.init w) (b.1, ⟨b.2, h⟩, M.initTape w) := by
      intro b hb
      induction hb with
      | refl =>
        refine ⟨by omega, ?_⟩
        rw [show (⟨0, by omega⟩ : Fin (w.length + 2)) = 0 from Fin.ext (by simp)]
        exact .refl
      | @tail b c _ hn ih =>
        obtain ⟨h, hr⟩ := ih
        obtain ⟨g', d, hs, hp⟩ := hn
        have hg : g' = cell M w b.2 := hM _ _ _ hs
        have hc : c.2 < w.length + 2 := by
          have := pmv_le (lim := w.length + 1) (i := b.2) d (by omega)
          omega
        refine ⟨hc, hr.tail ⟨c.1, g', d, ?_, ?_⟩⟩
        · change _ ∈ M.step b.1 (M.initTape w ⟨b.2, h⟩)
          rw [initTape_eq]
          exact hs
        · refine Prod.ext rfl (Prod.ext (Fin.ext ?_) ?_)
          · change c.2 = (move (⟨b.2, h⟩ : Fin (w.length + 1 + 1)) d : ℕ)
            rw [move_val]
            exact hp
          · change M.initTape w = Function.update (M.initTape w) ⟨b.2, h⟩ g'
            rw [hg, ← initTape_eq M w ⟨b.2, h⟩, Function.update_eq_self]
    obtain ⟨_, hr⟩ := key b hb
    exact ⟨_, hr, hacc⟩

/-! ## Part 2: the two halves of the tape -/

/-- A step inside the left part `⊢ u` (positions `0 … |u|`). -/
def LStep (u : List α) (a b : σ × ℕ) : Prop :=
  a.2 ≤ u.length ∧ b.2 ≤ u.length ∧
    ∃ g' d, (b.1, g', d) ∈ M.step a.1 (cell M u a.2) ∧ b.2 = pmv (u.length + 1) a.2 d

/-- Leaving the left part to the right, in state `q`. -/
def LExit (u : List α) (a : σ × ℕ) (q : σ) : Prop :=
  a.2 = u.length ∧ ∃ g', (q, g', Dir.right) ∈ M.step a.1 (cell M u a.2)

/-- The symbol at position `k` of the right part `v ⊣`. -/
def rcell (v : List α) (k : ℕ) : Γ := ((v[k]?).map M.embed).getD M.rmark

/-- Summaries: `(T, S, A, A0)`. -/
abbrev Summ (σ : Type) : Type := Set (σ × σ) × Set σ × Set σ × Prop

/-- **The summary of the left part `⊢ u`.** -/
def summ (u : List α) : Summ σ :=
  ({x | ∃ b, Relation.ReflTransGen (LStep M u) (x.1, u.length) b ∧ LExit M u b x.2},
    {q | ∃ b, Relation.ReflTransGen (LStep M u) (M.start, 0) b ∧ LExit M u b q},
    {p | ∃ b, Relation.ReflTransGen (LStep M u) (p, u.length) b ∧ b.1 ∈ M.accept},
    ∃ b, Relation.ReflTransGen (LStep M u) (M.start, 0) b ∧ b.1 ∈ M.accept)

/-- **Macro steps on the right part `v ⊣`** (positions shifted to start at `0`): an ordinary
step that stays in the right part, or a whole visit to the left part, read off the
summary's `T`. -/
def RStep (s : Summ σ) (v : List α) (a b : σ × ℕ) : Prop :=
  (∃ g' d, (b.1, g', d) ∈ M.step a.1 (rcell M v a.2) ∧ ¬ (a.2 = 0 ∧ d = .left) ∧
      b.2 = pmv v.length a.2 d) ∨
    (a.2 = 0 ∧ b.2 = 0 ∧
      ∃ g' p, (p, g', Dir.left) ∈ M.step a.1 (rcell M v 0) ∧ (p, b.1) ∈ s.1)

/-- **Acceptance computed from the summary and the right part.** -/
def Acc (s : Summ σ) (v : List α) : Prop :=
  s.2.2.2 ∨ ∃ q ∈ s.2.1, ∃ b, Relation.ReflTransGen (RStep M s v) (q, 0) b ∧
    (b.1 ∈ M.accept ∨
      (b.2 = 0 ∧ ∃ g' p, (p, g', Dir.left) ∈ M.step b.1 (rcell M v 0) ∧ p ∈ s.2.2.1))

theorem cell_left {u : List α} (v : List α) {i : ℕ} (h : i ≤ u.length) :
    cell M (u ++ v) i = cell M u i := by
  unfold cell
  split_ifs with h0
  · rfl
  · rw [List.getElem?_append_left (by omega)]

theorem cell_right (u v : List α) (k : ℕ) :
    cell M (u ++ v) (u.length + 1 + k) = rcell M v k := by
  have h1 : u.length + 1 + k ≠ 0 := by omega
  simp only [cell, rcell, h1, ↓reduceIte]
  rw [show u.length + 1 + k - 1 = u.length + k by omega,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

variable {M}

theorem lstep_pstep {u : List α} (v : List α) {a b : σ × ℕ} (h : LStep M u a b) :
    PStep M (u ++ v) a b := by
  obtain ⟨ha, -, g', d, hs, hp⟩ := h
  refine ⟨g', d, by rw [cell_left M v ha]; exact hs, ?_⟩
  rw [hp, List.length_append]
  exact pmv_lim d (by omega) (by omega)

theorem lift_L {u : List α} (v : List α) {a b : σ × ℕ}
    (h : Relation.ReflTransGen (LStep M u) a b) :
    Relation.ReflTransGen (PStep M (u ++ v)) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hn ih => exact ih.tail (lstep_pstep v hn)

theorem lexit_pstep {u : List α} (v : List α) {a : σ × ℕ} {q : σ} (h : LExit M u a q) :
    PStep M (u ++ v) a (q, u.length + 1) := by
  obtain ⟨ha, g', hs⟩ := h
  refine ⟨g', .right, by rw [cell_left M v (by omega)]; exact hs, ?_⟩
  simp only [pmv, List.length_append]
  omega

theorem rstep_lift {u v : List α} {a b : σ × ℕ} (h : RStep M (summ M u) v a b) :
    Relation.ReflTransGen (PStep M (u ++ v)) (a.1, u.length + 1 + a.2)
      (b.1, u.length + 1 + b.2) := by
  rcases h with ⟨g', d, hs, hn, hp⟩ | ⟨ha, hb, g', p, hs, c, hc, hx⟩
  · refine .single ⟨g', d, by rw [cell_right]; exact hs, ?_⟩
    rw [hp, List.length_append]
    cases d with
    | left =>
      have : a.2 ≠ 0 := fun h0 => hn ⟨h0, rfl⟩
      simp only [pmv]
      omega
    | stay => rfl
    | right =>
      simp only [pmv]
      omega
  · have h1 : PStep M (u ++ v) (a.1, u.length + 1 + a.2) (p, u.length) :=
      ⟨g', .left, by rw [cell_right, ha]; exact hs, by simp only [pmv]; omega⟩
    have h2 := lexit_pstep v hx
    rw [hb, Nat.add_zero]
    exact ((Relation.ReflTransGen.single h1).trans (lift_L v hc)).tail h2

theorem rlift {u v : List α} {a b : σ × ℕ}
    (h : Relation.ReflTransGen (RStep M (summ M u) v) a b) :
    Relation.ReflTransGen (PStep M (u ++ v)) (a.1, u.length + 1 + a.2)
      (b.1, u.length + 1 + b.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hn ih => exact ih.trans (rstep_lift hn)

/-- **Soundness of the macro view.** -/
theorem sound {u v : List α} (h : Acc M (summ M u) v) :
    ∃ b, Relation.ReflTransGen (PStep M (u ++ v)) (M.start, 0) b ∧ b.1 ∈ M.accept := by
  rcases h with ⟨b, hb, hacc⟩ | ⟨q, ⟨c, hc, hx⟩, b, hb, hfin⟩
  · exact ⟨b, lift_L v hb, hacc⟩
  · have h0 : Relation.ReflTransGen (PStep M (u ++ v)) (M.start, 0) (b.1, u.length + 1 + b.2) :=
      ((lift_L v hc).tail (lexit_pstep v hx)).trans (rlift hb)
    rcases hfin with hacc | ⟨hb0, g', p, hs, c', hc', hacc⟩
    · exact ⟨_, h0, hacc⟩
    · have h1 : PStep M (u ++ v) (b.1, u.length + 1 + b.2) (p, u.length) :=
        ⟨g', .left, by rw [cell_right, hb0]; exact hs, by simp only [pmv]; omega⟩
      exact ⟨c', (h0.tail h1).trans (lift_L v hc'), hacc⟩

/-- Reachable in the macro view of the right part. -/
def MR (M : NLBA α Γ σ) (u v : List α) (b : σ × ℕ) : Prop :=
  ∃ q ∈ (summ M u).2.1, Relation.ReflTransGen (RStep M (summ M u) v) (q, 0) b

/-- **The invariant for completeness**: every reachable position is either in the left part,
reached from the start or from a macro-reachable point that stepped left, or in the right
part, and macro-reachable there. -/
def Inv (M : NLBA α Γ σ) (u v : List α) (a : σ × ℕ) : Prop :=
  a.2 ≤ (u ++ v).length + 1 ∧
    ((a.2 ≤ u.length ∧
        (Relation.ReflTransGen (LStep M u) (M.start, 0) a ∨
          ∃ r p g', MR M u v r ∧ r.2 = 0 ∧
            (p, g', Dir.left) ∈ M.step r.1 (rcell M v 0) ∧
            Relation.ReflTransGen (LStep M u) (p, u.length) a)) ∨
      (u.length + 1 ≤ a.2 ∧ MR M u v (a.1, a.2 - (u.length + 1))))

theorem inv_step {u v : List α} {a b : σ × ℕ} (hI : Inv M u v a)
    (hP : PStep M (u ++ v) a b) : Inv M u v b := by
  obtain ⟨q, i⟩ := a
  obtain ⟨q', j⟩ := b
  obtain ⟨hbd, hI⟩ := hI
  obtain ⟨g', d, hs, hp⟩ := hP
  dsimp only at hbd hI hs hp ⊢
  rw [List.length_append] at hbd hp
  refine ⟨by rw [List.length_append, hp]; exact pmv_le d (by omega), ?_⟩
  rcases hI with ⟨hi, hO⟩ | ⟨hi, hmr⟩
  · -- in the left part
    by_cases hj : j ≤ u.length
    · have hl : LStep M u (q, i) (q', j) :=
        ⟨hi, hj, g', d, by rw [cell_left M v hi] at hs; exact hs,
          by rw [hp]; exact pmv_lim d (by omega) (by omega)⟩
      refine Or.inl ⟨hj, ?_⟩
      rcases hO with h | ⟨r, p, g'', hr, hr0, hs', h⟩
      · exact Or.inl (h.tail hl)
      · exact Or.inr ⟨r, p, g'', hr, hr0, hs', h.tail hl⟩
    · cases d with
      | left => simp only [pmv] at hp; omega
      | stay => simp only [pmv] at hp; omega
      | right =>
        have hiu : i = u.length := by simp only [pmv] at hp; omega
        have hju : j = u.length + 1 := by simp only [pmv] at hp; omega
        have hx : LExit M u (q, i) q' := ⟨hiu, g', by rw [cell_left M v hi] at hs; exact hs⟩
        refine Or.inr ⟨by omega, ?_⟩
        rw [show j - (u.length + 1) = 0 by omega]
        rcases hO with h | ⟨r, p, g'', ⟨q0, hq0, hr⟩, hr0, hs', h⟩
        · exact ⟨q', ⟨_, h, hx⟩, .refl⟩
        · exact ⟨q0, hq0, hr.tail (Or.inr ⟨hr0, rfl, g'', p, hs', _, h, hx⟩)⟩
  · -- in the right part
    have hie : i = u.length + 1 + (i - (u.length + 1)) := by omega
    rw [hie, cell_right] at hs
    by_cases hj : u.length + 1 ≤ j
    · refine Or.inr ⟨hj, ?_⟩
      obtain ⟨q0, hq0, hr⟩ := hmr
      refine ⟨q0, hq0, hr.tail (Or.inl ⟨g', d, hs, ?_, ?_⟩)⟩
      · rintro ⟨h0, rfl⟩
        simp only [pmv] at hp
        omega
      · dsimp only
        cases d <;> simp only [pmv] at hp ⊢ <;> omega
    · cases d with
      | stay => simp only [pmv] at hp; omega
      | right => simp only [pmv] at hp; omega
      | left =>
        simp only [pmv] at hp
        have hk : i - (u.length + 1) = 0 := by omega
        rw [hk] at hs hmr
        refine Or.inl ⟨by omega, Or.inr ⟨_, q', g', hmr, rfl, hs, ?_⟩⟩
        rw [show j = u.length by omega]

/-- **Completeness of the macro view.** -/
theorem complete {u v : List α}
    (h : ∃ b, Relation.ReflTransGen (PStep M (u ++ v)) (M.start, 0) b ∧ b.1 ∈ M.accept) :
    Acc M (summ M u) v := by
  obtain ⟨b, hb, hacc⟩ := h
  have key : ∀ b, Relation.ReflTransGen (PStep M (u ++ v)) (M.start, 0) b →
      Inv M u v b := by
    intro b hb
    induction hb with
    | refl => exact ⟨by omega, Or.inl ⟨by omega, Or.inl .refl⟩⟩
    | tail _ hn ih => exact inv_step ih hn
  obtain ⟨-, ⟨-, h | ⟨r, p, g', ⟨q0, hq0, hr⟩, hr0, hs, h⟩⟩ |
    ⟨-, q0, hq0, hr⟩⟩ := key b hb
  · exact Or.inl ⟨b, h, hacc⟩
  · exact Or.inr ⟨q0, hq0, r, hr, Or.inr ⟨hr0, g', p, hs, b, h, hacc⟩⟩
  · exact Or.inr ⟨q0, hq0, _, hr, Or.inl hacc⟩

/-- **Acceptance depends only on the summary of the prefix.** -/
theorem split_accepts (hM : ReadOnly M) (u v : List α) :
    u ++ v ∈ M.accepts ↔ Acc M (summ M u) v := by
  rw [ro_accepts M hM]
  exact ⟨complete, sound⟩

/-- **Shepherdson's theorem: a read-only NLBA with finitely many states accepts a regular
language.** -/
theorem ro_regular [Finite σ] (hM : ReadOnly M) : IsDFALanguage M.accepts :=
  regular_of_finite_index (summ M) fun u u' h v => by
    rw [split_accepts hM, split_accepts hM, h]

end Automata.TwoWay
