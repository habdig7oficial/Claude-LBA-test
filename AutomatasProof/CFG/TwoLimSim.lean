/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.CFG.TwoLimDPDA

/-!
# M1 (part 3): the PDA `E` simulates the two-limited DLBA

`Rel c m` relates a configuration `c` of the PDA `E` (CFG/TwoLimDPDA.lean) to a configuration
`m` of the machine on its list tape.

* `step_rel`: every move of `E` is matched by a run of the machine. The run is nonempty, or the
  `rank` of the configuration of `E` goes down.
* `live`: while the machine can still accept, `E` can move.
* `accF_eq`: so `E` accepts (by final state `yes`) exactly the language of the machine, and
  **`tldcsl_subset_dcfle`**: two-limited DLBAs accept only deterministic context-free languages.
-/

namespace Automata.CFG.TwoLim

open Relation Automata.LBA Automata.TwoWay Block

variable {α Γ σ : Type} (M : DLBA α Γ σ) (F₁ F₂ : Set Γ)

/-- The remaining input, and whether `⊣` was read. -/
def Tl (inp : List (Option α)) : Bool → Prop
  | false => ∃ u : List α, inp = u.map some ++ [none]
  | true => inp = []

/-- The tape right of the top block: the pending cell, then the unvisited input. -/
def rt (p : Option Γ) (inp : List (Option α)) : List Γ := p.toList ++ inp.map (toG M)

/-- **The simulation relation.** -/
def Rel : PDA.Cfg (Option α) (St σ Γ) (Z σ Γ) → σ × ℕ × List Γ → Prop
  | (.yes, _, stk), m => m.1 ∈ M.accept ∧ stk ≠ []
  | (.go o p en, inp, stk), m => ∃ P' B, Lay M F₁ F₂ stk P' B ∧ Tl inp en ∧
      (∀ x ∈ p, x ∈ F₂) ∧ GoPos M o P' B (P' ++ B ++ rt M p inp) m
  | (.fr q, inp, stk), m => ∃ P' B, Lay M F₁ F₂ stk P' B ∧ Tl inp false ∧ q ∉ M.accept ∧
      m = (q, (P' ++ B).length, P' ++ B ++ rt M none inp)
  | (.mg q g d s p en, inp, stk), m => ∃ P' B' B, Lay M F₁ F₂ stk P' B' ∧
      Frz F₁ F₂ (g :: B) ∧ smM M B = s ∧ Tl inp en ∧ (∀ x ∈ p, x ∈ F₂) ∧
      m = (q, pmv ((P' ++ B' ++ (g :: B ++ rt M p inp)).length - 1) (P' ++ B').length d,
        P' ++ B' ++ (g :: B ++ rt M p inp))

/-- The rank of a configuration: it goes down on the moves of `E` that the machine matches
with no step. -/
def rank : PDA.Cfg (Option α) (St σ Γ) (Z σ Γ) → ℕ
  | (.yes, inp, _) => inp.length
  | (.go .A _ _, inp, _) => inp.length + 1
  | (.go (.L _) _ _, inp, _) => inp.length + 2
  | (.fr _, inp, _) => inp.length + 2
  | (.go (.R _) _ _, inp, _) => inp.length + 3
  | (.mg .., inp, _) => inp.length + 4

variable {M F₁ F₂}

/-! ## The layout -/

theorem lay_nil {P' B : List Γ} : ¬ Lay M F₁ F₂ [] P' B := by
  simp [Lay]

theorem lay_frz : ∀ {stk : List (Z σ Γ)} {P' B : List Γ}, Lay M F₁ F₂ stk P' B →
    Frz F₁ F₂ B ∧ ∃ b s γ, stk = (b, s) :: γ ∧ smM M B = s
  | [], _, _, h => absurd h lay_nil
  | [(none, s)], _, _, h => ⟨h.2.2.1, none, s, [], rfl, h.2.2.2⟩
  | (none, _) :: _ :: _, _, _, h => by simp [Lay] at h
  | (some a, s) :: γ, _, _, h => ⟨h.1, some a, s, γ, rfl, h.2.1⟩

theorem lay_ne : ∀ {stk : List (Z σ Γ)} {P' B : List Γ}, Lay M F₁ F₂ stk P' B →
    1 ≤ (P' ++ B).length
  | [], _, _, h => absurd h lay_nil
  | [(none, s)], _, B, h => by
    obtain ⟨-, hB, -⟩ := h
    have := List.length_pos_iff.2 hB
    simp only [List.length_append]; omega
  | (none, _) :: _ :: _, _, _, h => by simp [Lay] at h
  | (some a, s) :: γ, _, _, h => by
    obtain ⟨-, -, -, P'', B', rfl, -⟩ := h
    simp only [List.length_append, List.length_singleton]; omega

theorem lay_none {s : Sm σ} {γ : List (Z σ Γ)} {P' B : List Γ}
    (h : Lay M F₁ F₂ ((none, s) :: γ) P' B) : P' = [] ∧ γ = [] := by
  rcases γ with _ | ⟨X, γ⟩
  · exact ⟨h.1, rfl⟩
  · simp [Lay] at h

theorem lay_some {a : Γ} {s : Sm σ} {γ : List (Z σ Γ)} {P' B : List Γ}
    (h : Lay M F₁ F₂ ((some a, s) :: γ) P' B) :
    a ∈ F₂ ∧ ∃ P'' B', P' = P'' ++ B' ++ [a] ∧ Lay M F₁ F₂ γ P'' B' :=
  ⟨h.2.2.1, h.2.2.2⟩

/-- Replace the top block. -/
theorem lay_top {b : Option Γ} {s : Sm σ} {γ : List (Z σ Γ)} {P' B B₂ : List Γ}
    (h : Lay M F₁ F₂ ((b, s) :: γ) P' B) (hF : Frz F₁ F₂ B₂) (hne : B₂ ≠ []) :
    Lay M F₁ F₂ ((b, smM M B₂) :: γ) P' B₂ := by
  rcases b with _ | a
  · obtain ⟨rfl, rfl⟩ := lay_none h
    exact ⟨rfl, hne, hF, rfl⟩
  · exact ⟨hF, rfl, h.2.2⟩

/-- Push a once-written cell `x` with an empty block. -/
theorem lay_push {b : Option Γ} {s : Sm σ} {γ : List (Z σ Γ)} {P' B : List Γ} {x : Γ}
    (h : Lay M F₁ F₂ ((b, s) :: γ) P' B) (hx : x ∈ F₂) :
    Lay M F₁ F₂ ((some x, smM M []) :: (b, s) :: γ) (P' ++ B ++ [x]) [] :=
  ⟨fun _ h => absurd h List.not_mem_nil, rfl, hx, P', B, rfl, h⟩

theorem frz_append {B C : List Γ} (hB : Frz F₁ F₂ B) (hC : Frz F₁ F₂ C) :
    Frz F₁ F₂ (B ++ C) := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact hB g h
  · exact hC g h

/-! ## Walks, packaged -/

section Walk

variable (hT : TwoLimited M.toNLBA F₁ F₂)
include hT

/-- **A walk on the top block ends in a configuration related to `go`.** -/
theorem walk_rel {stk : List (Z σ Γ)} {P' B : List Γ} (hL : Lay M F₁ F₂ stk P' B)
    {inp : List (Option α)} {en : Bool} (hen : Tl inp en) {p : Option Γ} (hp : ∀ x ∈ p, x ∈ F₂)
    {q : σ} {j : ℕ} {o : Ev σ} (ho : o ∈ Out M.step M.accept B (q, j)) :
    ∃ m', ReflTransGen (NStep M)
        (q, pos P' (P' ++ B ++ rt M p inp) j, P' ++ B ++ rt M p inp) m' ∧
      (1 ≤ j → j ≤ B.length → q ∉ M.accept →
        TransGen (NStep M) (q, pos P' (P' ++ B ++ rt M p inp) j, P' ++ B ++ rt M p inp) m') ∧
      Rel M F₁ F₂ (.go o p en, inp, stk) m' := by
  obtain ⟨m', h1, h2, h3⟩ := walk_out hT (lay_frz hL).1 (R := rt M p inp) (P' := P') ho
  exact ⟨m', h1, h2, P', B, hL, hen, hp, h3⟩

theorem walk_ne {P' B : List Γ} (hB : Frz F₁ F₂ B) {R : List Γ} {m : σ × ℕ × List Γ}
    (hm : m.1 ∈ M.accept) {q : σ} {j : ℕ} (hj : j ≤ B.length + 1)
    (h : ReflTransGen (NStep M) (q, pos P' (P' ++ B ++ R) j, P' ++ B ++ R) m) :
    (Out M.step M.accept B (q, j)).Nonempty :=
  walk_live hT hB hm hj h

end Walk

/-! ## Single steps -/

theorem nstep_mk {q q' : σ} {P' B R : List Γ} {x g : Γ} {d : Dir} (hq : q ∉ M.accept)
    (hs : M.step q x = some (q', g, d)) :
    NStep M (q, (P' ++ B).length, P' ++ B ++ x :: R)
      (q', pmv ((P' ++ B ++ g :: R).length - 1) (P' ++ B).length d, P' ++ B ++ g :: R) := by
  refine ⟨hq, x, g, d, ?_, hs, ?_, ?_⟩
  · simp
  · simp
  · simp

theorem nstep_inv {q : σ} {P' B R : List Γ} {x : Γ} {m₁ : σ × ℕ × List Γ}
    (h : NStep M (q, (P' ++ B).length, P' ++ B ++ x :: R) m₁) :
    q ∉ M.accept ∧ ∃ q' g d, M.step q x = some (q', g, d) ∧
      m₁ = (q', pmv ((P' ++ B ++ g :: R).length - 1) (P' ++ B).length d, P' ++ B ++ g :: R) := by
  obtain ⟨hq, c, g, d, hc, hs, ht, hi⟩ := h
  have hc' : c = x := by
    simp at hc
    exact hc.symm
  subst hc'
  refine ⟨hq, m₁.1, g, d, hs, ?_⟩
  obtain ⟨q₁, i₁, t₁⟩ := m₁
  simp only at ht hi ⊢
  have ht' : t₁ = P' ++ B ++ g :: R := by
    rw [ht]; simp
  subst ht'
  rw [hi]
  simp only [List.length_append, List.length_cons]

theorem estep {st : St σ Γ} {o : Option (Option α)} {w : List (Option α)} {X : Z σ Γ}
    {γ : List (Z σ Γ)} {r : St σ Γ} {Ys : List (Z σ Γ)} (h : est M F₂ st o X = some (r, Ys)) :
    (E M F₂).Step (st, o.toList ++ w, X :: γ) (r, w, Ys ++ γ) :=
  PDA.Step.mk (by change (r, Ys) ∈ (est M F₂ st o X).toFinset; simp [h])

theorem estep_inv {c c' : PDA.Cfg (Option α) (St σ Γ) (Z σ Γ)} (h : (E M F₂).Step c c') :
    ∃ st o w X γ r Ys, est M F₂ st o X = some (r, Ys) ∧ c = (st, o.toList ++ w, X :: γ) ∧
      c' = (r, w, Ys ++ γ) := by
  obtain ⟨p, r, o, w, X, γ, Ys, hm, rfl, rfl⟩ := PDA.step_inv h
  change (r, Ys) ∈ (est M F₂ p o X).toFinset at hm
  rw [Option.mem_toFinset] at hm
  exact ⟨p, o, w, X, γ, r, Ys, hm, rfl, rfl⟩

theorem res_eq {W : Set (Ev σ)} {p : Option Γ} {en : Bool} {push : List (Z σ Γ)}
    {x : St σ Γ × List (Z σ Γ)} (h : res W p en push = some x) :
    ∃ o ∈ W, x = (.go o p en, push) := by
  unfold res pick at h
  split_ifs at h with hW
  · simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨_, hW.some_mem, h.symm⟩
  · simp at h

theorem res_ne {W : Set (Ev σ)} (hW : W.Nonempty) (p : Option Γ) (en : Bool)
    (push : List (Z σ Γ)) : ∃ o, res W p en push = some (.go o p en, push) := by
  unfold res pick
  rw [dite_eq_left_of_eq_true (eq_true hW)]
  exact ⟨_, rfl⟩

theorem tl_cons {e : Option α} {w : List (Option α)} (h : Tl (e :: w) false) : Tl w e.isNone := by
  obtain ⟨u, hu⟩ := h
  rcases u with _ | ⟨a, u⟩
  · simp only [List.map_nil, List.nil_append, List.cons.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    rfl
  · simp only [List.map_cons, List.cons_append, List.cons.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    exact ⟨u, rfl⟩

theorem tl_len {inp : List (Option α)} : ∀ {en : Bool}, Tl inp en →
    (en = true → inp = []) ∧ (en = false → 1 ≤ inp.length)
  | false, ⟨u, hu⟩ => ⟨by simp, fun _ => by rw [hu]; simp⟩
  | true, h => ⟨fun _ => h, by simp⟩

/-! ## Writing a frozen symbol after the top block -/

section Cases

variable (hT : TwoLimited M.toNLBA F₁ F₂)
include hT

theorem frozen_write {b : Option Γ} {s : Sm σ} {γ : List (Z σ Γ)} {P' B : List Γ}
    (hL : Lay M F₁ F₂ ((b, s) :: γ) P' B) {inp : List (Option α)} {en : Bool} (hen : Tl inp en)
    {m m₁ : σ × ℕ × List Γ} {q' : σ} {g : Γ} {d : Dir} (hg : g ∉ F₁ ∧ g ∉ F₂)
    (h1 : NStep M m m₁)
    (hm₁ : m₁ = (q', pmv ((P' ++ B ++ g :: inp.map (toG M)).length - 1) (P' ++ B).length d,
      P' ++ B ++ g :: inp.map (toG M)))
    {o : Ev σ} (ho : o ∈ fzw M s g d en q') :
    ∃ m', Rel M F₁ F₂ (.go o none en, inp, (b, catM M s (smM M [g])) :: γ) m' ∧
      TransGen (NStep M) m m' := by
  obtain ⟨hB, b', s', γ', he, hs⟩ := lay_frz hL
  cases he
  subst hs
  have hF : Frz F₁ F₂ (B ++ [g]) := frz_append hB fun x hx => by
    rw [List.mem_singleton.1 hx]; exact hg
  have hcat : catM M (smM M B) (smM M [g]) = smM M (B ++ [g]) := cat_sm B [g]
  rw [hcat]
  have hL' := lay_top hL hF (by simp)
  have ht : P' ++ (B ++ [g]) ++ rt M none inp = P' ++ B ++ g :: inp.map (toG M) := by
    simp [rt]
  obtain ⟨hl1, hl2⟩ := tl_len hen
  have key : ∀ j, o ∈ Out M.step M.accept (B ++ [g]) (q', j) →
      pos P' (P' ++ (B ++ [g]) ++ rt M none inp) j =
        pmv ((P' ++ B ++ g :: inp.map (toG M)).length - 1) (P' ++ B).length d →
      ∃ m', Rel M F₁ F₂ (.go o none en, inp, (b, smM M (B ++ [g])) :: γ) m' ∧
        TransGen (NStep M) m m' := by
    intro j hj hpos
    obtain ⟨m', hr, -, hrel⟩ := walk_rel hT hL' hen (p := none) (by simp) hj
    refine ⟨m', hrel, TransGen.head' (hm₁ ▸ h1) ?_⟩
    rw [hpos, ht] at hr
    exact hr
  cases d with
  | left =>
    have := wk_sm (δ := M.step) (acc := M.accept) B [g] (j := 0) (by omega) q'
    refine key B.length (by simpa [fzw, this] using ho) ?_
    rw [ht]; simp only [pos, pmv, List.length_append, List.length_cons, List.length_map]
    omega
  | stay =>
    have := wk_sm (δ := M.step) (acc := M.accept) (B ++ [g]) [] (j := 0) (by omega) q'
    refine key (B.length + 1) (by simpa [fzw, hcat, this] using ho) ?_
    rw [ht]; simp only [pos, pmv, List.length_append, List.length_cons, List.length_map]; omega
  | right =>
    have := wk_sm (δ := M.step) (acc := M.accept) (B ++ [g]) [] (j := if en then 0 else 1)
      (by split <;> omega) q'
    refine key (B.length + 1 + if en then 0 else 1) (by simpa [fzw, hcat, this] using ho) ?_
    rw [ht]
    cases en
    · have := hl2 rfl
      simp only [pos, pmv, List.length_append, List.length_cons, List.length_map,
        Bool.false_eq_true, ↓reduceIte]
      omega
    · have := hl1 rfl
      subst this
      simp only [pos, pmv, List.length_append, List.length_cons, List.length_map,
        List.length_nil, ↓reduceIte]
      omega

variable (M F₁ F₂) in
/-- The conclusion of `step_rel`: a matching run, nonempty or with a smaller rank. -/
def Prog (c c' : PDA.Cfg (Option α) (St σ Γ) (Z σ Γ)) (m : σ × ℕ × List Γ) : Prop :=
  ∃ m', Rel M F₁ F₂ c' m' ∧ (TransGen (NStep M) m m' ∨ (m' = m ∧ rank c' < rank c))

omit hT in
theorem prog_of_rtg {c c' : PDA.Cfg (Option α) (St σ Γ) (Z σ Γ)} {m m' : σ × ℕ × List Γ}
    (h : ReflTransGen (NStep M) m m') (hr : rank c' < rank c) (hR : Rel M F₁ F₂ c' m') :
    Prog M F₁ F₂ c c' m := by
  rcases reflTransGen_iff_eq_or_transGen.1 h with rfl | h
  · exact ⟨_, hR, Or.inr ⟨rfl, hr⟩⟩
  · exact ⟨m', hR, Or.inl h⟩

omit hT in
theorem out_zero {w : List Γ} {q : σ} (hq : q ∉ M.accept) {o : Ev σ}
    (ho : o ∈ Out M.step M.accept w (q, 0)) : ∃ q', o = .L q' := by
  have hst : ∀ c, ReflTransGen (WStep M.step M.accept w) (q, 0) c → c = (q, 0) := by
    intro c h
    rcases h.cases_head with h | ⟨_, hs, -⟩
    · exact h.symm
    · exact absurd hs.1 (by simp)
  cases o with
  | L q' => exact ⟨q', rfl⟩
  | R q' =>
    obtain ⟨-, h⟩ := ho
    have := hst _ h
    simp at this
  | A =>
    obtain ⟨c, h, hc⟩ := ho
    rw [hst _ h] at hc
    exact absurd hc hq

/-- **`fr`: the head reads a fresh cell.** -/
theorem fr_step {q : σ} {e : Option α} {w : List (Option α)} {X : Z σ Γ} {γ : List (Z σ Γ)}
    {r : St σ Γ} {Ys : List (Z σ Γ)} {m : σ × ℕ × List Γ}
    (hR : Rel M F₁ F₂ (.fr q, e :: w, X :: γ) m) (he : est M F₂ (.fr q) (some e) X = some (r, Ys)) :
    Prog M F₁ F₂ (.fr q, e :: w, X :: γ) (r, w, Ys ++ γ) m := by
  obtain ⟨P', B, hL, hTl, hq, rfl⟩ := hR
  obtain ⟨hB, b, s, γ', he', hs⟩ := lay_frz hL
  cases he'
  subst hs
  have hen := tl_cons hTl
  obtain ⟨hl1, hl2⟩ := tl_len hen
  have hrt : rt M none (e :: w) = toG M e :: w.map (toG M) := by simp [rt]
  rw [hrt]
  rcases hst : M.step q (toG M e) with _ | ⟨q', x, d⟩
  · simp [est, hst] at he
  have h1 := nstep_mk (P' := P') (B := B) (R := w.map (toG M)) hq hst
  simp only [est, hst] at he
  by_cases hx : x ∈ F₂
  · simp only [hx, ↓reduceIte] at he
    by_cases hd : d = .left
    · -- once-written, moving left: the cell becomes pending
      simp only [hd, ↓reduceIte] at he
      obtain ⟨o, ho, hx'⟩ := res_eq he
      cases hx'
      have hw := wk_sm (δ := M.step) (acc := M.accept) B [] (j := 0) (by omega) q'
      simp only [List.append_nil, Nat.add_zero] at hw
      obtain ⟨m', hr, -, hrel⟩ := walk_rel hT hL hen (p := some x) (by simpa using hx)
        (j := B.length) (by rw [← hw]; exact ho)
      refine ⟨m', by simpa using hrel, Or.inl (TransGen.head' h1 ?_)⟩
      have ht : P' ++ B ++ rt M (some x) w = P' ++ B ++ x :: w.map (toG M) := by simp [rt]
      rw [ht] at hr
      convert hr using 3
      subst hd
      simp only [pos, pmv, List.length_append, List.length_cons, List.length_map]
      omega
    · -- once-written, not moving left: push it
      simp only [hd, ↓reduceIte] at he
      obtain ⟨o, ho, hx'⟩ := res_eq he
      cases hx'
      have hL' := lay_push hL hx
      have hj1 : (if d = Dir.right ∧ e.isSome = true then 1 else 0) ≤ 1 := by split <;> omega
      have hw := wk_sm (δ := M.step) (acc := M.accept) ([] : List Γ) [] hj1 q'
      simp only [List.append_nil, List.length_nil, Nat.zero_add] at hw
      obtain ⟨m', hr, -, hrel⟩ := walk_rel hT hL' hen (p := none) (by simp)
        (by rw [← hw]; exact ho)
      refine ⟨m', by simpa using hrel, Or.inl (TransGen.head' h1 ?_)⟩
      have ht : P' ++ B ++ [x] ++ [] ++ rt M none w = P' ++ B ++ x :: w.map (toG M) := by
        simp [rt]
      rw [ht] at hr
      convert hr using 3
      simp only [pos, pmv, List.length_append, List.length_cons, List.length_map,
        List.length_nil]
      cases d with
      | left => exact absurd rfl hd
      | stay => simp
      | right =>
        rcases e with _ | a
        · have := hl1 rfl
          subst this
          simp
        · have := hl2 rfl
          simp only [Option.isSome_some, and_self, ↓reduceIte]
          omega
  · -- frozen
    simp only [hx, ↓reduceIte] at he
    obtain ⟨o, ho, hx'⟩ := res_eq he
    cases hx'
    obtain ⟨m', hrel, h⟩ := frozen_write hT hL hen
      ⟨hT.write_not_fresh (q := q) (g := toG M e) (x := (q', x, d)) hst, hx⟩ h1 rfl ho
    exact ⟨m', by simpa using hrel, Or.inl h⟩

omit hT in
/-- **`go A`: accept.** -/
theorem goA_step {p : Option Γ} {en : Bool} {w : List (Option α)} {X : Z σ Γ}
    {γ : List (Z σ Γ)} {m : σ × ℕ × List Γ} (hR : Rel M F₁ F₂ (.go .A p en, w, X :: γ) m) :
    Prog M F₁ F₂ (.go .A p en, w, X :: γ) (.yes, w, [X] ++ γ) m := by
  obtain ⟨P', B, -, -, -, hA, -⟩ := hR
  exact ⟨m, ⟨hA, by simp⟩, Or.inr ⟨rfl, by simp [rank]⟩⟩

omit hT in
/-- **`yes`: read the rest of the input.** -/
theorem yes_step {e : Option α} {w : List (Option α)} {X : Z σ Γ}
    {γ : List (Z σ Γ)} {m : σ × ℕ × List Γ} (hR : Rel M F₁ F₂ (.yes, e :: w, X :: γ) m) :
    Prog M F₁ F₂ (.yes, e :: w, X :: γ) (.yes, w, [X] ++ γ) m :=
  ⟨m, ⟨hR.1, by simp⟩, Or.inr ⟨rfl, by simp [rank]⟩⟩

/-- **`go (L q)` on the bottom block: the head stayed on `⊢`.** -/
theorem goL_bot {q : σ} {p : Option Γ} {en : Bool} {w : List (Option α)} {s : Sm σ}
    {γ : List (Z σ Γ)} {r : St σ Γ} {Ys : List (Z σ Γ)} {m : σ × ℕ × List Γ}
    (hR : Rel M F₁ F₂ (.go (.L q) p en, w, (none, s) :: γ) m)
    (he : est M F₂ (.go (.L q) p en) none (none, s) = some (r, Ys)) :
    Prog M F₁ F₂ (.go (.L q) p en, w, (none, s) :: γ) (r, w, Ys ++ γ) m := by
  obtain ⟨P', B, hL, hen, hp, ⟨rfl, hq⟩⟩ := hR
  obtain ⟨rfl, rfl⟩ := lay_none hL
  obtain ⟨hB, b', s', γ', hX, hs⟩ := lay_frz hL
  cases hX
  subst hs
  have hBne : 1 ≤ B.length := by simpa using lay_ne hL
  simp only [est] at he
  obtain ⟨o, ho, hx⟩ := res_eq he
  cases hx
  have hw := wk_sm (δ := M.step) (acc := M.accept) ([] : List Γ) B (j := 1) le_rfl q
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hw
  replace ho : o ∈ Out M.step M.accept B (q, 1) := by simpa [hw] using ho
  obtain ⟨m', hr, htg, hrel⟩ := walk_rel hT hL hen hp ho
  have hpos : pos [] ([] ++ B ++ rt M p w) 1 = ([] : List Γ).length - 1 := by simp [pos]
  rw [hpos] at hr htg
  by_cases hqa : q ∈ M.accept
  · cases out_acc hqa ho
    exact prog_of_rtg hr (by simp [rank]) (by simpa using hrel)
  · exact ⟨m', by simpa using hrel, Or.inl (htg le_rfl hBne hqa)⟩

/-- **`go (L q)` on a once-written cell: the machine rewrites it, it becomes frozen.** -/
theorem goL_some {q : σ} {p : Option Γ} {en : Bool} {w : List (Option α)} {a : Γ} {s : Sm σ}
    {γ : List (Z σ Γ)} {r : St σ Γ} {Ys : List (Z σ Γ)} {m : σ × ℕ × List Γ}
    (hR : Rel M F₁ F₂ (.go (.L q) p en, w, (some a, s) :: γ) m)
    (he : est M F₂ (.go (.L q) p en) none (some a, s) = some (r, Ys)) :
    Prog M F₁ F₂ (.go (.L q) p en, w, (some a, s) :: γ) (r, w, Ys ++ γ) m := by
  obtain ⟨P', B, hL, hen, hp, ⟨rfl, hq⟩⟩ := hR
  obtain ⟨hB, b', s', γ', hX, hs⟩ := lay_frz hL
  cases hX
  subst hs
  obtain ⟨ha, P'', B', rfl, hL'⟩ := lay_some hL
  have hq' : q ∉ M.accept := hq.resolve_right (by simp)
  simp only [est] at he
  obtain ⟨⟨q', g, d⟩, hst, hx⟩ := Option.map_eq_some_iff.1 he
  cases hx
  have h1 := nstep_mk (P' := P'') (B := B') (R := B ++ rt M p w) hq' hst
  have hg := hT.once q a (q', g, d) hst ha
  refine ⟨_, ⟨P'', B', B, hL', fun y hy => ?_, rfl, hen, hp, rfl⟩, Or.inl (.single ?_)⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact hg
    · exact hB y hy
  · convert h1 using 2
    · simp
    · simp

/-- **`mg`: merge the blocks around the frozen cell.** -/
theorem mg_step {q : σ} {g : Γ} {d : Dir} {s : Sm σ} {p : Option Γ} {en : Bool}
    {w : List (Option α)} {X : Z σ Γ} {γ : List (Z σ Γ)} {r : St σ Γ} {Ys : List (Z σ Γ)}
    {m : σ × ℕ × List Γ}
    (hR : Rel M F₁ F₂ (.mg q g d s p en, w, X :: γ) m)
    (he : est M F₂ (.mg q g d s p en) none X = some (r, Ys)) :
    Prog M F₁ F₂ (.mg q g d s p en, w, X :: γ) (r, w, Ys ++ γ) m := by
  obtain ⟨P', B', B, hL, hgB, rfl, hen, hp, rfl⟩ := hR
  obtain ⟨hB', b, s', γ', hX, hs'⟩ := lay_frz hL
  cases hX
  subst hs'
  simp only [est] at he
  obtain ⟨o, ho, hx⟩ := res_eq he
  cases hx
  have hcat : catM M (catM M (smM M B') (smM M [g])) (smM M B) = smM M (B' ++ [g] ++ B) := by
    rw [show catM M (smM M B') (smM M [g]) = smM M (B' ++ [g]) from cat_sm B' [g]]
    exact cat_sm (B' ++ [g]) B
  have hF : Frz F₁ F₂ (B' ++ [g] ++ B) := by
    rw [List.append_assoc]
    exact frz_append hB' (by simpa using hgB)
  have hL2 := lay_top hL hF (by simp)
  rw [hcat]
  have ht : P' ++ (B' ++ [g] ++ B) ++ rt M p w = P' ++ B' ++ (g :: B ++ rt M p w) := by simp
  have key : ∀ j, o ∈ Out M.step M.accept (B' ++ [g] ++ B) (q, j) →
      pos P' (P' ++ (B' ++ [g] ++ B) ++ rt M p w) j =
        pmv ((P' ++ B' ++ (g :: B ++ rt M p w)).length - 1) (P' ++ B').length d →
      Prog M F₁ F₂ (.mg q g d (smM M B) p en, w, (b, smM M B') :: γ)
        (.go o p en, w, [(b, smM M (B' ++ [g] ++ B))] ++ γ)
        (q, pmv ((P' ++ B' ++ (g :: B ++ rt M p w)).length - 1) (P' ++ B').length d,
          P' ++ B' ++ (g :: B ++ rt M p w)) := by
    intro j hj hpos
    obtain ⟨m', hr, -, hrel⟩ := walk_rel hT hL2 hen hp hj
    rw [hpos, ht] at hr
    refine prog_of_rtg hr ?_ (by simpa using hrel)
    cases o <;> simp [rank]
  cases d with
  | left =>
    have hw := wk_sm (δ := M.step) (acc := M.accept) B' (g :: B) (j := 0) (by omega) q
    have hc : catM M (smM M [g]) (smM M B) = smM M (g :: B) := cat_sm [g] B
    refine key B'.length (by simpa [mgw, hc, hw] using ho) ?_
    simp only [pos, pmv, List.length_append, List.length_cons, List.length_nil]
    omega
  | stay =>
    have hw := wk_sm (δ := M.step) (acc := M.accept) (B' ++ [g]) B (j := 0) (by omega) q
    have hc : catM M (smM M B') (smM M [g]) = smM M (B' ++ [g]) := cat_sm B' [g]
    refine key (B'.length + 1) (by simpa [mgw, hc, hw] using ho) ?_
    simp only [pos, pmv, List.length_append, List.length_cons, List.length_nil]
    omega
  | right =>
    have hw := wk_sm (δ := M.step) (acc := M.accept) (B' ++ [g]) B (j := 1) le_rfl q
    have hc : catM M (smM M B') (smM M [g]) = smM M (B' ++ [g]) := cat_sm B' [g]
    refine key (B'.length + 2) (by simpa [mgw, hc, hw] using ho) ?_
    simp only [pos, pmv, List.length_append, List.length_cons, List.length_nil]
    omega

/-- **`go (R q)` onto the pending cell: the machine rewrites it, it becomes frozen.** -/
theorem goR_some {q : σ} {x : Γ} {en : Bool} {w : List (Option α)} {X : Z σ Γ}
    {γ : List (Z σ Γ)} {r : St σ Γ} {Ys : List (Z σ Γ)} {m : σ × ℕ × List Γ}
    (hR : Rel M F₁ F₂ (.go (.R q) (some x) en, w, X :: γ) m)
    (he : est M F₂ (.go (.R q) (some x) en) none X = some (r, Ys)) :
    Prog M F₁ F₂ (.go (.R q) (some x) en, w, X :: γ) (r, w, Ys ++ γ) m := by
  obtain ⟨P', B, hL, hen, hp, ⟨rfl, hq⟩⟩ := hR
  obtain ⟨hB, b, s, γ', hX, hs⟩ := lay_frz hL
  cases hX
  subst hs
  have hx : x ∈ F₂ := hp x rfl
  have hrt : P' ++ B ++ rt M (some x) w = P' ++ B ++ x :: w.map (toG M) := by simp [rt]
  rw [hrt]
  have hmin : min (P' ++ B).length ((P' ++ B ++ x :: w.map (toG M)).length - 1) =
      (P' ++ B).length :=
    Nat.min_eq_left (by simp only [List.length_append, List.length_cons, List.length_map]; omega)
  rw [hmin]
  rcases hst : M.step q x with _ | ⟨q', g, d⟩
  · simp [est, hst] at he
  simp only [est, hst] at he
  obtain ⟨o, ho, hx'⟩ := res_eq he
  cases hx'
  have h1 := nstep_mk (P' := P') (B := B) (R := w.map (toG M)) hq hst
  obtain ⟨m', hrel, h⟩ := frozen_write hT hL hen (hT.once q x (q', g, d) hst hx) h1 rfl ho
  exact ⟨m', by simpa using hrel, Or.inl h⟩

omit hT in
/-- **`go (R q)` with nothing pending, before `⊣`: the head is on a fresh cell.** -/
theorem goR_fr {q : σ} {w : List (Option α)} {X : Z σ Γ}
    {γ : List (Z σ Γ)} {m : σ × ℕ × List Γ}
    (hR : Rel M F₁ F₂ (.go (.R q) none false, w, X :: γ) m) :
    Prog M F₁ F₂ (.go (.R q) none false, w, X :: γ) (.fr q, w, [X] ++ γ) m := by
  obtain ⟨P', B, hL, hen, -, ⟨rfl, hq⟩⟩ := hR
  have hw := (tl_len hen).2 rfl
  refine ⟨_, ⟨P', B, by simpa using hL, hen, hq, ?_⟩, Or.inr ⟨rfl, by simp [rank]⟩⟩
  simp only [rt, Option.toList_none, List.nil_append, List.length_append, List.length_map,
    Prod.mk.injEq, true_and, and_true]
  omega

/-- **`go (R q)` with nothing pending, after `⊣`: the head stayed on the last cell.** -/
theorem goR_end {q : σ} {w : List (Option α)} {X : Z σ Γ}
    {γ : List (Z σ Γ)} {r : St σ Γ} {Ys : List (Z σ Γ)} {m : σ × ℕ × List Γ}
    (hR : Rel M F₁ F₂ (.go (.R q) none true, w, X :: γ) m)
    (he : est M F₂ (.go (.R q) none true) none X = some (r, Ys)) :
    Prog M F₁ F₂ (.go (.R q) none true, w, X :: γ) (r, w, Ys ++ γ) m := by
  obtain ⟨P', B, hL, hen, hp, ⟨rfl, hq⟩⟩ := hR
  obtain ⟨hB, b, s, γ', hX, hs⟩ := lay_frz hL
  cases hX
  subst hs
  have hw : w = [] := (tl_len hen).1 rfl
  subst hw
  simp only [est] at he
  obtain ⟨o, ho, hx⟩ := res_eq he
  cases hx
  have hwk := wk_sm (δ := M.step) (acc := M.accept) B [] (j := 0) (by omega) q
  simp only [List.append_nil, Nat.add_zero] at hwk
  replace ho : o ∈ Out M.step M.accept B (q, B.length) := by simpa [hwk] using ho
  obtain ⟨m', hr, htg, hrel⟩ := walk_rel hT hL hen hp ho
  have hpos : pos P' (P' ++ B ++ rt M none []) B.length =
      min (P' ++ B).length ((P' ++ B ++ rt M none []).length - 1) := by
    simp only [pos, rt, List.length_append, Option.toList_none, List.map_nil, List.length_nil]
    omega
  rw [hpos] at hr htg
  rcases Nat.eq_zero_or_pos B.length with hB0 | hB0
  · have hB' : B = [] := List.length_eq_zero_iff.1 hB0
    subst hB'
    obtain ⟨q', rfl⟩ := out_zero hq (by simpa using ho)
    exact prog_of_rtg hr (by simp [rank]) (by simpa using hrel)
  · exact ⟨m', by simpa using hrel, Or.inl (htg hB0 le_rfl hq)⟩

/-- **Every move of `E` is matched by the machine.** -/
theorem step_rel {c c' : PDA.Cfg (Option α) (St σ Γ) (Z σ Γ)} {m : σ × ℕ × List Γ}
    (hR : Rel M F₁ F₂ c m) (hs : (E M F₂).Step c c') : Prog M F₁ F₂ c c' m := by
  obtain ⟨st, o, w, X, γ, r, Ys, he, rfl, rfl⟩ := estep_inv hs
  rcases o with _ | e
  · cases st with
    | fr q => simp [est] at he
    | yes => simp [est] at he
    | mg q g d s p en => exact mg_step hT hR he
    | go ev p en =>
      cases ev with
      | A =>
        simp only [est, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact goA_step hR
      | L q =>
        rcases X with ⟨_ | a, s⟩
        · exact goL_bot hT hR he
        · exact goL_some hT hR he
      | R q =>
        rcases p with _ | x
        · cases en
          · simp only [est, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact goR_fr hR
          · exact goR_end hT hR he
        · exact goR_some hT hR he
  · cases st with
    | fr q => exact fr_step hT hR he
    | yes =>
      simp only [est, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact yes_step hR
    | mg => simp [est] at he
    | go ev p en =>
      rcases X with ⟨_ | _, _⟩ <;> rcases ev with _ | _ | _ <;> rcases p with _ | _ <;>
        cases en <;> simp [est] at he

/-! ## Liveness -/

/-- Positions of the walk after writing a frozen symbol. -/
def jz (n : ℕ) (d : Dir) (en : Bool) : ℕ :=
  match d with
  | .left => n
  | .stay => n + 1
  | .right => n + 1 + if en then 0 else 1

omit hT in
theorem jz_le (n : ℕ) (d : Dir) (en : Bool) : jz n d en ≤ n + 2 := by
  cases d <;> simp only [jz] <;> try omega
  split <;> omega

omit hT in
theorem fzw_eq (B : List Γ) (x : Γ) (d : Dir) (en : Bool) (q : σ) :
    fzw M (smM M B) x d en q = Out M.step M.accept (B ++ [x]) (q, jz B.length d en) := by
  have hcat : catM M (smM M B) (smM M [x]) = smM M (B ++ [x]) := cat_sm B [x]
  cases d with
  | left => simpa [fzw, jz] using wk_sm (δ := M.step) (acc := M.accept) B [x] (j := 0) (by omega) q
  | stay =>
    simpa [fzw, jz, hcat] using
      wk_sm (δ := M.step) (acc := M.accept) (B ++ [x]) [] (j := 0) (by omega) q
  | right =>
    have := wk_sm (δ := M.step) (acc := M.accept) (B ++ [x]) [] (j := if en then 0 else 1)
      (by split <;> omega) q
    simp only [List.append_nil, List.length_append, List.length_singleton] at this
    simp only [fzw, jz, hcat]
    exact this

omit hT in
theorem fzw_pos {P' B : List Γ} {x : Γ} {d : Dir} {inp : List (Option α)} {en : Bool}
    (hen : Tl inp en) :
    pos P' (P' ++ B ++ x :: inp.map (toG M)) (jz B.length d en) =
      pmv ((P' ++ B ++ x :: inp.map (toG M)).length - 1) (P' ++ B).length d := by
  obtain ⟨hl1, hl2⟩ := tl_len hen
  cases d with
  | left => simp only [jz, pos, pmv, List.length_append, List.length_cons, List.length_map]; omega
  | stay => simp only [jz, pos, pmv, List.length_append, List.length_cons, List.length_map]; omega
  | right =>
    cases en
    · have := hl2 rfl
      simp only [jz, pos, pmv, List.length_append, List.length_cons, List.length_map,
        Bool.false_eq_true, ↓reduceIte]
      omega
    · have := hl1 rfl
      subst this
      simp only [jz, pos, pmv, List.length_append, List.length_cons, List.length_map,
        List.length_nil, ↓reduceIte]
      omega

/-- Positions of the walk after a merge. -/
def jm (n : ℕ) : Dir → ℕ
  | .left => n
  | .stay => n + 1
  | .right => n + 2

omit hT in
theorem mgw_eq (B' : List Γ) (g : Γ) (d : Dir) (B : List Γ) (q : σ) :
    mgw M (smM M B') g d (smM M B) q =
      Out M.step M.accept (B' ++ [g] ++ B) (q, jm B'.length d) := by
  have hc1 : catM M (smM M [g]) (smM M B) = smM M (g :: B) := cat_sm [g] B
  have hc2 : catM M (smM M B') (smM M [g]) = smM M (B' ++ [g]) := cat_sm B' [g]
  cases d with
  | left =>
    simpa [mgw, jm, hc1] using
      wk_sm (δ := M.step) (acc := M.accept) B' (g :: B) (j := 0) (by omega) q
  | stay =>
    simpa [mgw, jm, hc2] using
      wk_sm (δ := M.step) (acc := M.accept) (B' ++ [g]) B (j := 0) (by omega) q
  | right =>
    simpa [mgw, jm, hc2] using
      wk_sm (δ := M.step) (acc := M.accept) (B' ++ [g]) B (j := 1) le_rfl q

omit hT in
theorem mgw_pos {P' B' B R : List Γ} {g : Γ} {d : Dir} :
    pos P' (P' ++ B' ++ (g :: B ++ R)) (jm B'.length d) =
      pmv ((P' ++ B' ++ (g :: B ++ R)).length - 1) (P' ++ B').length d := by
  cases d <;> simp only [jm, pos, pmv, List.length_append, List.length_cons] <;> omega

omit hT in
theorem nstep_of_reach {m ma : σ × ℕ × List Γ} (hq : m.1 ∉ M.accept)
    (hm : ReflTransGen (NStep M) m ma) (ha : ma.1 ∈ M.accept) :
    ∃ m₁, NStep M m m₁ ∧ ReflTransGen (NStep M) m₁ ma := by
  rcases hm.cases_head with rfl | ⟨m₁, h, hr⟩
  · exact absurd ha hq
  · exact ⟨m₁, h, hr⟩

omit hT in
theorem frz_one {g : Γ} (h : g ∉ F₁ ∧ g ∉ F₂) : Frz F₁ F₂ [g] := fun x hx => by
  rw [List.mem_singleton.1 hx]; exact h

omit hT in
theorem frz_nil : Frz F₁ F₂ ([] : List Γ) := fun _ h => absurd h List.not_mem_nil

omit hT in
theorem ex_step {st : St σ Γ} {o : Option (Option α)} {w : List (Option α)} {X : Z σ Γ}
    {γ : List (Z σ Γ)} (h : ∃ r, est M F₂ st o X = some r) :
    ∃ c', (E M F₂).Step (st, o.toList ++ w, X :: γ) c' := by
  obtain ⟨⟨r, Ys⟩, h⟩ := h
  exact ⟨_, estep h⟩

/-- **`fr` can move** while the machine can accept. -/
theorem live_fr {q : σ} {inp : List (Option α)} {stk : List (Z σ Γ)} {m ma : σ × ℕ × List Γ}
    (hR : Rel M F₁ F₂ (.fr q, inp, stk) m) (hm : ReflTransGen (NStep M) m ma)
    (ha : ma.1 ∈ M.accept) : ∃ c', (E M F₂).Step (.fr q, inp, stk) c' := by
  obtain ⟨P', B, hL, hTl, hq, rfl⟩ := hR
  obtain ⟨hB, b, s, γ, rfl, rfl⟩ := lay_frz hL
  obtain ⟨e, w, rfl⟩ : ∃ e w, inp = e :: w := by
    obtain ⟨u, rfl⟩ := hTl
    cases u <;> simp
  have hen := tl_cons hTl
  obtain ⟨hl1, hl2⟩ := tl_len hen
  refine ex_step (o := some e) (w := w) ?_
  have hrt : rt M none (e :: w) = toG M e :: w.map (toG M) := by simp [rt]
  rw [hrt] at hm
  obtain ⟨m₁, h1, hm₁⟩ := nstep_of_reach hq hm ha
  obtain ⟨-, q', x, d, hst, rfl⟩ := nstep_inv h1
  simp only [est, hst]
  by_cases hx : x ∈ F₂
  · simp only [hx, ↓reduceIte]
    by_cases hd : d = .left
    · simp only [hd, ↓reduceIte]
      subst hd
      have hW : (wkM M (smM M B) (smM M []) 0 q').Nonempty := by
        have hw := wk_sm (δ := M.step) (acc := M.accept) B [] (j := 0) (by omega) q'
        simp only [List.append_nil, Nat.add_zero] at hw
        rw [show wkM M (smM M B) (smM M []) 0 q' = Out M.step M.accept B (q', B.length) from hw]
        refine walk_ne hT hB (P' := P') (R := rt M (some x) w) ha (by omega) ?_
        have ht : P' ++ B ++ rt M (some x) w = P' ++ B ++ x :: w.map (toG M) := by simp [rt]
        have hpos : pos P' (P' ++ B ++ rt M (some x) w) B.length =
            pmv ((P' ++ B ++ x :: w.map (toG M)).length - 1) (P' ++ B).length .left := by
          rw [ht]
          simp only [pos, pmv, List.length_append, List.length_cons, List.length_map]
          omega
        rw [hpos, ht]
        exact hm₁
      obtain ⟨o, h⟩ := res_ne hW (some x) e.isNone [(b, smM M B)]
      exact ⟨_, h⟩
    · simp only [hd, ↓reduceIte]
      have hj1 : (if d = Dir.right ∧ e.isSome = true then 1 else 0) ≤ 1 := by split <;> omega
      have hW : (wkM M (smM M []) (smM M []) (if d = Dir.right ∧ e.isSome = true then 1 else 0)
          q').Nonempty := by
        have hw := wk_sm (δ := M.step) (acc := M.accept) ([] : List Γ) [] hj1 q'
        simp only [List.append_nil, List.length_nil, Nat.zero_add] at hw
        rw [show wkM M (smM M []) (smM M []) _ q' = _ from hw]
        refine walk_ne hT frz_nil (P' := P' ++ B ++ [x]) (R := rt M none w) ha (by simpa using hj1)
          ?_
        have ht : P' ++ B ++ [x] ++ [] ++ rt M none w = P' ++ B ++ x :: w.map (toG M) := by
          simp [rt]
        have hpos : pos (P' ++ B ++ [x]) (P' ++ B ++ [x] ++ [] ++ rt M none w)
            (if d = Dir.right ∧ e.isSome = true then 1 else 0) =
            pmv ((P' ++ B ++ x :: w.map (toG M)).length - 1) (P' ++ B).length d := by
          rw [ht]
          simp only [pos, pmv, List.length_append, List.length_cons, List.length_map,
            List.length_nil]
          cases d with
          | left => exact absurd rfl hd
          | stay => simp
          | right =>
            rcases e with _ | a
            · have := hl1 rfl
              subst this
              simp
            · have := hl2 rfl
              simp only [Option.isSome_some, and_self, ↓reduceIte]
              omega
        rw [hpos, ht]
        exact hm₁
      obtain ⟨o, h⟩ := res_ne hW none e.isNone [(some x, smM M []), (b, smM M B)]
      exact ⟨_, h⟩
  · simp only [hx, ↓reduceIte]
    have hg : x ∉ F₁ ∧ x ∉ F₂ :=
      ⟨hT.write_not_fresh (q := q) (g := toG M e) (x := (q', x, d)) hst, hx⟩
    have hW : (fzw M (smM M B) x d e.isNone q').Nonempty := by
      rw [fzw_eq]
      refine walk_ne hT (frz_append hB (frz_one hg)) (P' := P') (R := rt M none w) ha
        (j := jz B.length d e.isNone) (by simpa using jz_le B.length d e.isNone) ?_
      have ht : P' ++ (B ++ [x]) ++ rt M none w = P' ++ B ++ x :: w.map (toG M) := by simp [rt]
      rw [ht, fzw_pos hen]
      exact hm₁
    obtain ⟨o, h⟩ := res_ne hW none e.isNone [(b, catM M (smM M B) (smM M [x]))]
    exact ⟨_, h⟩

/-- **`go` can move** while the machine can accept. -/
theorem live_go {o : Ev σ} {p : Option Γ} {en : Bool} {inp : List (Option α)}
    {stk : List (Z σ Γ)} {m ma : σ × ℕ × List Γ}
    (hR : Rel M F₁ F₂ (.go o p en, inp, stk) m) (hm : ReflTransGen (NStep M) m ma)
    (ha : ma.1 ∈ M.accept) : ∃ c', (E M F₂).Step (.go o p en, inp, stk) c' := by
  obtain ⟨P', B, hL, hen, hp, hG⟩ := hR
  obtain ⟨hB, b, s, γ, rfl, rfl⟩ := lay_frz hL
  refine ex_step (o := none) (w := inp) ?_
  cases o with
  | A => exact ⟨_, rfl⟩
  | L q =>
    obtain ⟨rfl, hq⟩ := hG
    rcases b with _ | a
    · obtain ⟨rfl, rfl⟩ := lay_none hL
      have hW : (wkM M (smM M []) (smM M B) 1 q).Nonempty := by
        have hw := wk_sm (δ := M.step) (acc := M.accept) ([] : List Γ) B (j := 1) le_rfl q
        simp only [List.nil_append, List.length_nil, Nat.zero_add] at hw
        rw [show wkM M (smM M []) (smM M B) 1 q = Out M.step M.accept B (q, 1) from hw]
        refine walk_ne hT hB (P' := []) (R := rt M p inp) ha (by omega) ?_
        have hpos : pos [] ([] ++ B ++ rt M p inp) 1 = ([] : List Γ).length - 1 := by
          simp [pos]
        rw [hpos]
        exact hm
      obtain ⟨o, h⟩ := res_ne hW p en [(none, smM M B)]
      exact ⟨_, h⟩
    · obtain ⟨-, P'', B', rfl, -⟩ := lay_some hL
      have hq' : q ∉ M.accept := hq.resolve_right (by simp)
      have ht : P'' ++ B' ++ [a] ++ B ++ rt M p inp = P'' ++ B' ++ a :: (B ++ rt M p inp) := by
        simp
      have hi : (P'' ++ B' ++ [a]).length - 1 = (P'' ++ B').length := by simp
      rw [ht, hi] at hm
      obtain ⟨m₁, h1, -⟩ := nstep_of_reach hq' hm ha
      obtain ⟨-, q', g, d, hst, -⟩ := nstep_inv h1
      exact ⟨(.mg q' g d (smM M B) p en, []), by simp [est, hst]⟩
  | R q =>
    obtain ⟨rfl, hq⟩ := hG
    rcases p with _ | x
    · cases en
      · exact ⟨_, rfl⟩
      · have hw : inp = [] := (tl_len hen).1 rfl
        subst hw
        have hW : (wkM M (smM M B) (smM M []) 0 q).Nonempty := by
          have hwk := wk_sm (δ := M.step) (acc := M.accept) B [] (j := 0) (by omega) q
          simp only [List.append_nil, Nat.add_zero] at hwk
          rw [show wkM M (smM M B) (smM M []) 0 q = Out M.step M.accept B (q, B.length) from hwk]
          refine walk_ne hT hB (P' := P') (R := rt M none []) ha (by omega) ?_
          have hpos : pos P' (P' ++ B ++ rt M none []) B.length =
              min (P' ++ B).length ((P' ++ B ++ rt M none []).length - 1) := by
            simp only [pos, rt, List.length_append, Option.toList_none, List.map_nil,
              List.length_nil]
            omega
          rw [hpos]
          exact hm
        obtain ⟨o, h⟩ := res_ne hW none true [(b, smM M B)]
        exact ⟨_, h⟩
    · have hx : x ∈ F₂ := hp x rfl
      have hrt : P' ++ B ++ rt M (some x) inp = P' ++ B ++ x :: inp.map (toG M) := by simp [rt]
      have hmin : min (P' ++ B).length ((P' ++ B ++ x :: inp.map (toG M)).length - 1) =
          (P' ++ B).length :=
        Nat.min_eq_left (by
          simp only [List.length_append, List.length_cons, List.length_map]; omega)
      rw [hrt, hmin] at hm
      obtain ⟨m₁, h1, hm₁⟩ := nstep_of_reach hq hm ha
      obtain ⟨-, q', g, d, hst, rfl⟩ := nstep_inv h1
      have hg := hT.once q x (q', g, d) hst hx
      have hW : (fzw M (smM M B) g d en q').Nonempty := by
        rw [fzw_eq]
        refine walk_ne hT (frz_append hB (frz_one hg)) (P' := P') (R := rt M none inp) ha
          (j := jz B.length d en) (by simpa using jz_le B.length d en) ?_
        have ht : P' ++ (B ++ [g]) ++ rt M none inp = P' ++ B ++ g :: inp.map (toG M) := by
          simp [rt]
        rw [ht, fzw_pos hen]
        exact hm₁
      obtain ⟨o, h⟩ := res_ne hW none en [(b, catM M (smM M B) (smM M [g]))]
      exact ⟨_, by simp only [est, hst]; exact h⟩

/-- **`mg` can move** while the machine can accept. -/
theorem live_mg {q : σ} {g : Γ} {d : Dir} {s : Sm σ} {p : Option Γ} {en : Bool}
    {inp : List (Option α)} {stk : List (Z σ Γ)} {m ma : σ × ℕ × List Γ}
    (hR : Rel M F₁ F₂ (.mg q g d s p en, inp, stk) m) (hm : ReflTransGen (NStep M) m ma)
    (ha : ma.1 ∈ M.accept) : ∃ c', (E M F₂).Step (.mg q g d s p en, inp, stk) c' := by
  obtain ⟨P', B', B, hL, hgB, rfl, hen, hp, rfl⟩ := hR
  obtain ⟨hB', b, s', γ, rfl, rfl⟩ := lay_frz hL
  refine ex_step (o := none) (w := inp) ?_
  have hF : Frz F₁ F₂ (B' ++ [g] ++ B) := by
    rw [List.append_assoc]
    exact frz_append hB' (by simpa using hgB)
  have hW : (mgw M (smM M B') g d (smM M B) q).Nonempty := by
    rw [mgw_eq]
    refine walk_ne hT hF (P' := P') (R := rt M p inp) ha (j := jm B'.length d)
      (by cases d <;> simp only [jm, List.length_append, List.length_singleton] <;> omega) ?_
    have ht : P' ++ (B' ++ [g] ++ B) ++ rt M p inp = P' ++ B' ++ (g :: B ++ rt M p inp) := by
      simp
    rw [ht, mgw_pos]
    exact hm
  obtain ⟨o, h⟩ := res_ne hW p en [(b, catM M (catM M (smM M B') (smM M [g])) (smM M B))]
  exact ⟨_, h⟩

/-- **Liveness.** While the machine can still accept, `E` can move, unless it has accepted and
read all its input. -/
theorem live {c : PDA.Cfg (Option α) (St σ Γ) (Z σ Γ)} {m ma : σ × ℕ × List Γ}
    (hR : Rel M F₁ F₂ c m) (hm : ReflTransGen (NStep M) m ma) (ha : ma.1 ∈ M.accept)
    (hc : ¬ (c.1 = .yes ∧ c.2.1 = [])) : ∃ c', (E M F₂).Step c c' := by
  obtain ⟨st, inp, stk⟩ := c
  cases st with
  | fr q => exact live_fr hT hR hm ha
  | go o p en => exact live_go hT hR hm ha
  | mg q g d s p en => exact live_mg hT hR hm ha
  | yes =>
    obtain ⟨-, hstk⟩ := hR
    obtain ⟨X, γ, rfl⟩ := List.exists_cons_of_ne_nil hstk
    rcases inp with _ | ⟨e, w⟩
    · exact absurd ⟨rfl, rfl⟩ hc
    · exact ex_step (o := some e) (w := w) ⟨_, rfl⟩

end Cases

/-! ## Acceptance -/

variable (M) in
/-- The machine accepts from `m` after exactly `n` steps. -/
inductive AccIn : ℕ → σ × ℕ × List Γ → Prop
  | done {m : σ × ℕ × List Γ} : m.1 ∈ M.accept → AccIn 0 m
  | step {n : ℕ} {m m₁ : σ × ℕ × List Γ} : NStep M m m₁ → AccIn n m₁ → AccIn (n + 1) m

theorem accIn_of_rtg {m ma : σ × ℕ × List Γ} (h : ReflTransGen (NStep M) m ma)
    (ha : ma.1 ∈ M.accept) : ∃ n, AccIn M n m := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .done ha⟩
  | head hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step hs hn⟩

theorem AccIn.reach {n : ℕ} {m : σ × ℕ × List Γ} (h : AccIn M n m) :
    ∃ ma, ReflTransGen (NStep M) m ma ∧ ma.1 ∈ M.accept := by
  induction h with
  | done ha => exact ⟨_, .refl, ha⟩
  | step hs _ ih =>
    obtain ⟨ma, hr, ha⟩ := ih
    exact ⟨ma, .head hs hr, ha⟩

theorem AccIn.next {n : ℕ} {m m₁ : σ × ℕ × List Γ} (h : AccIn M n m) (hs : NStep M m m₁) :
    ∃ n', n = n' + 1 ∧ AccIn M n' m₁ := by
  cases h with
  | done ha => exact absurd ha hs.1
  | step hs' hn =>
    rw [nstep_det hs hs']
    exact ⟨_, rfl, hn⟩

theorem AccIn.tg {n : ℕ} {m m' : σ × ℕ × List Γ} (h : AccIn M n m) (ht : TransGen (NStep M) m m') :
    ∃ n' < n, AccIn M n' m' := by
  induction ht with
  | single hs =>
    obtain ⟨n', rfl, hn⟩ := h.next hs
    exact ⟨n', by omega, hn⟩
  | tail _ hs ih =>
    obtain ⟨n', hlt, hn⟩ := ih
    obtain ⟨n'', rfl, hn'⟩ := hn.next hs
    exact ⟨n'', by omega, hn'⟩

section Main

variable (hT : TwoLimited M.toNLBA F₁ F₂)
include hT

/-- **Soundness**: runs of `E` are matched by runs of the machine. -/
theorem sound {c c' : PDA.Cfg (Option α) (St σ Γ) (Z σ Γ)} (h : ReflTransGen (E M F₂).Step c c')
    {m : σ × ℕ × List Γ} (hR : Rel M F₁ F₂ c m) :
    ∃ m', ReflTransGen (NStep M) m m' ∧ Rel M F₁ F₂ c' m' := by
  induction h with
  | refl => exact ⟨m, .refl, hR⟩
  | tail _ hs ih =>
    obtain ⟨m₁, h₁, hR₁⟩ := ih
    obtain ⟨m₂, hR₂, hp⟩ := step_rel hT hR₁ hs
    rcases hp with hp | ⟨rfl, -⟩
    · exact ⟨m₂, h₁.trans hp.to_reflTransGen, hR₂⟩
    · exact ⟨m₂, h₁, hR₂⟩

/-- **Completeness**: if the machine accepts, `E` reaches `yes` and reads all its input. -/
theorem complete : ∀ n {c : PDA.Cfg (Option α) (St σ Γ) (Z σ Γ)} {m : σ × ℕ × List Γ},
    AccIn M n m → Rel M F₁ F₂ c m → ∃ γ, ReflTransGen (E M F₂).Step c (.yes, [], γ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro c
    induction hk : rank c using Nat.strong_induction_on generalizing c with
    | _ k ihk =>
      intro m hA hR
      by_cases hc : c.1 = .yes ∧ c.2.1 = []
      · obtain ⟨st, inp, stk⟩ := c
        obtain ⟨h1, h2⟩ := hc
        simp only at h1 h2
        subst h1 h2
        exact ⟨stk, .refl⟩
      obtain ⟨ma, hm, ha⟩ := hA.reach
      obtain ⟨c', hs⟩ := live hT hR hm ha hc
      obtain ⟨m', hR', hp⟩ := step_rel hT hR hs
      rcases hp with htg | ⟨rfl, hr⟩
      · obtain ⟨n', hn', hA'⟩ := hA.tg htg
        obtain ⟨γ, h⟩ := ihn n' hn' hA' hR'
        exact ⟨γ, .head hs h⟩
      · obtain ⟨γ, h⟩ := ihk (rank c') (hk ▸ hr) rfl hA hR'
        exact ⟨γ, .head hs h⟩

/-- The initial configurations are related. -/
theorem rel_init (w : List α) :
    Rel M F₁ F₂ ((E M F₂).start, w.map some ++ [none], [(E M F₂).bottom]) (M.start, 0, initL M w) :=
  ⟨[], [M.lmark], ⟨rfl, by simp, frz_one hT.lmark_frozen, rfl⟩, ⟨w, rfl⟩, by simp,
    ⟨by simp [initL, rt], Or.inr rfl⟩⟩

/-- **`E` accepts the language of the machine.** -/
theorem mem_accF (w : List α) : w ∈ (E M F₂).accF {St.yes} ↔ w ∈ M.accepts := by
  rw [accepts_iff]
  constructor
  · rintro ⟨q, γ, rfl, h⟩
    obtain ⟨m', hm', hR⟩ := sound hT h (rel_init hT w)
    exact ⟨m', hm', hR.1⟩
  · rintro ⟨ma, hm, ha⟩
    obtain ⟨n, hn⟩ := accIn_of_rtg hm ha
    obtain ⟨γ, h⟩ := complete hT n hn (rel_init hT w)
    exact ⟨.yes, γ, rfl, h⟩

end Main

/-- **M1 (Pighizzini–Pisoni).** Two-limited DLBAs accept only deterministic context-free
languages. -/
theorem tldcsl_subset_dcfle : TLDCSL α ⊆ DCFLe α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, F₁, F₂, hT, rfl⟩
  exact ⟨St σ Γ, Z σ Γ, inferInstance, inferInstance, E M F₂, {St.yes}, det, Set.ext (mem_accF hT)⟩

end Automata.CFG.TwoLim

namespace Automata.TwoWay

/-- **At the two-limited level, nondeterminism strictly helps.** The language
`{aⁿbⁿ} ∪ {aⁿb²ⁿ}` is accepted by a two-limited NLBA (`lw_tlcsl`), but by no two-limited DLBA:
those accept only deterministic context-free languages (`tldcsl_subset_dcfle`), and this
language is not one (`lw_not_dcfl`). -/
theorem twoLimitedSep : TwoLimitedSep :=
  twoLimitedSep_iff.2 ⟨Witness.Lw, Witness.lw_tlcsl,
    fun h => CFG.NotDCFL.lw_not_dcfl (CFG.TwoLim.tldcsl_subset_dcfle h)⟩

end Automata.TwoWay
