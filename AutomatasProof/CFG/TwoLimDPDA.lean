/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.CFG.Block
import AutomatasProof.CFG.NotDCFL
import AutomatasProof.LBA.TwoWay.TwoLimited
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Prod

/-!
# M1: two-limited DLBAs are deterministic pushdown automata

**Theorem (`tldcsl_subset_dcfle`, Pighizzini–Pisoni).** Every language of a two-limited DLBA is
accepted by a deterministic PDA with endmarker. With `lw_tlcsl` and `lw_not_dcfl` this gives
**`twoLimitedSep`**: at the two-limited level, nondeterminism strictly helps.

## The construction

On a two-limited machine the visited part of the tape is `⊢ B₀ a₁ B₁ … a_k B_k`, where the
`aᵢ` are once-written cells and the `Bᵢ` are frozen blocks (never written again). The head can
only reach `a_{k-1}` after freezing `a_k`, so the `aᵢ` behave like a stack. Possibly one more
once-written cell lies right of the head (the last one written, when the machine moved left
from it): it is kept in the finite control (`pend`).

The PDA `E` stores `(aᵢ, summary of Bᵢ)` on its stack (`Block.sm`). A walk of the head inside a
frozen block is one move of `E`, computed from summaries alone (`Block.wk`). When `a_k` is
frozen, the blocks `B_{k-1} a_k B_k` merge (`Block.cat`).

## The proof

* `Rel` relates the configurations of `E` and of the machine (on a list tape, `NStep`).
* `step_rel`: every move of `E` is matched by a run of the machine (soundness).
* `live`: while the machine can still accept, `E` can move. Since the machine is
  deterministic, `E` then reaches its accepting state (`complete`).
-/

namespace Automata.CFG.TwoLim

open Relation Automata.LBA Automata.TwoWay Block

variable {α Γ σ : Type} (M : DLBA α Γ σ)

/-! ## The machine on a list tape -/

/-- An input symbol (or `⊣`) as a tape symbol. -/
def toG (o : Option α) : Γ := o.elim M.rmark M.embed

/-- **One step of the machine**, stopping in accepting states. -/
def NStep (a b : σ × ℕ × List Γ) : Prop :=
  a.1 ∉ M.accept ∧ ∃ c g d, a.2.2[a.2.1]? = some c ∧ M.step a.1 c = some (b.1, g, d) ∧
    b.2.2 = a.2.2.set a.2.1 g ∧ b.2.1 = pmv (a.2.2.length - 1) a.2.1 d

/-- The initial tape. -/
def initL (w : List α) : List Γ := M.lmark :: (w.map some ++ [none]).map (toG M)

/-- A configuration on a list tape. -/
def ab {n : ℕ} (c : Config Γ σ n) : σ × ℕ × List Γ := (c.1, c.2.1, List.ofFn c.2.2)

variable {M}

theorem nstep_det {a b b' : σ × ℕ × List Γ} (h : NStep M a b) (h' : NStep M a b') : b = b' := by
  obtain ⟨-, c, g, d, hc, hs, ht, hi⟩ := h
  obtain ⟨-, c', g', d', hc', hs', ht', hi'⟩ := h'
  have := hc.symm.trans hc'
  cases this
  rw [hs] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
  obtain ⟨h1, rfl, rfl⟩ := hs'
  exact Prod.ext h1 (Prod.ext (hi.trans hi'.symm) (ht.trans ht'.symm))

/-- A run of a deterministic step relation to a terminal configuration continues through the
unique successor. -/
theorem rtg_next {m m₁ m₂ : σ × ℕ × List Γ} (h : ReflTransGen (NStep M) m m₂)
    (h1 : NStep M m m₁) (h2 : m₂.1 ∈ M.accept) : ReflTransGen (NStep M) m₁ m₂ := by
  rcases h.cases_head with rfl | ⟨x, hx, hr⟩
  · exact absurd h2 h1.1
  · rwa [nstep_det h1 hx]

theorem ofFn_update {k : ℕ} (f : Fin k → Γ) (i : Fin k) (g : Γ) :
    List.ofFn (Function.update f i g) = (List.ofFn f).set i g := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_ofFn, List.getElem_set, Function.update_apply]
  by_cases h : (i : ℕ) = j
  · simp [h, Fin.ext_iff]
  · simp [h, Fin.ext_iff, Ne.symm h]

theorem ofFn_get {k : ℕ} (f : Fin k → Γ) (i : Fin k) : (List.ofFn f)[(i : ℕ)]? = some (f i) := by
  rw [List.getElem?_eq_getElem (by simp)]
  simp

theorem next_nstep {n : ℕ} {c c' : Config Γ σ n} (hq : c.1 ∉ M.accept)
    (h : M.toNLBA.Next c c') : NStep M (ab c) (ab c') := by
  obtain ⟨q', g', d, hs, rfl⟩ := h
  refine ⟨hq, c.2.2 c.2.1, g', d, ofFn_get _ _, hs, ?_, ?_⟩
  · simp only [ab, ofFn_update]
  · simp only [ab, List.length_ofFn, move_val]
    rfl

theorem nstep_next {n : ℕ} {c : Config Γ σ n} {m' : σ × ℕ × List Γ} (h : NStep M (ab c) m') :
    ∃ c', M.toNLBA.Next c c' ∧ ab c' = m' := by
  obtain ⟨-, x, g, d, hx, hs, ht, hi⟩ := h
  have hx' : x = c.2.2 c.2.1 := by
    rw [show (ab c).2.2[(ab c).2.1]? = _ from ofFn_get c.2.2 c.2.1] at hx
    exact (Option.some.inj hx).symm
  subst hx'
  refine ⟨(m'.1, move c.2.1 d, Function.update c.2.2 c.2.1 g), ⟨m'.1, g, d, hs, rfl⟩, ?_⟩
  obtain ⟨q', i', t'⟩ := m'
  simp only [ab, List.length_ofFn] at ht hi ⊢
  rw [ofFn_update, move_val, ht, hi]
  rfl

theorem ofFn_initTape (w : List α) : List.ofFn (M.toNLBA.initTape w) = initL M w := by
  apply List.ext_getElem (by simp [initL])
  intro j h1 h2
  rw [List.getElem_ofFn, initTape_eq]
  rcases j with _ | j
  · rfl
  · simp only [initL, List.getElem_cons_succ, List.getElem_map, cell, Nat.add_one_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel]
    simp only [List.length_ofFn] at h1
    rcases Nat.lt_or_ge j w.length with hj | hj
    · rw [List.getElem?_eq_getElem hj, List.getElem_append_left (by simpa using hj)]
      simp [toG]; rfl
    · rw [List.getElem?_eq_none hj, List.getElem_append_right (by simpa using hj)]
      simp [toG]; rfl

/-- **Acceptance on the list tape.** -/
theorem accepts_iff (w : List α) : w ∈ M.accepts ↔
    ∃ m, ReflTransGen (NStep M) (M.start, 0, initL M w) m ∧ m.1 ∈ M.accept := by
  have h0 : ab (M.toNLBA.init w) = (M.start, 0, initL M w) := by
    simp only [ab, NLBA.init, ofFn_initTape]
    rfl
  constructor
  · rintro ⟨c, hc, hacc⟩
    have key : ∀ c, ReflTransGen M.toNLBA.Next (M.toNLBA.init w) c →
        (∃ m, ReflTransGen (NStep M) (M.start, 0, initL M w) m ∧ m.1 ∈ M.accept) ∨
          ReflTransGen (NStep M) (M.start, 0, initL M w) (ab c) := by
      intro c hc
      induction hc with
      | refl => exact Or.inr (h0 ▸ .refl)
      | @tail b c _ hn ih =>
        rcases ih with h | h
        · exact Or.inl h
        · by_cases hb : b.1 ∈ M.accept
          · exact Or.inl ⟨_, h, hb⟩
          · exact Or.inr (h.tail (next_nstep hb hn))
    rcases key c hc with h | h
    · exact h
    · exact ⟨_, h, hacc⟩
  · rintro ⟨m, hm, hacc⟩
    have key : ∀ m, ReflTransGen (NStep M) (M.start, 0, initL M w) m →
        ∃ c, ReflTransGen M.toNLBA.Next (M.toNLBA.init w) c ∧ ab c = m := by
      intro m hm
      induction hm with
      | refl => exact ⟨_, .refl, h0⟩
      | tail _ hn ih =>
        obtain ⟨c, hc, rfl⟩ := ih
        obtain ⟨c', hc', rfl⟩ := nstep_next hn
        exact ⟨c', hc.tail hc', rfl⟩
    obtain ⟨c, hc, rfl⟩ := key m hm
    exact ⟨c, hc, hacc⟩

/-! ## The pushdown automaton -/

/-- Stack symbols: a once-written cell (or the bottom, `none`) and the summary of the frozen
block after it. -/
abbrev Z (σ Γ : Type) : Type := Option Γ × Sm σ

/-- States of the PDA:
* `fr q`: the head is on the first unvisited cell, in state `q`;
* `go o p en`: a walk in the top block ended with outcome `o`;
* `mg q g d s p en`: the top once-written cell was just frozen to `g`, the head moved `d`;
  the summary of the block after it is `s`;
* `yes`: the machine has accepted.

`p` is the pending once-written cell, `en` records that `⊣` was read. -/
inductive St (σ Γ : Type)
  | fr (q : σ)
  | go (o : Ev σ) (p : Option Γ) (en : Bool)
  | mg (q : σ) (g : Γ) (d : Dir) (s : Sm σ) (p : Option Γ) (en : Bool)
  | yes

variable (M)

/-- Summaries for the machine `M`. -/
abbrev smM (w : List Γ) : Sm σ := sm M.step M.accept w

/-- Walks from summaries. -/
noncomputable abbrev wkM (s t : Sm σ) (j : ℕ) (q : σ) : Set (Ev σ) := wk M.step M.accept s t j q

/-- Concatenation of summaries. -/
noncomputable abbrev catM (s t : Sm σ) : Sm σ := cat M.step M.accept s t

open Classical in
/-- Some outcome, if there is one. -/
noncomputable def pick (W : Set (Ev σ)) : Option (Ev σ) :=
  if h : W.Nonempty then some h.some else none

/-- Go on with some outcome of `W`. -/
noncomputable def res (W : Set (Ev σ)) (p : Option Γ) (en : Bool) (push : List (Z σ Γ)) :
    Option (St σ Γ × List (Z σ Γ)) :=
  (pick W).map fun o => (.go o p en, push)

/-- The walk after writing the frozen symbol `x` at the end of the top block (summary `s`). -/
noncomputable def fzw (s : Sm σ) (x : Γ) (d : Dir) (en : Bool) (q : σ) : Set (Ev σ) :=
  match d with
  | .left => wkM M s (smM M [x]) 0 q
  | .stay => wkM M (catM M s (smM M [x])) (smM M []) 0 q
  | .right => wkM M (catM M s (smM M [x])) (smM M []) (if en then 0 else 1) q

/-- The walk after freezing the top once-written cell to `g`, between blocks with summaries
`s'` and `s`. -/
noncomputable def mgw (s' : Sm σ) (g : Γ) (d : Dir) (s : Sm σ) (q : σ) : Set (Ev σ) :=
  match d with
  | .left => wkM M s' (catM M (smM M [g]) s) 0 q
  | .stay => wkM M (catM M s' (smM M [g])) s 0 q
  | .right => wkM M (catM M s' (smM M [g])) s 1 q

variable (F₂ : Set Γ)

open Classical in
/-- **The moves of the PDA.** -/
noncomputable def est : St σ Γ → Option (Option α) → Z σ Γ → Option (St σ Γ × List (Z σ Γ))
  | .fr q, some o, (b, s) =>
    match M.step q (toG M o) with
    | none => none
    | some (q', x, d) =>
      if x ∈ F₂ then
        if d = .left then res (wkM M s (smM M []) 0 q') (some x) o.isNone [(b, s)]
        else res (wkM M (smM M []) (smM M []) (if d = .right ∧ o.isSome then 1 else 0) q')
          none o.isNone [(some x, smM M []), (b, s)]
      else res (fzw M s x d o.isNone q') none o.isNone [(b, catM M s (smM M [x]))]
  | .yes, some _, X => some (.yes, [X])
  | .go .A _ _, none, X => some (.yes, [X])
  | .go (.L q) p en, none, (none, s) => res (wkM M (smM M []) s 1 q) p en [(none, s)]
  | .go (.L q) p en, none, (some a, s) =>
    (M.step q a).map fun y => (.mg y.1 y.2.1 y.2.2 s p en, [])
  | .mg q g d s p en, none, (b, s') =>
    res (mgw M s' g d s q) p en [(b, catM M (catM M s' (smM M [g])) s)]
  | .go (.R q) (some x) en, none, (b, s) =>
    match M.step q x with
    | none => none
    | some (q', g, d) => res (fzw M s g d en q') none en [(b, catM M s (smM M [g]))]
  | .go (.R q) none false, none, X => some (.fr q, [X])
  | .go (.R q) none true, none, (b, s) => res (wkM M s (smM M []) 0 q) none true [(b, s)]
  | _, _, _ => none

/-- **The PDA.** -/
noncomputable def E : PDA (Option α) (St σ Γ) (Z σ Γ) where
  start := .go (.L M.start) none false
  bottom := (none, smM M [M.lmark])
  step q o X := (est M F₂ q o X).toFinset

variable {M F₂}

/-- Reading states never move without input, and the others never read. -/
theorem est_excl (q : St σ Γ) (a : Option α) (X : Z σ Γ) :
    est M F₂ q (some a) X = none ∨ est M F₂ q none X = none := by
  rcases X with ⟨_ | _, _⟩ <;> cases q with
  | fr => exact Or.inr rfl
  | yes => exact Or.inr rfl
  | go o p en => left; rcases o with _ | _ | _ <;> rcases p with _ | _ <;> cases en <;> rfl
  | mg => exact Or.inl rfl

/-- **The PDA is deterministic.** -/
theorem det : (E M F₂).Det := by
  intro c d d' h h'
  obtain ⟨p, r, o, w, X, γ, Ys, hm, hc, rfl⟩ := PDA.step_inv h
  obtain ⟨p', r', o', w', X', γ', Ys', hm', hc', rfl⟩ := PDA.step_inv h'
  rw [hc] at hc'
  simp only [Prod.mk.injEq, List.cons.injEq] at hc'
  obtain ⟨rfl, hw, rfl, rfl⟩ := hc'
  change (r, Ys) ∈ (est M F₂ p o X).toFinset at hm
  change (r', Ys') ∈ (est M F₂ p o' X).toFinset at hm'
  rw [Option.mem_toFinset] at hm hm'
  have ho : o = o' ∧ w = w' := by
    rcases o with _ | a <;> rcases o' with _ | a'
    · exact ⟨rfl, by simpa using hw⟩
    · rcases est_excl p a' X with h1 | h1
      · rw [h1] at hm'; simp at hm'
      · rw [h1] at hm; simp at hm
    · rcases est_excl p a X with h1 | h1
      · rw [h1] at hm; simp at hm
      · rw [h1] at hm'; simp at hm'
    · simp only [Option.toList_some, List.singleton_append, List.cons.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := ho
  rw [Option.mem_def] at hm hm'
  rw [hm] at hm'
  cases hm'
  rfl

/-! ### Finiteness -/

/-- `Dir` as `Fin 3`. -/
def dcode : Dir → Fin 3
  | .left => 0
  | .stay => 1
  | .right => 2

instance : Finite Dir :=
  Finite.of_injective dcode (by intro a b h; cases a <;> cases b <;> simp_all [dcode])

/-- `Ev σ` as a sum. -/
def ecode : Ev σ → σ ⊕ σ ⊕ Unit
  | .L q => .inl q
  | .R q => .inr (.inl q)
  | .A => .inr (.inr ())

instance [Finite σ] : Finite (Ev σ) :=
  Finite.of_injective ecode (by intro a b h; cases a <;> cases b <;> simp_all [ecode])

/-- `St σ Γ` as a sum. -/
def scode : St σ Γ →
    σ ⊕ (Ev σ × Option Γ × Bool) ⊕ (σ × Γ × Dir × Sm σ × Option Γ × Bool) ⊕ Unit
  | .fr q => .inl q
  | .go o p en => .inr (.inl (o, p, en))
  | .mg q g d s p en => .inr (.inr (.inl (q, g, d, s, p, en)))
  | .yes => .inr (.inr (.inr ()))

instance [Finite σ] [Finite Γ] : Finite (St σ Γ) :=
  Finite.of_injective scode (by intro a b h; cases a <;> cases b <;> simp_all [scode])

/-! ## The layout of the tape -/

variable (M) (F₁ F₂ : Set Γ)

/-- Frozen cells. -/
def Frz (B : List Γ) : Prop := ∀ g ∈ B, g ∉ F₁ ∧ g ∉ F₂

/-- **The stack describes the visited tape** `P' ++ B`, where `B` is the top block. -/
def Lay : List (Z σ Γ) → List Γ → List Γ → Prop
  | [(none, s)], P', B => P' = [] ∧ B ≠ [] ∧ Frz F₁ F₂ B ∧ smM M B = s
  | (some a, s) :: rest, P', B => Frz F₁ F₂ B ∧ smM M B = s ∧ a ∈ F₂ ∧
      ∃ P'' B', P' = P'' ++ B' ++ [a] ∧ Lay rest P'' B'
  | _, _, _ => False

/-- The tape position of position `p` of the block that starts after `P'`. -/
def pos (P' t : List Γ) (p : ℕ) : ℕ := min (P'.length + p - 1) (t.length - 1)

/-- Where the head is after a walk with outcome `o`. -/
def GoPos (o : Ev σ) (P' B t : List Γ) (m : σ × ℕ × List Γ) : Prop :=
  match o with
  | .L q => m = (q, P'.length - 1, t) ∧ (q ∉ M.accept ∨ P' = [])
  | .R q => m = (q, min (P' ++ B).length (t.length - 1), t) ∧ q ∉ M.accept
  | .A => m.1 ∈ M.accept ∧ m.2.2 = t

variable {M F₁ F₂}

theorem set_self {t : List Γ} {i : ℕ} {c : Γ} (h : t[i]? = some c) : t.set i c = t := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self hi

section Walk

variable (hT : TwoLimited M.toNLBA F₁ F₂) {P' B R : List Γ} (hB : Frz F₁ F₂ B)
include hT hB

/-- **A step of the walk on a frozen block is a step of the machine.** -/
theorem wstep_nstep {a b : σ × ℕ} (h : WStep M.step M.accept B a b) :
    NStep M (a.1, pos P' (P' ++ B ++ R) a.2, P' ++ B ++ R)
      (b.1, pos P' (P' ++ B ++ R) b.2, P' ++ B ++ R) := by
  obtain ⟨h1, hq, c, g, d, hc, hs, hb⟩ := h
  obtain ⟨hlt, hcB⟩ := List.getElem?_eq_some_iff.1 hc
  obtain ⟨hc1, hc2⟩ := hB c (hcB ▸ List.getElem_mem hlt)
  have hg : g = c := hT.frozen a.1 c (b.1, g, d) hs hc1 hc2
  subst hg
  have hpos : pos P' (P' ++ B ++ R) a.2 = P'.length + (a.2 - 1) := by
    simp only [pos, List.length_append]; omega
  have hget : (P' ++ B ++ R)[P'.length + (a.2 - 1)]? = some g := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hlt]
    exact hc
  refine ⟨hq, g, g, d, by rw [hpos]; exact hget, hs, ?_, ?_⟩
  · simp only
    rw [hpos, set_self hget]
  · simp only [pos, List.length_append] at hpos ⊢
    rw [hb]
    cases d <;> simp only [dmv, pmv] <;> omega

theorem rtg_lift {a b : σ × ℕ} (h : ReflTransGen (WStep M.step M.accept B) a b) :
    ReflTransGen (NStep M) (a.1, pos P' (P' ++ B ++ R) a.2, P' ++ B ++ R)
      (b.1, pos P' (P' ++ B ++ R) b.2, P' ++ B ++ R) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (wstep_nstep hT hB hs)

theorem tg_lift {a b : σ × ℕ} (h : TransGen (WStep M.step M.accept B) a b) :
    TransGen (NStep M) (a.1, pos P' (P' ++ B ++ R) a.2, P' ++ B ++ R)
      (b.1, pos P' (P' ++ B ++ R) b.2, P' ++ B ++ R) := by
  induction h with
  | single hs => exact .single (wstep_nstep hT hB hs)
  | tail _ hs ih => exact ih.tail (wstep_nstep hT hB hs)

/-- A step of the machine inside a frozen block is a step of the walk. -/
theorem nstep_wstep {q : σ} {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ B.length)
    {m₁ : σ × ℕ × List Γ} (h : NStep M (q, pos P' (P' ++ B ++ R) p, P' ++ B ++ R) m₁) :
    ∃ p', WStep M.step M.accept B (q, p) (m₁.1, p') ∧
      m₁ = (m₁.1, pos P' (P' ++ B ++ R) p', P' ++ B ++ R) := by
  have h' := h
  obtain ⟨hq, c, g, d, hc, hs, -, -⟩ := h
  have hpos : pos P' (P' ++ B ++ R) p = P'.length + (p - 1) := by
    simp only [pos, List.length_append]; omega
  simp only [hpos] at hc
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega)] at hc
  have hw : WStep M.step M.accept B (q, p) (m₁.1, dmv p d) := ⟨hp1, hq, c, g, d, hc, hs, rfl⟩
  exact ⟨_, hw, nstep_det h' (wstep_nstep hT hB hw)⟩

theorem tg_of_ne {a b : σ × ℕ} (h : ReflTransGen (WStep M.step M.accept B) a b) (hne : b ≠ a) :
    TransGen (NStep M) (a.1, pos P' (P' ++ B ++ R) a.2, P' ++ B ++ R)
      (b.1, pos P' (P' ++ B ++ R) b.2, P' ++ B ++ R) :=
  tg_lift hT hB ((reflTransGen_iff_eq_or_transGen.1 h).resolve_left hne)

/-- **A walk outcome is reached by the machine.** -/
theorem walk_out {q : σ} {p : ℕ} {o : Ev σ} (ho : o ∈ Out M.step M.accept B (q, p)) :
    ∃ m', ReflTransGen (NStep M) (q, pos P' (P' ++ B ++ R) p, P' ++ B ++ R) m' ∧
      (1 ≤ p → p ≤ B.length → q ∉ M.accept →
        TransGen (NStep M) (q, pos P' (P' ++ B ++ R) p, P' ++ B ++ R) m') ∧
      GoPos M o P' B (P' ++ B ++ R) m' := by
  cases o with
  | L q' =>
    obtain ⟨hq', h⟩ := ho
    refine ⟨_, rtg_lift hT hB h, fun h1 _ _ => tg_of_ne hT hB h (by simp; omega), ?_, Or.inl hq'⟩
    simp only [pos, List.length_append]
    congr 2; omega
  | R q' =>
    obtain ⟨hq', h⟩ := ho
    refine ⟨_, rtg_lift hT hB h, fun _ h2 _ => tg_of_ne hT hB h (by simp; omega), ?_, hq'⟩
    simp only [pos, List.length_append]
    congr 2
  | A =>
    obtain ⟨c', h, hc'⟩ := ho
    exact ⟨_, rtg_lift hT hB h,
      fun _ _ hq => tg_of_ne hT hB h (fun h' => hq (by rw [h'] at hc'; exact hc')), hc', rfl⟩

omit hT hB in
theorem out_head {a b : σ × ℕ} (h : WStep M.step M.accept B a b) {o : Ev σ}
    (ho : o ∈ Out M.step M.accept B b) : o ∈ Out M.step M.accept B a := by
  cases o with
  | L q => exact ⟨ho.1, .head h ho.2⟩
  | R q => exact ⟨ho.1, .head h ho.2⟩
  | A => obtain ⟨c, hc, h'⟩ := ho; exact ⟨c, .head h hc, h'⟩

/-- **If the machine accepts, the walk has an outcome.** -/
theorem walk_live {m : σ × ℕ × List Γ} (hm : m.1 ∈ M.accept) :
    ∀ {q : σ} {p : ℕ}, p ≤ B.length + 1 →
      ReflTransGen (NStep M) (q, pos P' (P' ++ B ++ R) p, P' ++ B ++ R) m →
      (Out M.step M.accept B (q, p)).Nonempty := by
  intro q p hp h
  generalize hc : ((q, pos P' (P' ++ B ++ R) p, P' ++ B ++ R) : σ × ℕ × List Γ) = c at h
  induction h using ReflTransGen.head_induction_on generalizing q p with
  | refl =>
    subst hc
    exact ⟨.A, (q, p), .refl, hm⟩
  | head hs hr ih =>
    subst hc
    by_cases hq : q ∈ M.accept
    · exact ⟨.A, (q, p), .refl, hq⟩
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; exact ⟨.L q, hq, .refl⟩
    by_cases hl : p = B.length + 1
    · subst hl; exact ⟨.R q, hq, .refl⟩
    obtain ⟨p', hw, he⟩ := nstep_wstep hT hB h0 (by omega) hs
    have hp' : p' ≤ B.length + 1 := by
      obtain ⟨-, -, _, _, d, -, -, hb⟩ := hw
      simp only at hb
      cases d <;> simp only [dmv] at hb <;> omega
    obtain ⟨o, ho⟩ := ih hp' he.symm
    exact ⟨o, out_head hw ho⟩

end Walk

end Automata.CFG.TwoLim
