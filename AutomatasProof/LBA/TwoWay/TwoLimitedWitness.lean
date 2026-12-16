/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.TwoWay.TwoLimited
import Mathlib.Tactic.DeriveFintype

/-!
# B2 (i): a two-limited NLBA for `{aⁿbⁿ} ∪ {aⁿb²ⁿ}`

Over `Bool` (`a = false`, `b = true`), `Lw = {aⁿbᶜⁿ | n ∈ ℕ, c ∈ {1, 2}}`. This is the classic
context-free language that no deterministic pushdown automaton accepts: a deterministic
machine reading the `b`s cannot know whether to match one or two per `a`.

**Theorem (`lw_tlcsl`).** `Lw` is accepted by a two-limited NLBA (`WM`, `twoLimited`,
`accepts_WM`).

## The machine

The machine first **guesses** `c` (the mode `m`, `true` for `c = 2`). Then it uses the cells as
a stack, and each cell changes at most twice (fresh → once-written → frozen):

* scan the `a`s, writing `a1` ("unmatched", once-written);
* for each `b` (in mode 2, for each pair: the first becomes the frozen `bP`), write `b1`, walk
  left over frozen cells to the nearest `a1` and freeze it (`a2`), then walk right back to
  `b1` and freeze it (`b2`);
* at `⊣`, walk left to `⊢` over frozen cells: an `a1` left over blocks the run.

Every walk crosses only frozen cells, so it does not touch them: this is what makes the
machine two-limited.

## The proof

* **Soundness** (`inv_reach`): an invariant `Inv` describes the tape in each state by the
  shape `Sh w T p i j pend`. The first `p` cells hold `a`s, `i` of which are matched, the next
  `j` hold processed `b`s, and `pend` marks a pending `b1`.
* **Completeness** (`complete`): explicit runs, built from the same one-move lemmas (`tr_*`)
  and walks over frozen cells.
-/

namespace Automata.TwoWay.Witness

open Automata.LBA Relation

/-- Tape symbols. -/
inductive Sym
  | lm
  | rm
  | a
  | b
  | a1
  | b1
  | a2
  | b2
  | bP
  deriving DecidableEq, Fintype

/-- States; `m = true` is the guess `c = 2`. -/
inductive St
  | start
  | scanA (m : Bool)
  | nxt (m : Bool)
  | snd
  | goL (m : Bool)
  | goR (m : Bool)
  | chk
  | acc
  deriving DecidableEq, Fintype

/-- Frozen symbols that walks cross. -/
def fz : Sym → Bool
  | .a2 | .b2 | .bP => true
  | _ => false

/-- Frozen `b`s. -/
def fzB : Sym → Bool
  | .b2 | .bP => true
  | _ => false

theorem fz_of_fzB {g : Sym} (h : fzB g = true) : fz g = true := by
  cases g <;> simp_all [fzB, fz]

/-- Letters on the tape. -/
def emb : Bool → Sym
  | false => .a
  | true => .b

/-- The move on a fresh `b`. -/
def bMove : Bool → List (St × Sym × Dir)
  | false => [(.goL false, .b1, .left)]
  | true => [(.snd, .bP, .right)]

/-- The moves. -/
def stepL : St → Sym → List (St × Sym × Dir)
  | .start, .lm => [(.scanA false, .lm, .right), (.scanA true, .lm, .right)]
  | .scanA m, .a => [(.scanA m, .a1, .right)]
  | .scanA m, .b => bMove m
  | .scanA _, .rm => [(.chk, .rm, .left)]
  | .nxt m, .b => bMove m
  | .nxt _, .rm => [(.chk, .rm, .left)]
  | .snd, .b => [(.goL true, .b1, .left)]
  | .goL m, g => if g = .a1 then [(.goR m, .a2, .right)]
      else if fz g then [(.goL m, g, .left)] else []
  | .goR m, g => if g = .b1 then [(.nxt m, .b2, .right)]
      else if fz g then [(.goR m, g, .right)] else []
  | .chk, g => if g = .lm then [(.acc, .lm, .stay)] else if fz g then [(.chk, g, .left)] else []
  | _, _ => []

/-- **The two-limited NLBA.** -/
def WM : NLBA Bool Sym St where
  embed := emb
  lmark := .lm
  rmark := .rm
  step q g := {x | x ∈ stepL q g}
  start := .start
  accept := {.acc}

/-- The witness language `{aⁿbⁿ} ∪ {aⁿb²ⁿ}`. -/
def Lw : Set (List Bool) :=
  {w | ∃ p c, (c = 1 ∨ c = 2) ∧ w = List.replicate p false ++ List.replicate (c * p) true}

/-! ## Two-limited -/

theorem key1 : ∀ q g, ∀ x ∈ stepL q g, g ∈ [Sym.a, .b] → x.2.1 ∉ [Sym.a, .b] := by
  decide

theorem key2 : ∀ q g, ∀ x ∈ stepL q g,
    g ∈ [Sym.a1, .b1] → x.2.1 ∉ [Sym.a, .b] ∧ x.2.1 ∉ [Sym.a1, .b1] := by
  decide

theorem key3 : ∀ q g, ∀ x ∈ stepL q g, g ∉ [Sym.a, .b] → g ∉ [Sym.a1, .b1] → x.2.1 = g := by
  decide

/-- **`WM` is two-limited.** -/
theorem twoLimited : TwoLimited WM {.a, .b} {.a1, .b1} where
  disj := by
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> simp at hy
  lmark_frozen := by simp [WM]
  fresh q g x hx hg := by
    have := key1 q g x hx (by simpa using hg)
    simpa using this
  once q g x hx hg := by
    have := key2 q g x hx (by simpa using hg)
    simpa using this
  frozen q g x hx h1 h2 := key3 q g x hx (by simpa using h1) (by simpa using h2)

/-! ## The shape of the tape -/

section Shape

variable (w : List Bool)

/-- The letter in cell `k` (cells `1 … |w|`). -/
def wl (k : ℕ) : Bool := w.getD (k - 1) false

/-- What cell `k` holds in the shape `(p, i, j, pend)`. -/
def cellOK (p i j : ℕ) (pend : Bool) (k : ℕ) (g : Sym) : Prop :=
  if k = 0 then g = .lm
  else if k ≤ p - i then g = .a1
  else if k ≤ p then g = .a2
  else if k < p + j then fzB g = true
  else if k = p + j then (if pend then g = .b1 else fzB g = true)
  else if k ≤ w.length then g = emb (wl w k)
  else g = .rm

/-- **The shape:** `p` `a`s of which the last `i` are matched, then `j` processed `b`s (the last
one pending if `pend`), then the untouched rest. -/
structure Sh (T : Fin (w.length + 2) → Sym) (p i j : ℕ) (pend : Bool) : Prop where
  pj : p + j ≤ w.length
  ip : i ≤ p
  pd : pend = true → 0 < j
  wa : ∀ k, 1 ≤ k → k ≤ p → wl w k = false
  wb : ∀ k, p < k → k ≤ p + j → wl w k = true
  cell : ∀ k : Fin (w.length + 2), cellOK w p i j pend k (T k)

variable {w} {T : Fin (w.length + 2) → Sym} {p i j : ℕ} {pend : Bool}

theorem c_lm (hs : Sh w T p i j pend) (k : Fin (w.length + 2)) (hk : (k : ℕ) = 0) :
    T k = .lm := by
  have := hs.cell k
  simp only [cellOK, hk, ↓reduceIte] at this
  exact this

theorem c_a1 (hs : Sh w T p i j pend) (k : Fin (w.length + 2)) (h1 : 1 ≤ (k : ℕ))
    (h2 : (k : ℕ) ≤ p - i) : T k = .a1 := by
  have := hs.cell k
  simp only [cellOK] at this
  split_ifs at this <;> first | exact this | omega

theorem c_fz (hs : Sh w T p i j pend) (k : Fin (w.length + 2)) (h1 : p - i < (k : ℕ))
    (h2 : (k : ℕ) ≤ p + j) (h3 : ¬ (pend = true ∧ (k : ℕ) = p + j)) : fz (T k) = true := by
  have := hs.cell k
  simp only [cellOK] at this
  split_ifs at this <;> first | omega | (rw [this]; rfl) | exact fz_of_fzB this | simp_all

theorem c_b1 (hs : Sh w T p i j pend) (k : Fin (w.length + 2)) (hp : pend = true)
    (hk : (k : ℕ) = p + j) : T k = .b1 := by
  have hc := hs.cell k
  have := hs.pd hp
  simp only [cellOK] at hc
  split_ifs at hc <;> omega

theorem c_fresh (hs : Sh w T p i j pend) (k : Fin (w.length + 2)) (h1 : p + j < (k : ℕ))
    (h2 : (k : ℕ) ≤ w.length) : T k = emb (wl w k) := by
  have := hs.cell k
  simp only [cellOK] at this
  split_ifs at this <;> first | exact this | omega

theorem c_rm (hs : Sh w T p i j pend) (k : Fin (w.length + 2)) (hk : (k : ℕ) = w.length + 1) :
    T k = .rm := by
  have hc := hs.cell k
  have := hs.pj
  simp only [cellOK] at hc
  split_ifs at hc <;> first | exact hc | omega

theorem emb_a {x : Bool} (h : emb x = .a) : x = false := by cases x <;> simp_all [emb]

theorem emb_b {x : Bool} (h : emb x = .b) : x = true := by cases x <;> simp_all [emb]

/-- Updating one cell of a shape. -/
theorem sh_upd (hs : Sh w T p i j pend) (k : Fin (w.length + 2)) (g : Sym) {p' i' j' : ℕ}
    {pend' : Bool} (h1 : p' + j' ≤ w.length) (h2 : i' ≤ p') (h3 : pend' = true → 0 < j')
    (h4 : ∀ k, 1 ≤ k → k ≤ p' → wl w k = false) (h5 : ∀ k, p' < k → k ≤ p' + j' → wl w k = true)
    (hk : cellOK w p' i' j' pend' k g)
    (hoff : ∀ k' : ℕ, k' ≠ k → ∀ g, cellOK w p i j pend k' g → cellOK w p' i' j' pend' k' g) :
    Sh w (Function.update T k g) p' i' j' pend' where
  pj := h1
  ip := h2
  pd := h3
  wa := h4
  wb := h5
  cell k' := by
    by_cases hk' : k' = k
    · subst hk'; simpa using hk
    · rw [Function.update_of_ne hk']
      exact hoff k' (fun e => hk' (Fin.ext e)) _ (hs.cell k')

/-! ### The one-cell changes -/

/-- Scan an `a`. -/
theorem tr_a (hs : Sh w T p 0 0 false) (k : Fin (w.length + 2)) (hk : (k : ℕ) = p + 1)
    (hT : T k = .a) : Sh w (Function.update T k .a1) (p + 1) 0 0 false := by
  have hkn : (k : ℕ) ≤ w.length := by
    by_contra hc
    have := c_rm hs k (by have := k.isLt; omega)
    rw [this] at hT; cases hT
  have hw : wl w (p + 1) = false := by
    rw [c_fresh hs k (by omega) hkn, hk] at hT; exact emb_a hT
  refine sh_upd hs k .a1 (by omega) (by omega) (by simp) ?_ (by intro k h1 h2; omega) ?_ ?_
  · intro k' h1 h2
    rcases Nat.lt_or_ge k' (p + 1) with h | h
    · exact hs.wa k' h1 (by omega)
    · rw [show k' = p + 1 by omega]; exact hw
  · simp only [cellOK]; split_ifs <;> omega
  · intro k' hk' g hc
    simp only [cellOK] at hc ⊢
    split_ifs at hc ⊢ <;> first | exact hc | omega

/-- A fresh `b` becomes the pending `b1`. -/
theorem tr_b1 (hs : Sh w T p i j false) (k : Fin (w.length + 2)) (hk : (k : ℕ) = p + j + 1)
    (hT : T k = .b) : Sh w (Function.update T k .b1) p i (j + 1) true := by
  have hkn : (k : ℕ) ≤ w.length := by
    by_contra hc
    have := c_rm hs k (by have := k.isLt; omega)
    rw [this] at hT; cases hT
  have hw : wl w (p + j + 1) = true := by
    rw [c_fresh hs k (by omega) hkn, hk] at hT; exact emb_b hT
  have := hs.ip
  refine sh_upd hs k .b1 (by omega) hs.ip (by simp) hs.wa ?_ ?_ ?_
  · intro k' h1 h2
    rcases Nat.lt_or_ge k' (p + j + 1) with h | h
    · exact hs.wb k' h1 (by omega)
    · rw [show k' = p + j + 1 by omega]; exact hw
  · simp only [cellOK]; split_ifs <;> omega
  · intro k' hk' g hc
    simp only [cellOK] at hc ⊢
    split_ifs at hc ⊢ <;> first | exact hc | omega | simp_all

/-- A fresh `b` becomes the frozen `bP` (the first of a pair). -/
theorem tr_bP (hs : Sh w T p i j false) (k : Fin (w.length + 2)) (hk : (k : ℕ) = p + j + 1)
    (hT : T k = .b) : Sh w (Function.update T k .bP) p i (j + 1) false := by
  have hkn : (k : ℕ) ≤ w.length := by
    by_contra hc
    have := c_rm hs k (by have := k.isLt; omega)
    rw [this] at hT; cases hT
  have hw : wl w (p + j + 1) = true := by
    rw [c_fresh hs k (by omega) hkn, hk] at hT; exact emb_b hT
  have := hs.ip
  refine sh_upd hs k .bP (by omega) hs.ip (by simp) hs.wa ?_ ?_ ?_
  · intro k' h1 h2
    rcases Nat.lt_or_ge k' (p + j + 1) with h | h
    · exact hs.wb k' h1 (by omega)
    · rw [show k' = p + j + 1 by omega]; exact hw
  · simp only [cellOK]; split_ifs <;> first | rfl | omega
  · intro k' hk' g hc
    simp only [cellOK] at hc ⊢
    split_ifs at hc ⊢ <;> first | exact hc | omega | simp_all

/-- Match: the nearest `a1` becomes `a2`. -/
theorem tr_a2 (hs : Sh w T p i j true) (k : Fin (w.length + 2)) (hk : (k : ℕ) = p - i)
    (hk1 : 1 ≤ (k : ℕ)) : Sh w (Function.update T k .a2) p (i + 1) j true := by
  have := hs.ip
  have := hs.pd rfl
  refine sh_upd hs k .a2 hs.pj (by omega) hs.pd hs.wa hs.wb ?_ ?_
  · simp only [cellOK]; split_ifs <;> omega
  · intro k' hk' g hc
    simp only [cellOK] at hc ⊢
    split_ifs at hc ⊢ <;> first | exact hc | omega

/-- The pending `b1` becomes `b2`. -/
theorem tr_b2 (hs : Sh w T p i j true) (k : Fin (w.length + 2)) (hk : (k : ℕ) = p + j) :
    Sh w (Function.update T k .b2) p i j false := by
  have := hs.ip
  have := hs.pd rfl
  refine sh_upd hs k .b2 hs.pj hs.ip (by simp) hs.wa hs.wb ?_ ?_
  · simp only [cellOK]; split_ifs <;> first | rfl | omega
  · intro k' hk' g hc
    simp only [cellOK] at hc ⊢
    split_ifs at hc ⊢ <;> first | exact hc | omega

/-- The initial tape. -/
theorem sh_init : Sh w (WM.initTape w) 0 0 0 false where
  pj := by omega
  ip := le_rfl
  pd := by simp
  wa := by intro k h1 h2; omega
  wb := by intro k h1 h2; omega
  cell k := by
    have := k.isLt
    simp only [cellOK, NLBA.initTape, WM]
    by_cases h0 : (k : ℕ) = 0
    · simp [h0]
    · by_cases h1 : (k : ℕ) - 1 < w.length
      · have h2 : (k : ℕ) ≤ w.length := by omega
        simp [h0, h1, h2, wl, List.getD_eq_getElem?_getD]
      · have h2 : ¬ (k : ℕ) ≤ w.length := by omega
        simp [h0, h1, h2]

end Shape

/-! ## Single steps -/

section Steps

variable {w : List Bool}

theorem next_of {q q' : St} {h h' : Fin (w.length + 2)} {T : Fin (w.length + 2) → Sym} {g' : Sym}
    {d : Dir} (hx : (q', g', d) ∈ stepL q (T h)) (hm : move h d = h') :
    WM.Next (q, h, T) (q', h', Function.update T h g') :=
  ⟨q', g', d, hx, by rw [hm]⟩

theorem next_same {q q' : St} {h h' : Fin (w.length + 2)} {T : Fin (w.length + 2) → Sym}
    {d : Dir} (hx : (q', T h, d) ∈ stepL q (T h)) (hm : move h d = h') :
    WM.Next (q, h, T) (q', h', T) := by
  have := next_of hx hm
  rwa [Function.update_eq_self] at this

theorem mvL (h : Fin (w.length + 2)) : ((move h .left : Fin (w.length + 2)) : ℕ) = h - 1 := rfl

theorem mvR (h : Fin (w.length + 2)) (hl : (h : ℕ) + 1 < w.length + 2) :
    ((move h .right : Fin (w.length + 2)) : ℕ) = h + 1 := by
  simp [move, hl]

theorem goL_fz {m : Bool} {g : Sym} (hg : fz g = true) :
    stepL (.goL m) g = [(.goL m, g, .left)] := by
  cases g <;> simp_all [stepL, fz]

theorem goR_fz {m : Bool} {g : Sym} (hg : fz g = true) :
    stepL (.goR m) g = [(.goR m, g, .right)] := by
  cases g <;> simp_all [stepL, fz]

theorem chk_fz {g : Sym} (hg : fz g = true) : stepL .chk g = [(.chk, g, .left)] := by
  cases g <;> simp_all [stepL, fz]

end Steps

/-! ## Soundness -/

/-- `1` or `2` b's per `a`. -/
def cm : Bool → ℕ
  | false => 1
  | true => 2

/-- **The invariant**, state by state. -/
def Inv (w : List Bool) : St → Fin (w.length + 2) → (Fin (w.length + 2) → Sym) → Prop
  | .start, h, T => (h : ℕ) = 0 ∧ T = WM.initTape w
  | .scanA _, h, T => ∃ p, Sh w T p 0 0 false ∧ (h : ℕ) = p + 1
  | .nxt m, h, T => ∃ p i j, Sh w T p i j false ∧ (h : ℕ) = p + j + 1 ∧ j = cm m * i
  | .snd, h, T => ∃ p i j, Sh w T p i j false ∧ (h : ℕ) = p + j + 1 ∧ j = 2 * i + 1
  | .goL m, h, T => ∃ p i j, Sh w T p i j true ∧ p - i ≤ (h : ℕ) ∧ (h : ℕ) + 1 ≤ p + j ∧
      j = cm m * i + cm m
  | .goR m, h, T => ∃ p i j, Sh w T p i j true ∧ p - i + 1 ≤ (h : ℕ) ∧ (h : ℕ) ≤ p + j ∧
      j = cm m * i
  | .chk, h, T => ∃ p i j, Sh w T p i j false ∧ p + j = w.length ∧ (j = i ∨ j = 2 * i) ∧
      p - i ≤ (h : ℕ)
  | .acc, _, _ => w ∈ Lw

section Sound

variable {w : List Bool}

/-- The word read off a finished shape. -/
theorem mem_Lw {T : Fin (w.length + 2) → Sym} {p i j : ℕ} (hs : Sh w T p i j false)
    (hN : p + j = w.length) (hj : j = i ∨ j = 2 * i) (hi : p - i ≤ 0) : w ∈ Lw := by
  have hip := hs.ip
  have hpi : i = p := by omega
  subst hpi
  have hget : ∀ k (hk : k < w.length), w[k] = wl w (k + 1) := by
    intro k hk; simp [wl, List.getD_eq_getElem?_getD, hk]
  refine ⟨i, if j = i then 1 else 2, by split_ifs <;> simp, ?_⟩
  have hc : (if j = i then 1 else 2) * i = j := by split_ifs <;> omega
  rw [hc]
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  rw [hget k h1, List.getElem_append]
  split_ifs with hk
  · simp only [List.length_replicate] at hk
    simp only [List.getElem_replicate]
    exact hs.wa (k + 1) (by omega) (by omega)
  · simp only [List.length_replicate] at hk
    simp only [List.getElem_replicate]
    exact hs.wb (k + 1) (by omega) (by omega)

/-- A cell just past the processed part: a letter or `⊣`. -/
theorem past {T : Fin (w.length + 2) → Sym} {p i j : ℕ} {pend : Bool} (hs : Sh w T p i j pend)
    (h : Fin (w.length + 2)) (hh : (h : ℕ) = p + j + 1) :
    ((h : ℕ) ≤ w.length ∧ T h = emb (wl w h)) ∨ ((h : ℕ) = w.length + 1 ∧ T h = .rm) := by
  have := h.isLt
  by_cases hn : (h : ℕ) ≤ w.length
  · exact Or.inl ⟨hn, c_fresh hs h (by omega) hn⟩
  · exact Or.inr ⟨by omega, c_rm hs h (by omega)⟩

/-- On a fresh `b` in mode `m`, the next state's invariant. -/
theorem inv_bMove {T : Fin (w.length + 2) → Sym} {p i j : ℕ} (hs : Sh w T p i j false)
    (h : Fin (w.length + 2)) (hh : (h : ℕ) = p + j + 1) (hT : T h = .b) (m : Bool)
    (hj : j = cm m * i) {q' : St} {g' : Sym} {d : Dir} (hm : (q', g', d) ∈ bMove m) :
    Inv w q' (move h d) (Function.update T h g') := by
  have hhn : (h : ℕ) ≤ w.length := by
    by_contra hc; rw [c_rm hs h (by have := h.isLt; omega)] at hT; cases hT
  cases m with
  | false =>
    simp only [bMove, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    have := hs.ip
    refine ⟨p, i, j + 1, tr_b1 hs h hh hT, ?_, ?_, ?_⟩ <;> simp only [mvL, cm] at * <;> omega
  | true =>
    simp only [bMove, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    refine ⟨p, i, j + 1, tr_bP hs h hh hT, ?_, ?_⟩
    · rw [mvR h (by omega)]; omega
    · simp only [cm] at hj; omega

/-- **The invariant is preserved.** -/
theorem inv_step {q : St} {h : Fin (w.length + 2)} {T : Fin (w.length + 2) → Sym}
    {c' : Config Sym St w.length} (hi : Inv w q h T) (hn : WM.Next (q, h, T) c') :
    Inv w c'.1 c'.2.1 c'.2.2 := by
  obtain ⟨q', g', d, hm, rfl⟩ := hn
  change (q', g', d) ∈ stepL q (T h) at hm
  have hlt := h.isLt
  cases q with
  | start =>
    obtain ⟨h0, rfl⟩ := hi
    have hT : WM.initTape w h = .lm := by simp [NLBA.initTape, h0, WM]
    rw [hT] at hm
    simp only [stepL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · refine ⟨0, ?_, ?_⟩
      · rw [← hT, Function.update_eq_self]; exact sh_init
      · rw [mvR h (by omega)]; omega
  | scanA m =>
    obtain ⟨p, hs, hh⟩ := hi
    rcases past hs h (by omega) with ⟨hn, hT⟩ | ⟨hn, hT⟩
    · cases hw : wl w h with
      | false =>
        rw [hT, hw] at hm
        simp only [emb, stepL, List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        refine ⟨p + 1, tr_a hs h hh (by rw [hT, hw]; rfl), ?_⟩
        rw [mvR h (by omega)]; omega
      | true =>
        rw [hT, hw] at hm
        exact inv_bMove hs h (by omega) (by rw [hT, hw]; rfl) m (by simp) hm
    · rw [hT] at hm
      simp only [stepL, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      refine ⟨p, 0, 0, ?_, ?_, Or.inl rfl, ?_⟩
      · rw [← hT, Function.update_eq_self]; exact hs
      · omega
      · simp only [mvL]; omega
  | nxt m =>
    obtain ⟨p, i, j, hs, hh, hj⟩ := hi
    rcases past hs h hh with ⟨hn, hT⟩ | ⟨hn, hT⟩
    · cases hw : wl w h with
      | false =>
        rw [hT, hw] at hm
        simp [emb, stepL] at hm
      | true =>
        rw [hT, hw] at hm
        exact inv_bMove hs h hh (by rw [hT, hw]; rfl) m hj hm
    · rw [hT] at hm
      simp only [stepL, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      have := hs.ip
      refine ⟨p, i, j, ?_, by omega, ?_, ?_⟩
      · rw [← hT, Function.update_eq_self]; exact hs
      · cases m <;> simp only [cm] at hj <;> omega
      · simp only [mvL]; omega
  | snd =>
    obtain ⟨p, i, j, hs, hh, hj⟩ := hi
    rcases past hs h hh with ⟨hn, hT⟩ | ⟨hn, hT⟩
    · cases hw : wl w h with
      | false =>
        rw [hT, hw] at hm
        simp [emb, stepL] at hm
      | true =>
        rw [hT, hw] at hm
        simp only [emb, stepL, List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        have := hs.ip
        refine ⟨p, i, j + 1, tr_b1 hs h hh (by rw [hT, hw]; rfl), ?_, ?_, ?_⟩ <;>
          simp only [mvL, cm] <;> omega
    · rw [hT] at hm
      simp [stepL] at hm
  | goL m =>
    obtain ⟨p, i, j, hs, h1, h2, hj⟩ := hi
    have hip := hs.ip
    by_cases h0 : (h : ℕ) = 0
    · rw [c_lm hs h h0] at hm
      simp [stepL, fz] at hm
    by_cases ha : (h : ℕ) = p - i
    · rw [c_a1 hs h (by omega) (by omega)] at hm
      simp only [stepL, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      have := hs.pj
      refine ⟨p, i + 1, j, tr_a2 hs h ha (by omega), ?_, ?_, ?_⟩ <;>
        (try rw [mvR h (by omega)]) <;> cases m <;> simp only [cm] at hj ⊢ <;> omega
    · have hf := c_fz hs h (by omega) (by omega) (by omega)
      rw [goL_fz hf] at hm
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      refine ⟨p, i, j, by rw [Function.update_eq_self]; exact hs, ?_, ?_, hj⟩ <;>
        simp only [mvL] <;> omega
  | goR m =>
    obtain ⟨p, i, j, hs, h1, h2, hj⟩ := hi
    have hip := hs.ip
    by_cases hb : (h : ℕ) = p + j
    · rw [c_b1 hs h rfl hb] at hm
      simp only [stepL, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      have := hs.pj
      refine ⟨p, i, j, tr_b2 hs h hb, ?_, hj⟩
      rw [mvR h (by omega)]; omega
    · have hf := c_fz hs h (by omega) (by omega) (by omega)
      rw [goR_fz hf] at hm
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      have := hs.pj
      refine ⟨p, i, j, by rw [Function.update_eq_self]; exact hs, ?_, ?_, hj⟩ <;>
        rw [mvR h (by omega)] <;> omega
  | chk =>
    obtain ⟨p, i, j, hs, hN, hj, h1⟩ := hi
    have hip := hs.ip
    by_cases h0 : (h : ℕ) = 0
    · rw [c_lm hs h h0] at hm
      simp only [stepL, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact mem_Lw hs hN hj (by omega)
    by_cases ha : (h : ℕ) ≤ p - i
    · rw [c_a1 hs h (by omega) ha] at hm
      simp [stepL, fz] at hm
    by_cases hr : (h : ℕ) = w.length + 1
    · rw [c_rm hs h hr] at hm
      simp [stepL, fz] at hm
    · have hf := c_fz hs h (by omega) (by omega) (by simp)
      rw [chk_fz hf] at hm
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      refine ⟨p, i, j, by rw [Function.update_eq_self]; exact hs, hN, hj, ?_⟩
      simp only [mvL]; omega
  | acc =>
    simp [stepL] at hm

theorem inv_reach {c : Config Sym St w.length} (hc : ReflTransGen WM.Next (WM.init w) c) :
    Inv w c.1 c.2.1 c.2.2 := by
  induction hc with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hn ih => exact inv_step ih hn

/-- **Soundness.** -/
theorem sound (hw : w ∈ WM.accepts) : w ∈ Lw := by
  obtain ⟨⟨q, h, T⟩, hc, hq⟩ := hw
  have hq' : q = .acc := hq
  subst hq'
  exact inv_reach hc

end Sound

/-! ## Completeness -/

section Complete

variable {w : List Bool}

/-- Walk left over frozen cells. -/
theorem walkL {q : St} (hq : ∀ g, fz g = true → stepL q g = [(q, g, .left)])
    (T : Fin (w.length + 2) → Sym) : ∀ n lo (h : Fin (w.length + 2)), (h : ℕ) = lo + n →
    (∀ k : Fin (w.length + 2), lo < (k : ℕ) → (k : ℕ) ≤ lo + n → fz (T k) = true) →
    ∃ h' : Fin (w.length + 2), (h' : ℕ) = lo ∧ ReflTransGen WM.Next (q, h, T) (q, h', T) := by
  intro n
  induction n with
  | zero => intro lo h hh _; exact ⟨h, hh, .refl⟩
  | succ n ih =>
    intro lo h hh hf
    have hz := hf h (by omega) (by omega)
    obtain ⟨h', h1, h2⟩ := ih lo (move h .left) (by rw [mvL]; omega)
      (fun k a b => hf k a (by omega))
    refine ⟨h', h1, .head (next_same ?_ rfl) h2⟩
    rw [hq _ hz]; simp

/-- Walk right over frozen cells. -/
theorem walkR {q : St} (hq : ∀ g, fz g = true → stepL q g = [(q, g, .right)])
    (T : Fin (w.length + 2) → Sym) : ∀ n lo (h : Fin (w.length + 2)), (h : ℕ) = lo →
    lo + n < w.length + 2 →
    (∀ k : Fin (w.length + 2), lo ≤ (k : ℕ) → (k : ℕ) < lo + n → fz (T k) = true) →
    ∃ h' : Fin (w.length + 2), (h' : ℕ) = lo + n ∧ ReflTransGen WM.Next (q, h, T) (q, h', T) := by
  intro n
  induction n with
  | zero => intro lo h hh _ _; exact ⟨h, hh, .refl⟩
  | succ n ih =>
    intro lo h hh hl hf
    obtain ⟨h', h1, h2⟩ := ih lo h hh (by omega) (fun k a b => hf k a (by omega))
    have hz := hf h' (by omega) (by omega)
    refine ⟨move h' .right, by rw [mvR h' (by omega)]; omega, h2.tail (next_same ?_ rfl)⟩
    rw [hq _ hz]; simp

theorem emb_a' {p k : ℕ} (hk : ¬ p < k) : emb (decide (p < k)) = .a := by simp [emb, hk]

theorem emb_b' {p k : ℕ} (hk : p < k) : emb (decide (p < k)) = .b := by simp [emb, hk]

/-- States that start a matching round. -/
def LQ (m : Bool) (q : St) : Prop := stepL q .b = bMove m ∧ stepL q .rm = [(.chk, .rm, .left)]

variable (m : Bool) (p : ℕ) (hw : w = List.replicate p false ++ List.replicate (cm m * p) true)
include hw

theorem len_w : w.length = p + cm m * p := by simp [hw]

theorem wl_w (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ w.length) : wl w k = decide (p < k) := by
  have hl := len_w m p hw
  subst hw
  have hk : k - 1 < p + cm m * p := by omega
  simp only [wl, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate,
    List.getElem?_replicate]
  split_ifs <;> simp <;> omega

/-- The scan of the `a`s. -/
theorem run_scan : ∀ k ≤ p, ∃ (T : Fin (w.length + 2) → Sym) (h : Fin (w.length + 2)),
    Sh w T k 0 0 false ∧ (h : ℕ) = k + 1 ∧
    ReflTransGen WM.Next (WM.init w) (.scanA m, h, T) := by
  have hl := len_w m p hw
  have hc : 1 ≤ cm m := by cases m <;> simp [cm]
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨_, move 0 .right, sh_init, by rw [mvR 0 (by simp)]; simp, .single (next_same ?_ rfl)⟩
    cases m <;> simp [NLBA.initTape, WM, stepL]
  | succ k ih =>
    intro hk
    obtain ⟨T, h, hs, hh, hr⟩ := ih (by omega)
    have hT : T h = .a := by
      rw [c_fresh hs h (by omega) (by omega), wl_w m p hw h (by omega) (by omega)]
      exact emb_a' (by omega)
    refine ⟨_, move h .right, tr_a hs h hh hT, by rw [mvR h (by omega)]; omega,
      hr.tail (next_of ?_ rfl)⟩
    rw [hT]; simp [stepL]

/-- One matching round. -/
theorem run_round (i : ℕ) (hi : i < p) {q : St} (hq : LQ m q) {T : Fin (w.length + 2) → Sym}
    {h : Fin (w.length + 2)} (hs : Sh w T p i (cm m * i) false) (hh : (h : ℕ) = p + cm m * i + 1) :
    ∃ (q' : St) (T' : Fin (w.length + 2) → Sym) (h' : Fin (w.length + 2)), LQ m q' ∧
      Sh w T' p (i + 1) (cm m * (i + 1)) false ∧ (h' : ℕ) = p + cm m * (i + 1) + 1 ∧
      ReflTransGen WM.Next (q, h, T) (q', h', T') := by
  have hl := len_w m p hw
  have hc : 1 ≤ cm m := by cases m <;> simp [cm]
  have hci : cm m * i + 1 ≤ cm m * p := by
    have := Nat.mul_le_mul_left (cm m) (show i + 1 ≤ p by omega); rw [Nat.mul_succ] at this; omega
  have hT : T h = .b := by
    rw [c_fresh hs h (by omega) (by omega), wl_w m p hw h (by omega) (by omega)]
    exact emb_b' (by omega)
  cases m with
  | false =>
    simp only [cm, one_mul] at hs hh hl hci ⊢
    -- write `b1`, walk left to the nearest `a1`
    have hs1 := tr_b1 hs h hh hT
    have s1 : WM.Next (q, h, T) (.goL false, move h .left, Function.update T h .b1) :=
      next_of (by rw [hT, hq.1]; simp [bMove]) rfl
    obtain ⟨h2, e2, r2⟩ := walkL (q := .goL false) (fun g hg => goL_fz hg) _ (2 * i) (p - i)
      (move h .left) (by rw [mvL]; omega)
      (fun k a b => c_fz hs1 k a (by omega) (by omega))
    -- freeze it, walk right to `b1`
    have hs2 := tr_a2 hs1 h2 e2 (by omega)
    have s2 : WM.Next (.goL false, h2, Function.update T h .b1)
        (.goR false, move h2 .right, Function.update (Function.update T h .b1) h2 .a2) :=
      next_of (by rw [c_a1 hs1 h2 (by omega) (by omega)]; simp [stepL]) rfl
    obtain ⟨h3, e3, r3⟩ := walkR (q := .goR false) (fun g hg => goR_fz hg) _ (2 * i) (p - i + 1)
      (move h2 .right) (by rw [mvR h2 (by omega)]; omega) (by omega)
      (fun k a b => c_fz hs2 k (by omega) (by omega) (by omega))
    have hs3 := tr_b2 hs2 h3 (by omega)
    have s3 : WM.Next (.goR false, h3, Function.update (Function.update T h .b1) h2 .a2)
        (.nxt false, move h3 .right,
          Function.update (Function.update (Function.update T h .b1) h2 .a2) h3 .b2) :=
      next_of (by rw [c_b1 hs2 h3 rfl (by omega)]; simp [stepL]) rfl
    exact ⟨_, _, _, ⟨rfl, rfl⟩, hs3, by rw [mvR h3 (by omega)]; omega,
      ((((ReflTransGen.single s1).trans r2).tail s2).trans r3).tail s3⟩
  | true =>
    simp only [cm] at hs hh hl hci ⊢
    -- the first `b` of the pair becomes `bP`
    have hs1 := tr_bP hs h hh hT
    have s1 : WM.Next (q, h, T) (.snd, move h .right, Function.update T h .bP) :=
      next_of (by rw [hT, hq.1]; simp [bMove]) rfl
    have e1 : ((move h .right : Fin (w.length + 2)) : ℕ) = p + (2 * i + 1) + 1 := by
      rw [mvR h (by omega)]; omega
    have hT1 : Function.update T h .bP (move h .right) = .b := by
      rw [c_fresh hs1 _ (by omega) (by omega), wl_w true p hw _ (by omega) (by omega)]
      exact emb_b' (by omega)
    -- the second becomes `b1`
    have hs2 := tr_b1 hs1 (move h .right) e1 hT1
    have s2 : WM.Next (.snd, move h .right, Function.update T h .bP)
        (.goL true, move (move h .right) .left,
          Function.update (Function.update T h .bP) (move h .right) .b1) :=
      next_of (by rw [hT1]; simp [stepL]) rfl
    obtain ⟨h3, e3, r3⟩ := walkL (q := .goL true) (fun g hg => goL_fz hg) _ (3 * i + 1) (p - i)
      (move (move h .right) .left) (by rw [mvL]; omega)
      (fun k a b => c_fz hs2 k a (by omega) (by omega))
    have hs3 := tr_a2 hs2 h3 e3 (by omega)
    have s3 : WM.Next (.goL true, h3,
          Function.update (Function.update T h .bP) (move h .right) .b1)
        (.goR true, move h3 .right, Function.update
          (Function.update (Function.update T h .bP) (move h .right) .b1) h3 .a2) :=
      next_of (by rw [c_a1 hs2 h3 (by omega) (by omega)]; simp [stepL]) rfl
    obtain ⟨h4, e4, r4⟩ := walkR (q := .goR true) (fun g hg => goR_fz hg) _ (3 * i + 1)
      (p - i + 1) (move h3 .right) (by rw [mvR h3 (by omega)]; omega) (by omega)
      (fun k a b => c_fz hs3 k (by omega) (by omega) (by omega))
    have hs4 := tr_b2 hs3 h4 (by omega)
    have s4 : WM.Next (.goR true, h4, Function.update
          (Function.update (Function.update T h .bP) (move h .right) .b1) h3 .a2)
        (.nxt true, move h4 .right, Function.update (Function.update
          (Function.update (Function.update T h .bP) (move h .right) .b1) h3 .a2) h4 .b2) :=
      next_of (by rw [c_b1 hs3 h4 rfl (by omega)]; simp [stepL]) rfl
    refine ⟨_, _, _, ⟨rfl, rfl⟩, ?_, by rw [mvR h4 (by omega)]; omega,
      (((((ReflTransGen.single s1).tail s2).trans r3).tail s3).trans r4).tail s4⟩
    convert hs4 using 2

/-- All rounds. -/
theorem run_loop : ∀ i ≤ p, ∃ (q : St) (T : Fin (w.length + 2) → Sym) (h : Fin (w.length + 2)),
    LQ m q ∧ Sh w T p i (cm m * i) false ∧ (h : ℕ) = p + cm m * i + 1 ∧
    ReflTransGen WM.Next (WM.init w) (q, h, T) := by
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨T, h, hs, hh, hr⟩ := run_scan m p hw p le_rfl
    exact ⟨_, T, h, ⟨rfl, rfl⟩, by simpa using hs, by simpa using hh, hr⟩
  | succ i ih =>
    intro hi
    obtain ⟨q, T, h, hq, hs, hh, hr⟩ := ih (by omega)
    obtain ⟨q', T', h', hq', hs', hh', hr'⟩ := run_round m p hw i (by omega) hq hs hh
    exact ⟨q', T', h', hq', hs', hh', hr.trans hr'⟩

/-- **Completeness.** -/
theorem complete : w ∈ WM.accepts := by
  have hl := len_w m p hw
  obtain ⟨q, T, h, hq, hs, hh, hr⟩ := run_loop m p hw p le_rfl
  have hT : T h = .rm := c_rm hs h (by omega)
  have s1 : WM.Next (q, h, T) (.chk, move h .left, T) :=
    next_same (by rw [hT, hq.2]; simp) rfl
  obtain ⟨h2, e2, r2⟩ := walkL (q := .chk) (fun g hg => chk_fz hg) T (w.length) 0
    (move h .left) (by rw [mvL]; omega)
    (fun k a b => c_fz hs k (by omega) (by omega) (by simp))
  have s3 : WM.Next (.chk, h2, T) (.acc, move h2 .stay, Function.update T h2 .lm) :=
    next_of (by rw [c_lm hs h2 e2]; simp [stepL]) rfl
  exact ⟨_, ((hr.tail s1).trans r2).tail s3, rfl⟩

end Complete

/-! ## The theorem -/

/-- **`WM` accepts exactly `{aⁿbⁿ} ∪ {aⁿb²ⁿ}`.** -/
theorem accepts_WM : WM.accepts = Lw := by
  ext w
  refine ⟨sound, ?_⟩
  rintro ⟨p, c, hc, hw⟩
  rcases hc with rfl | rfl
  · exact complete false p (by simpa [cm] using hw)
  · exact complete true p (by simpa [cm] using hw)

/-- **`{aⁿbⁿ} ∪ {aⁿb²ⁿ}` is accepted by a two-limited NLBA.** -/
theorem lw_tlcsl : Lw ∈ TLCSL Bool :=
  ⟨Sym, St, inferInstance, inferInstance, WM, _, _, twoLimited, accepts_WM⟩

end Automata.TwoWay.Witness
