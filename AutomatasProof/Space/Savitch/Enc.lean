/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.BlockProg
import AutomatasProof.LBA.Universal.Layout

/-!
# Savitch as a machine, part 1: configurations written into a block

A configuration of a linear-space machine `M` (input `w`, `n = |w|`, `n` work cells) is
written into a block of `n + 2` cells. Cell `i` holds a `Cel`:

* `g` – the work-tape symbol of cell `i`;
* `hi` – is cell `i` **at or right of** the input head? (`ihead ≤ i`);
* `hw` – is cell `i` at or right of the work head? (`whead ≤ i`);
* `st` – the state (the same in every cell).

The head positions are stored as "at or past" bits on purpose: then the head moves are
**shifts** of a bit pattern, which a left-to-right pass can check while remembering only
the previous cell.

The main result is `ebl_iff`: the local check `Ebl a b` (a guessed move, checked cell by cell
against the previous cell) holds exactly when `a` and `b` encode configurations `c, c'`
with `c ⟶ c'`. From this, reachability in the graph of blocks agrees with reachability of
`M` (`rtg_ebl_iff`).
-/

namespace Automata.Space.SavitchTM

open Automata.LBA (Dir move)
open Automata.Space.BlockProg

/-- A cell of an encoded configuration. -/
structure Cel (Γ σ : Type) where
  g : Γ
  hi : Bool
  hw : Bool
  st : σ
  deriving DecidableEq, Fintype

/-- A guessed move: the symbol under the work head and the move `(q', di, g', dw)`. -/
structure Mv (Γ σ : Type) where
  g : Γ
  q : σ
  di : Dir
  g' : Γ
  dw : Dir
  deriving Fintype

variable {α Γ σ : Type}

/-- The configuration `c` as block contents. -/
def enc {n : ℕ} (c : Config Γ σ n n) (i : ℕ) : Cel Γ σ :=
  ⟨c.tape (fn (n + 1) i), decide ((c.ihead : ℕ) ≤ i), decide ((c.whead : ℕ) ≤ i), c.state⟩

/-- The input-head bit of the previous cell (`false` before cell `0`). -/
def pai : Option (Cel Γ σ × Cel Γ σ) → Bool
  | none => false
  | some (x, _) => x.hi

/-- The work-head bit of the previous cell of `a`. -/
def paw : Option (Cel Γ σ × Cel Γ σ) → Bool
  | none => false
  | some (x, _) => x.hw

/-- The conditions linking a cell to the previous one. -/
def link (π : Mv Γ σ) : Option (Cel Γ σ × Cel Γ σ) → Cel Γ σ → Cel Γ σ → Prop
  | none, _, _ => True
  | some (x', y'), x, y =>
    (x'.hi = true → x.hi = true) ∧ (x'.hw = true → x.hw = true) ∧
    (y'.hi = true → y.hi = true) ∧ (y'.hw = true → y.hw = true) ∧
    x.st = x'.st ∧ y.st = y'.st ∧
    (π.di = .left → y'.hi = x.hi) ∧ (π.dw = .left → y'.hw = x.hw)

/-- **The local check at one cell**, for the guessed move `π`: `x` is the cell of the old
configuration, `y` of the new one, `pv` the previous pair, `z` the input symbol. -/
def loc (M : NTM α Γ σ) (π : Mv Γ σ) (z : InSym α) (pv : Option (Cel Γ σ × Cel Γ σ))
    (x y : Cel Γ σ) : Prop :=
  link π pv x y ∧
  (z.isRend = true → x.hi = true ∧ x.hw = true ∧ y.hi = true ∧ y.hw = true) ∧
  y.st = π.q ∧
  (x.hi = true → pai pv = false → (π.q, π.di, π.g', π.dw) ∈ M.step x.st z π.g) ∧
  (x.hw = true → paw pv = false → x.g = π.g ∧ y.g = π.g') ∧
  ((x.hw = true → paw pv = true) → y.g = x.g) ∧
  (π.di = .stay → y.hi = x.hi) ∧ (π.di = .right → z.isRend = false → y.hi = pai pv) ∧
  (π.dw = .stay → y.hw = x.hw) ∧ (π.dw = .right → z.isRend = false → y.hw = paw pv)

/-- The previous pair of cells. -/
def prv (a b : ℕ → Cel Γ σ) (i : ℕ) : Option (Cel Γ σ × Cel Γ σ) :=
  if i = 0 then none else some (a (i - 1), b (i - 1))

/-- **One step, checked locally:** some guessed move passes the check at every cell. -/
def Ebl (M : NTM α Γ σ) (w : List α) (a b : ℕ → Cel Γ σ) : Prop :=
  ∃ π : Mv Γ σ, ∀ i < w.length + 2, loc M π (zN w i) (prv a b i) (a i) (b i)

/-! ## Head positions as bit patterns -/

theorem mval {n : ℕ} (x : Fin (n + 2)) (d : Dir) :
    ((move x d : Fin (n + 2)) : ℕ) =
      match d with
      | .left => x - 1
      | .stay => x
      | .right => min (x + 1) (n + 1) := by
  cases d
  · rfl
  · rfl
  · simp only [move]
    split_ifs with h <;> simp <;> omega

/-- A monotone bit pattern ending in `1` is `decide (p ≤ i)` for a unique position `p`. -/
theorem bits_pos {n : ℕ} (f : ℕ → Bool) (hm : ∀ i, i + 1 < n + 2 → f i = true → f (i + 1) = true)
    (hl : f (n + 1) = true) : ∃ p ≤ n + 1, ∀ i < n + 2, f i = decide (p ≤ i) := by
  classical
  have hex : ∃ k, k < n + 2 ∧ f k = true := ⟨n + 1, by omega, hl⟩
  refine ⟨Nat.find hex, by have := Nat.find_min' hex ⟨by omega, hl⟩; omega, fun i hi => ?_⟩
  have hspec := Nat.find_spec hex
  by_cases hp : Nat.find hex ≤ i
  · simp only [hp, decide_true]
    obtain ⟨d, hd⟩ : ∃ d, i = Nat.find hex + d := ⟨i - Nat.find hex, by omega⟩
    subst hd
    clear hp
    induction d with
    | zero => exact hspec.2
    | succ d ih => exact hm _ (by omega) (ih (by omega))
  · simp only [hp, decide_false]
    by_contra hc
    have := Nat.find_min' hex ⟨hi, by simpa using hc⟩
    omega

/-! ## A step passes the local check -/

section Sound

variable (M : NTM α Γ σ) (w : List α)

theorem pai_prv (a b : ℕ → Cel Γ σ) (i : ℕ) :
    pai (prv a b i) = if i = 0 then false else (a (i - 1)).hi := by
  unfold prv; split_ifs <;> rfl

theorem paw_prv (a b : ℕ → Cel Γ σ) (i : ℕ) :
    paw (prv a b i) = if i = 0 then false else (a (i - 1)).hw := by
  unfold prv; split_ifs <;> rfl

/-- **Every step of `M` passes the local check.** -/
theorem ebl_of_next {c c' : Config Γ σ w.length w.length} (h : M.Next w c c') :
    Ebl M w (enc c) (enc c') := by
  obtain ⟨q', di, g', dw, hs, rfl⟩ := h
  refine ⟨⟨c.tape c.whead, q', di, g', dw⟩, fun i hi => ?_⟩
  have hI := c.ihead.isLt
  have hW := c.whead.isLt
  have hzr : (zN w i).isRend = true ↔ i = w.length + 1 := zN_isRend w (by omega)
  have hfw : fn (w.length + 1) i = c.whead ↔ (c.whead : ℕ) = i := by
    constructor
    · intro h; rw [← h, fn_val _ _ (by omega)]
    · intro h; exact Fin.ext (by rw [fn_val _ _ (by omega)]; exact h.symm)
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the link to the previous cell
    unfold prv
    split_ifs with h0
    · trivial
    · simp only [link, enc, decide_eq_true_eq, true_and]
      rw [mval, mval]
      refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
      · cases di <;> simp <;> omega
      · cases dw <;> simp <;> omega
      · intro hd; subst hd; simp; omega
      · intro hd; subst hd; simp; omega
  · intro hr
    rw [hzr] at hr
    subst hr
    simp only [enc, decide_eq_true_eq]
    rw [mval, mval]
    cases di <;> cases dw <;> simp <;> omega
  · intro hx hp
    simp only [enc, decide_eq_true_eq, pai_prv] at hx hp ⊢
    have : (c.ihead : ℕ) = i := by split_ifs at hp with h0 <;> simp at hp <;> omega
    have hfi : fn (w.length + 1) i = c.ihead := Fin.ext (by rw [fn_val _ _ (by omega)]; omega)
    have hz : zN w i = inputAt w c.ihead := by
      simp only [zN, show i < w.length + 2 by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp; omega)
    rw [hz]
    exact hs
  · intro hx hp
    simp only [enc, decide_eq_true_eq, paw_prv] at hx hp ⊢
    have : (c.whead : ℕ) = i := by split_ifs at hp with h0 <;> simp at hp <;> omega
    have hf : fn (w.length + 1) i = c.whead := (hfw).2 this
    rw [hf, Function.update_self]
    exact ⟨rfl, rfl⟩
  · intro hx
    simp only [enc, decide_eq_true_eq, paw_prv] at hx ⊢
    rw [Function.update_of_ne]
    intro hf
    rw [hfw] at hf
    subst hf
    have := hx le_rfl
    split_ifs at this with h0
    simp at this
    omega
  · intro hd; subst hd; rfl
  · intro hd hr; subst hd
    simp only [enc, pai_prv]
    rw [mval]
    have : i ≠ w.length + 1 := fun h => by rw [← hzr] at h; simp [hr] at h
    split_ifs with h0
    · simp; omega
    · simp only [decide_eq_decide]; omega
  · intro hd; subst hd; rfl
  · intro hd hr; subst hd
    simp only [enc, paw_prv]
    rw [mval]
    have : i ≠ w.length + 1 := fun h => by rw [← hzr] at h; simp [hr] at h
    split_ifs with h0
    · simp; omega
    · simp only [decide_eq_decide]; omega

end Sound

/-! ## Decoding: a block pair that passes the check is a step -/

theorem shift_stay {n p p' : ℕ} (hp : p ≤ n + 1) (hp' : p' ≤ n + 1)
    (h : ∀ i < n + 2, decide (p' ≤ i) = decide (p ≤ i)) : p' = p := by
  have h1 := h p (by omega)
  have h2 := h p' (by omega)
  simp only [decide_eq_decide] at h1 h2
  omega

theorem shift_right {n p p' : ℕ} (hp : p ≤ n + 1) (hp' : p' ≤ n + 1)
    (h : ∀ i < n + 1, decide (p' ≤ i) = (if i = 0 then false else decide (p ≤ i - 1))) :
    p' = min (p + 1) (n + 1) := by
  have h0 := h 0 (by omega)
  simp only [↓reduceIte, decide_eq_false_iff_not] at h0
  by_cases hpn : p ≤ n
  · have hlo : p < p' := by
      by_cases hp0 : p = 0
      · omega
      · have := h p (by omega)
        simp only [hp0, ↓reduceIte, decide_eq_decide] at this
        omega
    have hhi : p' ≤ p + 1 := by
      by_cases hpn' : p + 1 ≤ n
      · have := h (p + 1) (by omega)
        simp only [Nat.add_one_ne_zero, ↓reduceIte, decide_eq_decide] at this
        omega
      · omega
    omega
  · by_cases hn : n = 0
    · omega
    · have := h n (by omega)
      simp only [hn, ↓reduceIte, decide_eq_decide] at this
      omega

theorem shift_left {n p p' : ℕ} (hp : p ≤ n + 1) (_hp' : p' ≤ n + 1)
    (h : ∀ i, 1 ≤ i → i < n + 2 → decide (p' ≤ i - 1) = decide (p ≤ i)) : p' = p - 1 := by
  by_cases hp1 : p ≤ 1
  · have := h 1 (by omega) (by omega)
    simp only [Nat.sub_self, decide_eq_decide] at this
    omega
  · have h1 := h p (by omega) (by omega)
    have h2 := h (p - 1) (by omega) (by omega)
    simp only [decide_eq_decide] at h1 h2
    omega

section Complete

variable {M : NTM α Γ σ} {w : List α}

/-- **A block pair that passes the local check encodes a step of `M`.** -/
theorem next_of_ebl {a b : ℕ → Cel Γ σ} (h : Ebl M w a b) :
    ∃ c c' : Config Γ σ w.length w.length, (∀ i < w.length + 2, a i = enc c i) ∧
      (∀ i < w.length + 2, b i = enc c' i) ∧ M.Next w c c' := by
  obtain ⟨π, hl⟩ := h
  -- the link conditions, between cell `i` and cell `i + 1`
  have hk : ∀ i, i + 1 < w.length + 2 → link π (some (a i, b i)) (a (i + 1)) (b (i + 1)) := by
    intro i hi
    have := (hl (i + 1) hi).1
    simpa [prv] using this
  have hz : (zN w (w.length + 1)).isRend = true := (zN_isRend w (by omega)).2 rfl
  have hlast := (hl (w.length + 1) (by omega)).2.1 hz
  obtain ⟨pI, hpI, hI⟩ := bits_pos (n := w.length) (fun i => (a i).hi)
    (fun i hi h => (hk i hi).1 h) hlast.1
  obtain ⟨pW, hpW, hW⟩ := bits_pos (n := w.length) (fun i => (a i).hw)
    (fun i hi h => (hk i hi).2.1 h) hlast.2.1
  obtain ⟨pI', hpI', hI'⟩ := bits_pos (n := w.length) (fun i => (b i).hi)
    (fun i hi h => (hk i hi).2.2.1 h) hlast.2.2.1
  obtain ⟨pW', hpW', hW'⟩ := bits_pos (n := w.length) (fun i => (b i).hw)
    (fun i hi h => (hk i hi).2.2.2.1 h) hlast.2.2.2
  have hsa : ∀ i < w.length + 2, (a i).st = (a 0).st := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [(hk i hi).2.2.2.2.1, ih (by omega)]
  have hsb : ∀ i < w.length + 2, (b i).st = (b 0).st := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [(hk i hi).2.2.2.2.2.1, ih (by omega)]
  let c : Config Γ σ w.length w.length :=
    ⟨(a 0).st, ⟨pI, by omega⟩, ⟨pW, by omega⟩, fun k => (a k).g⟩
  let c' : Config Γ σ w.length w.length :=
    ⟨(b 0).st, ⟨pI', by omega⟩, ⟨pW', by omega⟩, fun k => (b k).g⟩
  have hfn : ∀ i < w.length + 2, ((fn (w.length + 1) i : Fin (w.length + 2)) : ℕ) = i :=
    fun i hi => fn_val _ _ (by omega)
  have hac : ∀ i < w.length + 2, a i = enc c i := by
    intro i hi
    simp only [enc, c, hfn i hi]
    rw [← hI i hi, ← hW i hi, ← hsa i hi]
  have hbc : ∀ i < w.length + 2, b i = enc c' i := by
    intro i hi
    simp only [enc, c', hfn i hi]
    rw [← hI' i hi, ← hW' i hi, ← hsb i hi]
  refine ⟨c, c', hac, hbc, π.q, π.di, π.g', π.dw, ?_, ?_⟩
  · -- the move is allowed
    have hx : (a pI).hi = true := by rw [hI pI (by omega)]; simp
    have hp : pai (prv a b pI) = false := by
      rw [pai_prv]
      split_ifs with h0
      · rfl
      · rw [hI (pI - 1) (by omega)]; simp; omega
    have hm := (hl pI (by omega)).2.2.2.1 hx hp
    have hxw : (a pW).hw = true := by rw [hW pW (by omega)]; simp
    have hpw : paw (prv a b pW) = false := by
      rw [paw_prv]
      split_ifs with h0
      · rfl
      · rw [hW (pW - 1) (by omega)]; simp; omega
    have hg := ((hl pW (by omega)).2.2.2.2.1 hxw hpw).1
    have hz : zN w pI = inputAt w c.ihead := by
      simp only [zN, show pI < w.length + 2 by omega, ↓reduceDIte]
      rfl
    rw [hsa pI (by omega), hz] at hm
    rw [← hg] at hm
    exact hm
  · apply Config.ext
    · exact ((hl 0 (by omega)).2.2.1).trans rfl
    · apply Fin.ext
      change pI' = ((move (⟨pI, _⟩ : Fin (w.length + 2)) π.di : Fin (w.length + 2)) : ℕ)
      rw [mval]
      have hstay := fun i hi => (hl i hi).2.2.2.2.2.2.1
      have hright := fun i hi => (hl i hi).2.2.2.2.2.2.2.1
      cases hd : π.di
      · -- left
        apply shift_left hpI hpI'
        intro i h1 h2
        have := (hk (i - 1) (by omega)).2.2.2.2.2.2.1 hd
        rw [show i - 1 + 1 = i by omega] at this
        rw [← hI' (i - 1) (by omega), ← hI i h2]
        exact this
      · -- stay
        apply shift_stay hpI hpI'
        intro i hi
        rw [← hI' i hi, ← hI i hi]
        exact hstay i hi hd
      · -- right
        apply shift_right hpI hpI'
        intro i hi
        have hr : (zN w i).isRend = false := zN_rend_f w (by omega) (by omega)
        rw [← hI' i (by omega), hright i (by omega) hd hr, pai_prv]
        split_ifs
        · rfl
        · exact hI (i - 1) (by omega)
    · apply Fin.ext
      change pW' = ((move (⟨pW, _⟩ : Fin (w.length + 2)) π.dw : Fin (w.length + 2)) : ℕ)
      rw [mval]
      have hstay := fun i hi => (hl i hi).2.2.2.2.2.2.2.2.1
      have hright := fun i hi => (hl i hi).2.2.2.2.2.2.2.2.2
      cases hd : π.dw
      · apply shift_left hpW hpW'
        intro i h1 h2
        have := (hk (i - 1) (by omega)).2.2.2.2.2.2.2 hd
        rw [show i - 1 + 1 = i by omega] at this
        rw [← hW' (i - 1) (by omega), ← hW i h2]
        exact this
      · apply shift_stay hpW hpW'
        intro i hi
        rw [← hW' i hi, ← hW i hi]
        exact hstay i hi hd
      · apply shift_right hpW hpW'
        intro i hi
        have hr : (zN w i).isRend = false := zN_rend_f w (by omega) (by omega)
        rw [← hW' i (by omega), hright i (by omega) hd hr, paw_prv]
        split_ifs
        · rfl
        · exact hW (i - 1) (by omega)
    · funext k
      change (b (k : ℕ)).g = Function.update (fun k : Fin (w.length + 2) => (a (k : ℕ)).g)
        (⟨pW, by omega⟩ : Fin (w.length + 2)) π.g' k
      by_cases hkw : k = ⟨pW, by omega⟩
      · subst hkw
        rw [Function.update_self]
        have hxw : (a pW).hw = true := by rw [hW pW (by omega)]; simp
        have hpw : paw (prv a b pW) = false := by
          rw [paw_prv]
          split_ifs with h0
          · rfl
          · rw [hW (pW - 1) (by omega)]; simp; omega
        exact ((hl pW (by omega)).2.2.2.2.1 hxw hpw).2
      · rw [Function.update_of_ne hkw]
        have hkv : (k : ℕ) ≠ pW := fun h => hkw (Fin.ext h)
        refine (hl k k.isLt).2.2.2.2.2.1 fun hx => ?_
        rw [hW k k.isLt] at hx
        simp only [decide_eq_true_eq] at hx
        rw [paw_prv]
        split_ifs with h0
        · omega
        · rw [hW (k - 1) (by omega)]; simp; omega

end Complete

/-- **`enc` is injective** on the cells of a block. -/
theorem enc_inj {n : ℕ} {e e' : Config Γ σ n n}
  (he : ∀ i < n + 2, enc e i = enc e' i) : e = e' := by
  apply Config.ext
  · exact congrArg Cel.st (he 0 (by omega))
  · apply Fin.ext
    have h1 := congrArg Cel.hi (he e.ihead e.ihead.isLt)
    have h2 := congrArg Cel.hi (he e'.ihead e'.ihead.isLt)
    simp only [enc, decide_eq_decide] at h1 h2
    omega
  · apply Fin.ext
    have h1 := congrArg Cel.hw (he e.whead e.whead.isLt)
    have h2 := congrArg Cel.hw (he e'.whead e'.whead.isLt)
    simp only [enc, decide_eq_decide] at h1 h2
    omega
  · funext k
    have := congrArg Cel.g (he k k.isLt)
    simp only [enc] at this
    rwa [show fn (n + 1) k = k from Fin.ext (fn_val _ _ (by omega))] at this

/-- **The local check is exactly one step of `M`.** -/
theorem ebl_iff {M : NTM α Γ σ} {w : List α} (c c' : Config Γ σ w.length w.length) :
    Ebl M w (enc c) (enc c') ↔ M.Next w c c' := by
  refine ⟨fun h => ?_, ebl_of_next M w⟩
  obtain ⟨d, d', hd, hd', hn⟩ := next_of_ebl h
  obtain rfl := enc_inj hd
  obtain rfl := enc_inj hd'
  exact hn

/-! ## Reachability in the graph of blocks -/

section Graph

variable (M : NTM α Γ σ) (w : List α)

/-- Vertices of the Savitch graph: contents of one block track. -/
abbrev V (Γ σ : Type) (n : ℕ) := Fin (n + 2) → Cel Γ σ

/-- Read a track as a vertex. -/
def toV {n : ℕ} (a : ℕ → Cel Γ σ) : V Γ σ n := fun i => a i

/-- A vertex as a track. -/
def ofV {n : ℕ} (u : V Γ σ n) : ℕ → Cel Γ σ := fun i => u (fn (n + 1) i)

/-- Edges of the Savitch graph. -/
def EV (u v : V Γ σ w.length) : Prop := Ebl M w (ofV u) (ofV v)

variable {M w}

theorem ebl_congr {a a' b b' : ℕ → Cel Γ σ} (ha : ∀ i < w.length + 2, a i = a' i)
    (hb : ∀ i < w.length + 2, b i = b' i) : Ebl M w a b ↔ Ebl M w a' b' := by
  have hp : ∀ i < w.length + 2, prv a b i = prv a' b' i := by
    intro i hi
    unfold prv
    split_ifs
    · rfl
    · rw [ha _ (by omega), hb _ (by omega)]
  constructor
  · rintro ⟨π, h⟩
    exact ⟨π, fun i hi => by rw [← hp i hi, ← ha i hi, ← hb i hi]; exact h i hi⟩
  · rintro ⟨π, h⟩
    exact ⟨π, fun i hi => by rw [hp i hi, ha i hi, hb i hi]; exact h i hi⟩

theorem ofV_toV {n : ℕ} (a : ℕ → Cel Γ σ) : ∀ i < n + 2, ofV (toV (n := n) a) i = a i := by
  intro i hi
  simp only [ofV, toV, fn_val _ _ (show i ≤ n + 1 by omega)]

theorem toV_ofV {n : ℕ} (u : V Γ σ n) : toV (ofV u) = u := by
  funext i
  simp only [toV, ofV]
  congr 1
  exact Fin.ext (fn_val _ _ (by omega))

/-- **Reachability in the block graph is reachability of `M`.** -/
theorem rtg_ev_iff (c0 : Config Γ σ w.length w.length) (t : V Γ σ w.length) :
    Relation.ReflTransGen (EV M w) (toV (enc c0)) t ↔
      ∃ c, t = toV (enc c) ∧ Relation.ReflTransGen (M.Next w) c0 c := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨c0, rfl, .refl⟩
    | @tail u v _ he ih =>
      obtain ⟨c, rfl, hc⟩ := ih
      have he' : Ebl M w (enc c) (ofV v) :=
        (ebl_congr (a := ofV (toV (enc c))) (a' := enc c) (ofV_toV _) (fun _ _ => rfl)).1 he
      obtain ⟨d, d', hd, hd', hn⟩ := next_of_ebl he'
      obtain rfl := enc_inj hd
      refine ⟨d', ?_, hc.tail hn⟩
      rw [← toV_ofV v]
      funext i
      exact hd' i i.isLt
  · rintro ⟨c, rfl, hc⟩
    induction hc with
    | refl => exact .refl
    | tail _ hn ih =>
      refine ih.tail ?_
      exact (ebl_congr (ofV_toV _) (ofV_toV _)).2 (ebl_of_next M w hn)

end Graph


end Automata.Space.SavitchTM
