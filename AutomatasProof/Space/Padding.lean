/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.FromLBA
import Mathlib.Data.Nat.Log

/-!
# The padding lemma: `L = NL ⟹ DSPACE(n) = NSPACE(n)`

**Padding** transfers an equality of complexity classes *upwards*, from small space
bounds to larger ones. Here it links the first LBA problem to `L` vs `NL`:

> If nondeterministic log-space machines can be made deterministic, then so can
> nondeterministic linear-space machines (LBAs).

It is the backbone of **Path A, step A2** in the plan: any proof of `L = NL`
would settle the LBA problem positively. Read backwards (Path B, step B1), it
says that separating `DSPACE(n)` from `NSPACE(n)` would also separate `L` from `NL`.

## The idea

Take `L ∈ NSPACE(n)`. Pad every word `w` with blanks `#` until it has length
`m = 2^|w|`:

```
  w  ↦  w # # # … #        (total length m = 2^|w|, so |w| = log₂ m)
```

On padded inputs a linear-space machine for `L` uses only `|w| = log₂ m` cells:
**log space** in the length of its (padded) input.

1. **Up** (`padL_mem_nspace`, proven here): `L ∈ NSPACE(n) ⟹ pad(L) ∈ NSPACE(log m)`.
2. **Hypothesis** `L = NL`: then `pad(L) ∈ DSPACE(log m)`.
3. **Down** (`PadDown`, stated here and to be proven next):
   `pad(L) ∈ DSPACE(log m) ⟹ L ∈ DSPACE(n)`. On input `w`, simulate the
   deterministic machine on the *virtual* input `w #^(2^n - n)`, keeping the
   virtual input-head position in binary (`n + 1` bits: linear space).

## Design choice: no format checking

`pad(L)` is defined through the **longest prefix of letters** of a word
(`prefixOf`). Words such as `a # b` are then harmless: their letter prefix is
`a`. So the Up machine never needs to check the shape `α* #*` of its input,
which saves a whole phase. Down is unaffected, because the words it uses are
real paddings `w #^k`, whose letter prefix is `w` (`prefixOf_pad`).

## On the hypothesis `L = NL`

Our classes use *exactly* `f n` work cells, with no `O(·)`. We state the
hypothesis as `NSPACE(⌊log₂ m⌋) ⊆ DSPACE(⌊log₂ m⌋)` (for the alphabet
`Option α`). By the tape-compression theorem (planned for Phase 1), this follows
from `L = NL`.
-/

namespace Automata.Space

open Automata.LBA

variable {α Γ σ : Type}

/-! ## Part 1 – The padded language -/

/-- The longest prefix made of letters (`some a`), stopping at the first `#` (`none`). -/
def prefixOf : List (Option α) → List α
  | [] => []
  | some a :: u => a :: prefixOf u
  | none :: _ => []

/-- **The padded language:** words whose letter prefix `w` is in `L` and is
short, `|w| ≤ ⌊log₂ (total length)⌋`. -/
def padL (L : Set (List α)) : Set (List (Option α)) :=
  {u | prefixOf u ∈ L ∧ (prefixOf u).length ≤ Nat.log 2 u.length}

/-- The padding of `w` with `k` blanks: `w #^k`. -/
def pad (w : List α) (k : ℕ) : List (Option α) := w.map some ++ List.replicate k none

theorem prefixOf_pad (w : List α) (k : ℕ) : prefixOf (pad w k) = w := by
  induction w with
  | nil => cases k <;> rfl
  | cons a w ih =>
    change a :: prefixOf (pad w k) = a :: w
    rw [ih]

theorem pad_length (w : List α) (k : ℕ) : (pad w k).length = w.length + k := by
  simp [pad]

/-- **Padding to length `2^|w|` is faithful:** `w ∈ L ↔ w #^(2^|w| - |w|) ∈ pad(L)`. -/
theorem pad_mem_padL (L : Set (List α)) (w : List α) :
    pad w (2 ^ w.length - w.length) ∈ padL L ↔ w ∈ L := by
  have hle : w.length ≤ 2 ^ w.length := Nat.lt_two_pow_self.le
  have hlen : (pad w (2 ^ w.length - w.length)).length = 2 ^ w.length := by
    rw [pad_length]; omega
  simp only [padL, Set.mem_ofPred_eq, prefixOf_pad, hlen, Nat.log_pow (by norm_num : 1 < 2)]
  simp

theorem prefixOf_length_le : ∀ u : List (Option α), (prefixOf u).length ≤ u.length
  | [] => le_rfl
  | some a :: u => by simpa [prefixOf] using prefixOf_length_le u
  | none :: u => by simp [prefixOf]

/-- Inside the letter prefix, `u` holds exactly the letters of `prefixOf u`. -/
theorem getElem_of_lt_prefixOf :
    ∀ (u : List (Option α)) (i : ℕ) (hi : i < (prefixOf u).length) (hu : i < u.length),
      u[i] = some ((prefixOf u)[i])
  | [], _, hi, _ => by simp [prefixOf] at hi
  | none :: _, _, hi, _ => by simp [prefixOf] at hi
  | some _ :: _, 0, _, _ => by simp [prefixOf]
  | some _ :: u, i + 1, hi, hu => by
    simpa [prefixOf] using
      getElem_of_lt_prefixOf u i (by simpa [prefixOf] using hi) (by simpa using hu)

/-- Right after the letter prefix (if the word goes on), there is a `#`. -/
theorem getElem_prefixOf_length :
    ∀ (u : List (Option α)) (hu : (prefixOf u).length < u.length),
      u[(prefixOf u).length] = none
  | [], hu => by simp at hu
  | none :: _, _ => by simp [prefixOf]
  | some _ :: u, hu => by
    simpa [prefixOf] using getElem_prefixOf_length u (by simpa [prefixOf] using hu)

/-! ## Part 2 – The statement of padding -/

/-- **Down** (to be proven next): a deterministic log-space machine for `pad(L)`
yields a deterministic linear-space machine for `L`. This is a *true theorem* that
is not yet formalized. It needs a binary counter, see the module docstring.
It is recorded as a `Prop`, so results that use it must assume it explicitly. -/
def PadDown (α : Type) : Prop :=
  ∀ L : Set (List α), padL L ∈ DSPACE (Option α) (fun m => Nat.log 2 m) →
    L ∈ DSPACE α (fun n => n)

/-! ## Part 3 – Up: `L ∈ NSPACE(n) ⟹ pad(L) ∈ NSPACE(log m)`

Given a machine `N` with `n` work cells, the machine `N.padUp` runs on the padded
input `u` (letter prefix `w`, `n = |w|`) with any number `s` of work cells:

```
  Phase 1 (mark):    move both heads right together, writing N's initial work
                     tape ⊢ _ … _ ⊣ into cells 0 … n+1. Cell n+1 gets a *boundary
                     flag*. If the work tape ends before w does (n > s): reject.
  Phase 2 (rewind):  move both heads left together until the input head sees ⊢.
  Phase 3 (sim q):   run N, translating what it sees:
                       input: a letter `some a` ↦ a; a `#` or ⊣ ↦ N's ⊣;
                       work:  the cell content, with the boundary flag kept.
                     Moving right at N's right ends (the first `#`, or the
                     flagged cell) means staying, exactly as N's clamped heads do.
```

So `N.padUp` accepts `u` with `s` cells ⟺ `n ≤ s` and `N` accepts `w` with `n` cells
(`acceptsIn_padUp`). With `s = ⌊log₂ |u|⌋` this is exactly `padL`. -/

/-- The work-tape cells of the padded machine. -/
inductive Cell (Γ : Type)
  /-- the left endmarker -/
  | lC
  /-- an unused cell -/
  | blankC
  /-- the right endmarker -/
  | rC
  /-- a cell of the simulated tape; `b` marks the simulated right end -/
  | data (g : Γ) (b : Bool)
  deriving Fintype

/-- Is this the right endmarker? -/
def Cell.isRC : Cell Γ → Bool
  | .rC => true
  | _ => false

/-- What `N` sees on its input tape when the padded machine sees `x`. -/
def trIn : InSym (Option α) → InSym α
  | .lend => .lend
  | .sym (some a) => .sym a
  | .sym none => .rend
  | .rend => .rend

/-- At a simulated right end, a move to the right becomes "stay". -/
def clampR (atEnd : Bool) : Dir → Dir
  | .right => if atEnd then .stay else .right
  | .left => .left
  | .stay => .stay

/-- **The padded machine.** States: `copy` = mark phase, `rewind`, `sim q`. -/
def NTM.padUp (N : NTM α Γ σ) : NTM (Option α) (Cell Γ) (Phase σ) where
  blank := .blankC
  wl := .lC
  wr := .rC
  step
    | .copy, x, c =>
        if (trIn x).isLend then {(.copy, .right, .data N.wl false, .right)}
        else if (trIn x).isRend then {(.rewind, .stay, .data N.wr true, .stay)}
        else if c.isRC then ∅
        else {(.copy, .right, .data N.blank false, .right)}
    | .rewind, x, c =>
        if x.isLend then {(.sim N.start, .stay, c, .stay)}
        else {(.rewind, .left, c, .left)}
    | .sim q, x, .data g b =>
        (fun m => (Phase.sim m.1, clampR (trIn x).isRend m.2.1, Cell.data m.2.2.1 b,
          clampR b m.2.2.2)) '' N.step q (trIn x) g
    | .sim _, _, _ => ∅
  start := .copy
  accept := Phase.sim '' N.accept

namespace PadUp

/-! ### What the padded machine reads -/

/-- On cells `0 … n+1`, the translated padded input is exactly `⊢ w ⊣`. -/
theorem trIn_inputAt (u : List (Option α)) (i : ℕ) (hi : i ≤ (prefixOf u).length + 1) :
    trIn (inputAt u ⟨i, by have := prefixOf_length_le u; omega⟩) =
      inputAt (prefixOf u) ⟨i, by omega⟩ := by
  have hlen := prefixOf_length_le u
  have key : ∀ j (hj : j < u.length), j = (prefixOf u).length → u[j] = none := by
    rintro j hj rfl; exact getElem_prefixOf_length u hj
  unfold inputAt
  simp only []
  by_cases h0 : i = 0
  · simp [h0, trIn]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases hb : i - 1 < (prefixOf u).length
    · rw [dite_eq_left (by omega : i - 1 < u.length), dite_eq_left hb]
      simp only [List.get_eq_getElem]
      rw [getElem_of_lt_prefixOf u (i - 1) hb]
      rfl
    · rw [dite_eq_right hb]
      by_cases ha : i - 1 < u.length
      · rw [dite_eq_left ha]
        simp only [List.get_eq_getElem]
        rw [key (i - 1) ha (by omega)]
        rfl
      · rw [dite_eq_right ha]
        rfl

theorem isRend_eq (w : List α) (i : Fin (w.length + 2)) :
    (inputAt w i).isRend = decide ((i : ℕ) = w.length + 1) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact inputAt_isRend w i

/-- Moves with clamping on the bigger tape agree with moves on `N`'s tape. -/
theorem move_castLE_clampR {a b : ℕ} (h : a ≤ b) (i : Fin (a + 2)) (d : Dir) :
    ((move (Fin.castLE (by omega) i : Fin (b + 2))
      (clampR (decide ((i : ℕ) = a + 1)) d) : Fin (b + 2)) : ℕ) = (move i d : ℕ) := by
  have hi := i.isLt
  cases d with
  | left => rfl
  | stay => rfl
  | right =>
    by_cases he : (i : ℕ) = a + 1
    · simp [clampR, he, move]
    · simp only [clampR, he, decide_false, Bool.false_eq_true, ↓reduceIte, move,
        Fin.val_castLE]
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]

/-! ### The configurations of the three phases -/

section Run

variable (N : NTM α Γ σ) (u : List (Option α)) (s : ℕ)

/-- `N`'s tape `t`, written on cells `0 … n+1` (with the boundary flag on cell `n+1`);
the other cells are untouched. -/
def imgTape (t : Fin ((prefixOf u).length + 2) → Γ) : Fin (s + 2) → Cell Γ := fun j =>
  if h : (j : ℕ) ≤ (prefixOf u).length + 1 then
    .data (t ⟨j, by omega⟩) (decide ((j : ℕ) = (prefixOf u).length + 1))
  else N.padUp.workInit s j

/-- Work tape after marking the first `k` cells. -/
def markTape (k : ℕ) : Fin (s + 2) → Cell Γ := fun j =>
  if (j : ℕ) < k then imgTape N u s (N.workInit (prefixOf u).length) j
  else N.padUp.workInit s j

/-- Phase 1, about to mark cell `k`. -/
def markConf (k : ℕ) (h1 : k < u.length + 2) (h2 : k < s + 2) :
    Space.Config (Cell Γ) (Phase σ) u.length s :=
  ⟨.copy, ⟨k, h1⟩, ⟨k, h2⟩, markTape N u s k⟩

/-- Phase 2, both heads on cell `k`. -/
def rewindConf (k : ℕ) (h1 : k < u.length + 2) (h2 : k < s + 2) :
    Space.Config (Cell Γ) (Phase σ) u.length s :=
  ⟨.rewind, ⟨k, h1⟩, ⟨k, h2⟩, imgTape N u s (N.workInit (prefixOf u).length)⟩

/-- Phase 3: the image of a configuration `d` of `N` on `w`. -/
def simConf (hs : (prefixOf u).length ≤ s)
    (d : Space.Config Γ σ (prefixOf u).length (prefixOf u).length) :
    Space.Config (Cell Γ) (Phase σ) u.length s :=
  ⟨.sim d.state, Fin.castLE (by have := prefixOf_length_le u; omega) d.ihead,
    Fin.castLE (by omega) d.whead, imgTape N u s d.tape⟩

theorem imgTape_castLE (hs : (prefixOf u).length ≤ s)
    (t : Fin ((prefixOf u).length + 2) → Γ) (j : Fin ((prefixOf u).length + 2)) :
    imgTape N u s t (Fin.castLE (by omega) j) =
      .data (t j) (decide ((j : ℕ) = (prefixOf u).length + 1)) := by
  unfold imgTape
  split_ifs with h
  · rfl
  · exact absurd (Nat.le_of_lt_succ j.isLt) h

theorem imgTape_mk (t : Fin ((prefixOf u).length + 2) → Γ) (k : ℕ)
    (hk : k ≤ (prefixOf u).length + 1) (h2 : k < s + 2) :
    imgTape N u s t ⟨k, h2⟩ = .data (t ⟨k, by omega⟩) (decide (k = (prefixOf u).length + 1)) := by
  unfold imgTape
  rw [dite_eq_left hk]

/-- Writing `N`'s symbol through the image is the image of writing it. -/
theorem update_imgTape (hs : (prefixOf u).length ≤ s)
    (t : Fin ((prefixOf u).length + 2) → Γ) (j : Fin ((prefixOf u).length + 2)) (g : Γ) :
    Function.update (imgTape N u s t) (Fin.castLE (by omega) j)
        (.data g (decide ((j : ℕ) = (prefixOf u).length + 1))) =
      imgTape N u s (Function.update t j g) := by
  funext x
  by_cases hx : (x : ℕ) = j
  · have hx' : x = Fin.castLE (by omega) j := Fin.ext hx
    rw [hx', Function.update_self, imgTape_castLE N u s hs, Function.update_self]
  · rw [Function.update_of_ne (fun h => hx (by rw [h]; rfl))]
    unfold imgTape
    split_ifs with h
    · rw [Function.update_of_ne (fun h' => hx (by rw [← h'])) ]
    · rfl

theorem init_eq : N.padUp.init u s = markConf N u s 0 (by omega) (by omega) := by
  ext <;> simp [NTM.init, markConf, markTape, NTM.padUp]

theorem update_markTape (k : ℕ) (h2 : k < s + 2) :
    Function.update (markTape N u s k) ⟨k, h2⟩
        (imgTape N u s (N.workInit (prefixOf u).length) ⟨k, h2⟩) =
      markTape N u s (k + 1) := by
  funext j
  by_cases hj : j = ⟨k, h2⟩
  · subst hj
    simp [markTape]
  · rw [Function.update_of_ne hj]
    have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    simp only [markTape]
    split_ifs <;> first | rfl | omega

theorem markTape_full :
    markTape N u s ((prefixOf u).length + 2) = imgTape N u s (N.workInit (prefixOf u).length) := by
  funext j
  unfold markTape
  split_ifs with h
  · rfl
  · unfold imgTape
    rw [dite_eq_right (by omega)]

/-! ### One step from each kind of configuration -/

/-- Phase 1, cell `k ≤ n` with room on the work tape (`k ≤ s`): mark it, move right. -/
theorem next_mark {k : ℕ} (hkn : k ≤ (prefixOf u).length) (hks : k ≤ s)
    (c' : Space.Config (Cell Γ) (Phase σ) u.length s) :
    N.padUp.Next u (markConf N u s k (by have := prefixOf_length_le u; omega) (by omega)) c' ↔
      c' = markConf N u s (k + 1) (by have := prefixOf_length_le u; omega) (by omega) := by
  have hlen := prefixOf_length_le u
  have hx := trIn_inputAt u k (by omega)
  have hstep : N.padUp.step .copy (inputAt u ⟨k, by omega⟩) (markTape N u s k ⟨k, by omega⟩) =
      {(.copy, .right, imgTape N u s (N.workInit (prefixOf u).length) ⟨k, by omega⟩, .right)} := by
    have hR : (trIn (inputAt u ⟨k, by omega⟩)).isRend = false := by
      rw [hx, isRend_eq]; simp; omega
    rw [imgTape_mk N u s _ k (by omega)]
    by_cases h0 : k = 0
    · subst h0
      have hL : (trIn (inputAt u ⟨0, by omega⟩)).isLend = true := by
        rw [hx]; exact (inputAt_isLend _ _).mpr rfl
      simp only [NTM.padUp, hL, ↓reduceIte]
      simp [NTM.workInit]
    · have hL : (trIn (inputAt u ⟨k, by omega⟩)).isLend = false := by
        rw [hx]; exact Bool.eq_false_iff.mpr fun h => h0 ((inputAt_isLend _ _).mp h)
      have hC : (markTape N u s k ⟨k, by omega⟩).isRC = false := by
        have hks' : k ≠ s + 1 := by omega
        simp [markTape, NTM.workInit, NTM.padUp, Cell.isRC, h0, hks']
      simp only [NTM.padUp, hL, hR, hC, Bool.false_eq_true, ↓reduceIte]
      simp [NTM.workInit, h0]
      omega
  rw [NTM.next_iff_of_step_eq_singleton (c := markConf N u s k (by omega) (by omega)) _ hstep]
  refine iff_of_eq_right ?_ c'
  refine Space.Config.ext rfl ?_ ?_ ?_
  · exact move_right_mk _ (by omega)
  · exact move_right_mk _ (by omega)
  · exact update_markTape N u s k _

/-- Phase 1, cell `k ≤ n` but the work tape is exhausted (`k = s + 1`): reject. -/
theorem not_next_mark_full {k : ℕ} (hkn : k ≤ (prefixOf u).length) (hks : k = s + 1)
    (c' : Space.Config (Cell Γ) (Phase σ) u.length s) :
    ¬ N.padUp.Next u (markConf N u s k (by have := prefixOf_length_le u; omega) (by omega)) c' := by
  have hlen := prefixOf_length_le u
  have hx := trIn_inputAt u k (by omega)
  have hR : (trIn (inputAt u ⟨k, by omega⟩)).isRend = false := by
    rw [hx, isRend_eq]; simp; omega
  have hL : (trIn (inputAt u ⟨k, by omega⟩)).isLend = false := by
    rw [hx]; exact Bool.eq_false_iff.mpr fun h => by
      have := (inputAt_isLend _ _).mp h; simp at this; omega
  have hC : (markTape N u s k ⟨k, by omega⟩).isRC = true := by
    subst hks; simp [markTape, NTM.workInit, NTM.padUp, Cell.isRC]
  rintro ⟨q', di, g, dw, hm, -⟩
  have hm' : (q', di, g, dw) ∈ N.padUp.step .copy (inputAt u ⟨k, by omega⟩)
      (markTape N u s k ⟨k, by omega⟩) := hm
  simp [NTM.padUp, hL, hR, hC] at hm'

/-- Phase 1, cell `n + 1` (`N`'s right end): flag it, switch to phase 2. -/
theorem next_mark_last (hs : (prefixOf u).length ≤ s)
    (c' : Space.Config (Cell Γ) (Phase σ) u.length s) :
    N.padUp.Next u (markConf N u s ((prefixOf u).length + 1)
        (by have := prefixOf_length_le u; omega) (by omega)) c' ↔
      c' = rewindConf N u s ((prefixOf u).length + 1)
        (by have := prefixOf_length_le u; omega) (by omega) := by
  have hlen := prefixOf_length_le u
  have hx := trIn_inputAt u ((prefixOf u).length + 1) le_rfl
  have hR : (trIn (inputAt u ⟨(prefixOf u).length + 1, by omega⟩)).isRend = true := by
    rw [hx, isRend_eq]; simp
  have hL : (trIn (inputAt u ⟨(prefixOf u).length + 1, by omega⟩)).isLend = false := by
    rw [hx]; exact Bool.eq_false_iff.mpr fun h => by
      have := (inputAt_isLend _ _).mp h; simp at this
  have hstep : N.padUp.step .copy (inputAt u ⟨(prefixOf u).length + 1, by omega⟩)
      (markTape N u s ((prefixOf u).length + 1) ⟨(prefixOf u).length + 1, by omega⟩) =
      {(.rewind, .stay, imgTape N u s (N.workInit (prefixOf u).length)
          ⟨(prefixOf u).length + 1, by omega⟩, .stay)} := by
    rw [imgTape_mk N u s _ _ le_rfl]
    simp [NTM.padUp, hL, hR, NTM.workInit]
  rw [NTM.next_iff_of_step_eq_singleton
    (c := markConf N u s ((prefixOf u).length + 1) (by omega) (by omega)) _ hstep]
  refine iff_of_eq_right ?_ c'
  refine Space.Config.ext rfl rfl rfl ?_
  change Function.update (markTape N u s ((prefixOf u).length + 1))
      ⟨(prefixOf u).length + 1, by omega⟩
      (imgTape N u s (N.workInit (prefixOf u).length) ⟨(prefixOf u).length + 1, by omega⟩) =
    imgTape N u s (N.workInit (prefixOf u).length)
  rw [update_markTape N u s _, markTape_full]

/-- Phase 2, cell `k + 1`: move both heads left. -/
theorem next_rewind (hs : (prefixOf u).length ≤ s) {k : ℕ}
    (hk : k + 1 ≤ (prefixOf u).length + 1)
    (c' : Space.Config (Cell Γ) (Phase σ) u.length s) :
    N.padUp.Next u (rewindConf N u s (k + 1) (by have := prefixOf_length_le u; omega)
        (by omega)) c' ↔
      c' = rewindConf N u s k (by have := prefixOf_length_le u; omega) (by omega) := by
  have hlen := prefixOf_length_le u
  have hl : (inputAt u ⟨k + 1, by omega⟩).isLend = false :=
    Bool.eq_false_iff.mpr fun h => by have := (inputAt_isLend u _).mp h; simp at this
  have hstep : N.padUp.step .rewind (inputAt u ⟨k + 1, by omega⟩)
      (imgTape N u s (N.workInit (prefixOf u).length) ⟨k + 1, by omega⟩) =
      {(.rewind, .left, imgTape N u s (N.workInit (prefixOf u).length) ⟨k + 1, by omega⟩,
        .left)} := by
    simp [NTM.padUp, hl]
  rw [NTM.next_iff_of_step_eq_singleton (c := rewindConf N u s (k + 1) (by omega) (by omega))
    _ hstep]
  refine iff_of_eq_right ?_ c'
  refine Space.Config.ext rfl ?_ ?_ ?_
  · exact move_left_mk _ _
  · exact move_left_mk _ _
  · exact Function.update_eq_self _ _

/-- Phase 2, cell `0`: start simulating `N`. -/
theorem next_rewind_zero (hs : (prefixOf u).length ≤ s)
    (c' : Space.Config (Cell Γ) (Phase σ) u.length s) :
    N.padUp.Next u (rewindConf N u s 0 (by omega) (by omega)) c' ↔
      c' = simConf N u s hs (N.init (prefixOf u) (prefixOf u).length) := by
  have hl : (inputAt u ⟨0, by omega⟩).isLend = true := (inputAt_isLend u _).mpr rfl
  have hstep : N.padUp.step .rewind (inputAt u ⟨0, by omega⟩)
      (imgTape N u s (N.workInit (prefixOf u).length) ⟨0, by omega⟩) =
      {(.sim N.start, .stay, imgTape N u s (N.workInit (prefixOf u).length) ⟨0, by omega⟩,
        .stay)} := by
    simp only [NTM.padUp, hl, ↓reduceIte]
  rw [NTM.next_iff_of_step_eq_singleton (c := rewindConf N u s 0 (by omega) (by omega)) _ hstep]
  refine iff_of_eq_right ?_ c'
  refine Space.Config.ext rfl (Fin.ext rfl) (Fin.ext rfl) ?_
  exact Function.update_eq_self _ _

/-- Phase 3: the padded machine makes exactly `N`'s moves. -/
theorem next_sim (hs : (prefixOf u).length ≤ s)
    (d : Space.Config Γ σ (prefixOf u).length (prefixOf u).length)
    (c' : Space.Config (Cell Γ) (Phase σ) u.length s) :
    N.padUp.Next u (simConf N u s hs d) c' ↔
      ∃ d', N.Next (prefixOf u) d d' ∧ c' = simConf N u s hs d' := by
  have hlen := prefixOf_length_le u
  -- what the padded machine reads
  have hF1 : trIn (inputAt u (Fin.castLE (by omega) d.ihead)) = inputAt (prefixOf u) d.ihead :=
    trIn_inputAt u d.ihead (Nat.le_of_lt_succ d.ihead.isLt)
  set b := decide ((d.whead : ℕ) = (prefixOf u).length + 1) with hb
  set f : σ × Dir × Γ × Dir → Phase σ × Dir × Cell Γ × Dir := fun m =>
    (Phase.sim m.1, clampR (trIn (inputAt u (Fin.castLE (by omega) d.ihead))).isRend m.2.1,
      Cell.data m.2.2.1 b, clampR b m.2.2.2) with hf
  have hstep : N.padUp.step (simConf N u s hs d).state
      (inputAt u (simConf N u s hs d).ihead)
      ((simConf N u s hs d).tape (simConf N u s hs d).whead) =
      f '' N.step d.state (trIn (inputAt u (Fin.castLE (by omega) d.ihead))) (d.tape d.whead) := by
    change N.padUp.step (.sim d.state) _ (imgTape N u s d.tape (Fin.castLE (by omega) d.whead)) = _
    rw [imgTape_castLE N u s hs]
    rfl
  -- the configuration reached by a move of `N`
  have hres : ∀ q₀ di₀ g₀ dw₀,
      (⟨Phase.sim q₀, move (simConf N u s hs d).ihead
          (clampR (trIn (inputAt u (Fin.castLE (by omega) d.ihead))).isRend di₀),
        move (simConf N u s hs d).whead (clampR b dw₀),
        Function.update (simConf N u s hs d).tape (simConf N u s hs d).whead
          (Cell.data g₀ b)⟩ : Space.Config (Cell Γ) (Phase σ) u.length s) =
      simConf N u s hs ⟨q₀, move d.ihead di₀, move d.whead dw₀,
        Function.update d.tape d.whead g₀⟩ := by
    intro q₀ di₀ g₀ dw₀
    refine Space.Config.ext rfl (Fin.ext ?_) (Fin.ext ?_) ?_
    · rw [hF1, isRend_eq]
      exact move_castLE_clampR (prefixOf_length_le u) d.ihead di₀
    · exact move_castLE_clampR hs d.whead dw₀
    · exact update_imgTape N u s hs d.tape d.whead g₀
  constructor
  · rintro ⟨q', di', g', dw', hm, rfl⟩
    rw [hstep] at hm
    obtain ⟨⟨q₀, di₀, g₀, dw₀⟩, h₀, he⟩ := hm
    simp only [hf, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    rw [hF1] at h₀
    exact ⟨_, ⟨q₀, di₀, g₀, dw₀, h₀, rfl⟩, hres q₀ di₀ g₀ dw₀⟩
  · rintro ⟨d', ⟨q₀, di₀, g₀, dw₀, h₀, rfl⟩, rfl⟩
    refine ⟨.sim q₀, _, .data g₀ b, _, ?_, (hres q₀ di₀ g₀ dw₀).symm⟩
    rw [hstep]
    exact ⟨(q₀, di₀, g₀, dw₀), by rw [hF1]; exact h₀, rfl⟩

/-! ### Completeness -/

theorem reach_mark : ∀ k (hkn : k ≤ (prefixOf u).length + 1) (hks : k ≤ s + 1),
    Relation.ReflTransGen (N.padUp.Next u) (N.padUp.init u s)
      (markConf N u s k (by have := prefixOf_length_le u; omega) (by omega)) := by
  intro k
  induction k with
  | zero => intro _ _; rw [init_eq]
  | succ k ih =>
    intro hkn hks
    exact (ih (by omega) (by omega)).tail ((next_mark N u s (by omega) (by omega) _).mpr rfl)

theorem reach_rewind (hs : (prefixOf u).length ≤ s) :
    ∀ j k (hk : k + j = (prefixOf u).length + 1),
      Relation.ReflTransGen (N.padUp.Next u) (N.padUp.init u s)
        (rewindConf N u s k (by have := prefixOf_length_le u; omega) (by omega)) := by
  intro j
  induction j with
  | zero =>
    intro k hk
    obtain rfl : k = (prefixOf u).length + 1 := by omega
    exact (reach_mark N u s _ le_rfl (by omega)).tail ((next_mark_last N u s hs _).mpr rfl)
  | succ j ih =>
    intro k hk
    exact (ih (k + 1) (by omega)).tail ((next_rewind N u s hs (by omega) _).mpr rfl)

theorem reach_sim (hs : (prefixOf u).length ≤ s)
    {d : Space.Config Γ σ (prefixOf u).length (prefixOf u).length}
    (hd : Relation.ReflTransGen (N.Next (prefixOf u))
      (N.init (prefixOf u) (prefixOf u).length) d) :
    Relation.ReflTransGen (N.padUp.Next u) (N.padUp.init u s) (simConf N u s hs d) := by
  induction hd with
  | refl =>
    exact (reach_rewind N u s hs ((prefixOf u).length + 1) 0 (by omega)).tail
      ((next_rewind_zero N u s hs _).mpr rfl)
  | tail _ h ih => exact ih.tail ((next_sim N u s hs _ _).mpr ⟨_, h, rfl⟩)

/-! ### Soundness -/

/-- The kinds of reachable configurations. -/
def Good (c : Space.Config (Cell Γ) (Phase σ) u.length s) : Prop :=
  (∃ k, ∃ hkn : k ≤ (prefixOf u).length + 1, ∃ hks : k ≤ s + 1,
      c = markConf N u s k (by have := prefixOf_length_le u; omega) (by omega)) ∨
  (∃ hs : (prefixOf u).length ≤ s,
    (∃ k, ∃ hk : k ≤ (prefixOf u).length + 1,
      c = rewindConf N u s k (by have := prefixOf_length_le u; omega) (by omega)) ∨
    (∃ d, Relation.ReflTransGen (N.Next (prefixOf u))
        (N.init (prefixOf u) (prefixOf u).length) d ∧ c = simConf N u s hs d))

theorem good_of_reach {c : Space.Config (Cell Γ) (Phase σ) u.length s}
    (h : Relation.ReflTransGen (N.padUp.Next u) (N.padUp.init u s) c) : Good N u s c := by
  induction h with
  | refl => exact Or.inl ⟨0, by omega, by omega, init_eq N u s⟩
  | tail _ hstep ih =>
    rcases ih with ⟨k, hkn, hks, rfl⟩ | ⟨hs, ⟨k, hk, rfl⟩ | ⟨d, hd, rfl⟩⟩
    · rcases Nat.lt_or_ge k ((prefixOf u).length + 1) with hlt | hge
      · rcases Nat.lt_or_ge k (s + 1) with hlt' | hge'
        · exact Or.inl ⟨k + 1, by omega, by omega,
            (next_mark N u s (by omega) (by omega) _).mp hstep⟩
        · exact absurd hstep (not_next_mark_full N u s (by omega) (by omega) _)
      · obtain rfl : k = (prefixOf u).length + 1 := by omega
        have hs : (prefixOf u).length ≤ s := by omega
        exact Or.inr ⟨hs, Or.inl ⟨_, le_rfl, (next_mark_last N u s hs _).mp hstep⟩⟩
    · cases k with
      | zero =>
        exact Or.inr ⟨hs, Or.inr ⟨_, .refl, (next_rewind_zero N u s hs _).mp hstep⟩⟩
      | succ k =>
        exact Or.inr ⟨hs, Or.inl ⟨k, by omega, (next_rewind N u s hs hk _).mp hstep⟩⟩
    · obtain ⟨d', hd', rfl⟩ := (next_sim N u s hs d _).mp hstep
      exact Or.inr ⟨hs, Or.inr ⟨d', hd.tail hd', rfl⟩⟩

end Run

end PadUp

open PadUp in
/-- **The padded machine is correct:** with `s` work cells it accepts `u` iff the
letter prefix `w` of `u` fits (`|w| ≤ s`) and `N` accepts `w` with `|w|` cells. -/
theorem NTM.acceptsIn_padUp (N : NTM α Γ σ) (u : List (Option α)) (s : ℕ) :
    N.padUp.AcceptsIn u s ↔
      (prefixOf u).length ≤ s ∧ N.AcceptsIn (prefixOf u) (prefixOf u).length := by
  constructor
  · rintro ⟨c, hc, q, hq, he⟩
    rcases PadUp.good_of_reach N u s hc with ⟨k, _, _, rfl⟩ | ⟨hs, ⟨k, _, rfl⟩ | ⟨d, hd, rfl⟩⟩
    · cases he
    · cases he
    · exact ⟨hs, d, hd, (Phase.sim.inj he) ▸ hq⟩
  · rintro ⟨hs, d, hd, hacc⟩
    exact ⟨PadUp.simConf N u s hs d, PadUp.reach_sim N u s hs hd, d.state, hacc, rfl⟩

/-- **Up:** `L ∈ NSPACE(n) ⟹ pad(L) ∈ NSPACE(⌊log₂ m⌋)`. -/
theorem padL_mem_nspace {L : Set (List α)} (hL : L ∈ NSPACE α (fun n => n)) :
    padL L ∈ NSPACE (Option α) (fun m => Nat.log 2 m) := by
  obtain ⟨Γ, σ, hΓ, hσ, N, rfl⟩ := hL
  refine ⟨Cell Γ, Phase σ, inferInstance, inferInstance, N.padUp, ?_⟩
  ext u
  change N.padUp.AcceptsIn u (Nat.log 2 u.length) ↔
    N.AcceptsIn (prefixOf u) (prefixOf u).length ∧ (prefixOf u).length ≤ Nat.log 2 u.length
  rw [N.acceptsIn_padUp]
  exact and_comm

/-! ## Part 4 – The padding theorem -/

/-- **Padding theorem (conditional on `PadDown`, which is still to be formalized).**
If nondeterministic log space collapses to deterministic log space (`L = NL`),
then nondeterministic linear space collapses to deterministic linear space. -/
theorem nspace_linear_subset_dspace_linear
    (hLNL : NSPACE (Option α) (fun m => Nat.log 2 m) ⊆ DSPACE (Option α) (fun m => Nat.log 2 m))
    (hdown : PadDown α) :
    NSPACE α (fun n => n) ⊆ DSPACE α (fun n => n) :=
  fun L hL => hdown L (hLNL (padL_mem_nspace hL))

end Automata.Space
