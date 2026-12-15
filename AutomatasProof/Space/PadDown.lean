/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.VirtualPad
import AutomatasProof.Space.DetSim
import AutomatasProof.Space.Counter
import Mathlib.Tactic.DeriveFintype

/-!
# Down: `pad(L) ∈ DSPACE(log m) ⟹ L ∈ DSPACE(n)`

Let `D` be a deterministic machine for `pad(L)` that uses `⌊log₂ m⌋` work cells on
inputs of length `m`. We build a deterministic machine `E = PadDown.E D` that, on
input `w` (length `n`), uses `n` work cells and **simulates `D` on the virtual input
`vpad w = w #^(2ⁿ − 1)`**. That virtual input is never written down.

Since `⌊log₂ |vpad w|⌋ = n` (`log_vpad_length`), `D` itself uses exactly `n` work
cells, so `E` keeps `D`'s work tape cell by cell.

## The work tape of `E`: four tracks per cell

```
  g     : D's symbol in this cell
  bit   : one bit of the counter e (cells 1 … n, least significant first)
  mark  : true exactly at D's work-head position
  tag   : L (cell 0), M (cells 1 … n), R (cell n+1); never changes
```

## Where is `D`'s input head?

`D`'s head position `p` on the virtual input is kept as follows. If `p ≤ n + 1`,
`E`'s own input head is at `p` and the counter is `0`. Otherwise `E`'s input head
waits on cell `n + 1` and the counter holds `e = p − (n + 1)`. The virtual input
shows `#` there, except `⊣` when `e = 2ⁿ − 1` (all ones).

## One step of `D` (the state `ready q` is the *milestone*)

* **Input head on `w`** (`E` does not see `⊣`): `D` reads what `E` reads. Apply
  `D`'s move: write, move both heads, clear the mark, then (`setMark`) put the
  mark on the new work cell. 2 steps.
* **Input head in the padding** (`E` sees `⊣`):
  `goL` to cell 0 → `scan` the counter to cell `n+1`, computing *all ones* and
  *all zeros* → `back` left to the mark → apply `D`'s move (reading `⊣` if all
  ones, `#` otherwise) → `setMark` → if `D`'s input head moved inside the padding,
  `goL` → `run` the counter increment/decrement → `goL` → `findR` the mark.

## Proof

Every non-`ready` configuration is *intermediate*. Each phase is a loop with its
own lemma. They are chained into `macro_low` / `macro_high`: one step of `D`
is one `Via` path of `E` between milestones. `DetSim.sound` and
`DetSim.complete` then give `E accepts w ⟺ D accepts vpad w` (`E_accepts_iff`),
and therefore `PadDown` (`padDown`).
-/

namespace Automata.Space

open Automata.LBA (Dir move)
open DetSim Counter

namespace PadDown

/-! ## Part 1 – The machine -/

/-- Fixed position tags: left end, middle, right end. -/
inductive Tag
  | L
  | M
  | R
  deriving DecidableEq, Fintype

/-- A work cell of `E`: four tracks. -/
structure ECell (Γ : Type) where
  /-- `D`'s symbol -/
  g : Γ
  /-- a counter bit -/
  bit : Bool
  /-- `D`'s work head is here -/
  mark : Bool
  /-- position tag -/
  tag : Tag
  deriving Fintype

/-- Counter operations. -/
inductive Op
  | nop
  | inc
  | dec
  deriving DecidableEq, Fintype

/-- What to do when `goL` reaches the left end. -/
inductive Kind
  | test
  | run (o : Op)
  | find
  deriving Fintype

/-- The control states of `E` (each carries `D`'s state `q`). -/
inductive St (σ : Type)
  | ready (q : σ)
  | setMark (q : σ) (o : Op)
  | goL (q : σ) (k : Kind)
  | scan (q : σ) (ones zeros : Bool)
  | back (q : σ) (ones zeros : Bool)
  | run (q : σ) (o : Op)
  | findR (q : σ)
  deriving Fintype

/-- Milestone states. -/
def St.isReady {σ : Type} : St σ → Bool
  | .ready _ => true
  | _ => false

/-- Which counter operation `D`'s input move needs (inside the padding). -/
def opOf (di : Dir) (ones zeros : Bool) : Op :=
  match di with
  | .right => if ones then .nop else .inc
  | .left => if zeros then .nop else .dec
  | .stay => .nop

/-- How `E`'s own input head moves (inside the padding): only when leaving it. -/
def inMove (di : Dir) (zeros : Bool) : Dir :=
  match di with
  | .left => if zeros then .left else .stay
  | _ => .stay

/-- The virtual symbol inside the padding. -/
def vsym {α : Type} (ones : Bool) : InSym (Option α) := if ones then .rend else .sym none

variable {α Γ σ : Type}

/-- **The simulating machine.** -/
def E (D : DTM (Option α) Γ σ) : DTM α (ECell Γ) (St σ) where
  blank := ⟨D.blank, false, false, .M⟩
  wl := ⟨D.wl, false, true, .L⟩
  wr := ⟨D.wr, false, false, .R⟩
  step
    | .ready q, x, c =>
        if x.isRend then some (.goL q .test, .stay, c, .stay)
        else (D.step q (liftIn x) c.g).map fun m =>
          (.setMark m.1 .nop, m.2.1, ⟨m.2.2.1, c.bit, false, c.tag⟩, m.2.2.2)
    | .setMark q o, _, c =>
        some (if o = .nop then .ready q else .goL q (.run o), .stay,
          ⟨c.g, c.bit, true, c.tag⟩, .stay)
    | .goL q k, _, c =>
        if c.tag = .L then
          match k with
          | .test => some (.scan q true true, .stay, c, .stay)
          | .run o => some (.run q o, .stay, c, .right)
          | .find => some (.findR q, .stay, c, .stay)
        else some (.goL q k, .stay, c, .left)
    | .scan q o z, _, c =>
        match c.tag with
        | .L => some (.scan q o z, .stay, c, .right)
        | .M => some (.scan q (o && c.bit) (z && !c.bit), .stay, c, .right)
        | .R => some (.back q o z, .stay, c, .stay)
    | .back q o z, _, c =>
        if c.mark then
          (D.step q (vsym o) c.g).map fun m =>
            (.setMark m.1 (opOf m.2.1 o z), inMove m.2.1 z, ⟨m.2.2.1, c.bit, false, c.tag⟩,
              m.2.2.2)
        else some (.back q o z, .stay, c, .left)
    | .run q .inc, _, c =>
        if c.bit then some (.run q .inc, .stay, ⟨c.g, false, c.mark, c.tag⟩, .right)
        else some (.goL q .find, .stay, ⟨c.g, true, c.mark, c.tag⟩, .stay)
    | .run q .dec, _, c =>
        if c.bit then some (.goL q .find, .stay, ⟨c.g, false, c.mark, c.tag⟩, .stay)
        else some (.run q .dec, .stay, ⟨c.g, true, c.mark, c.tag⟩, .right)
    | .run _ .nop, _, _ => none
    | .findR q, _, c =>
        if c.mark then some (.ready q, .stay, c, .stay) else some (.findR q, .stay, c, .right)
  start := .ready D.start
  accept := {s | ∃ q ∈ D.accept, s = .ready q}

/-! ## Part 2 – Tape images -/

section Img

variable {n : ℕ}

/-- The fixed tag of cell `j`. -/
def tagOf (j : Fin (n + 2)) : Tag :=
  if (j : ℕ) = 0 then .L else if (j : ℕ) = n + 1 then .R else .M

/-- Counter bits `l` laid out on cells `1 … n`. -/
def bitsOf (l : List Bool) : Fin (n + 2) → Bool := fun j =>
  if (j : ℕ) = 0 then false else l.getD ((j : ℕ) - 1) false

/-- The mark track with the mark on cell `h`. -/
def markAt (h : Fin (n + 2)) : Fin (n + 2) → Bool := fun j => decide (j = h)

/-- The whole work tape of `E`, track by track. -/
def img (t : Fin (n + 2) → Γ) (b mk : Fin (n + 2) → Bool) : Fin (n + 2) → ECell Γ :=
  fun j => ⟨t j, b j, mk j, tagOf j⟩

theorem tagOf_zero (h : 0 < n + 2) : tagOf (⟨0, h⟩ : Fin (n + 2)) = .L := by simp [tagOf]

theorem tagOf_last (h : n + 1 < n + 2) : tagOf (⟨n + 1, h⟩ : Fin (n + 2)) = .R := by
  simp [tagOf]

theorem tagOf_mid {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) (h : j < n + 2) :
    tagOf (⟨j, h⟩ : Fin (n + 2)) = .M := by
  have a : j ≠ 0 := by omega
  have b : j ≠ n + 1 := by omega
  simp [tagOf, a, b]

theorem tagOf_ne_L {j : ℕ} (h1 : 1 ≤ j) (h : j < n + 2) : tagOf (⟨j, h⟩ : Fin (n + 2)) ≠ .L := by
  have a : j ≠ 0 := by omega
  simp only [tagOf, a, ↓reduceIte]
  split_ifs <;> simp

theorem update_img (t : Fin (n + 2) → Γ) (b mk : Fin (n + 2) → Bool) (j : Fin (n + 2))
    (g : Γ) (x k : Bool) :
    Function.update (img t b mk) j ⟨g, x, k, tagOf j⟩ =
      img (Function.update t j g) (Function.update b j x) (Function.update mk j k) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [img]
  · simp [img, Function.update_of_ne hi]

theorem update_markAt_self (h : Fin (n + 2)) :
    Function.update (markAt h) h false = fun _ => false := by
  funext j
  by_cases hj : j = h
  · subst hj; simp
  · simp [markAt, hj]

theorem update_false_markAt (h : Fin (n + 2)) :
    Function.update (fun _ : Fin (n + 2) => false) h true = markAt h := by
  funext j
  by_cases hj : j = h
  · subst hj; simp [markAt]
  · simp [markAt, hj]

/-- Writing bit `y` at the cell of `x`, in a counter written as `P ++ x :: S`. -/
theorem update_bitsOf (P S : List Bool) (x y : Bool) (i : ℕ) (hi : i = P.length + 1)
    (hb : i < n + 2) :
    Function.update (bitsOf (n := n) (P ++ x :: S)) ⟨i, hb⟩ y = bitsOf (P ++ y :: S) := by
  subst hi
  funext j
  by_cases hj : j = ⟨P.length + 1, hb⟩
  · subst hj
    simp [bitsOf, List.getD_eq_getElem?_getD]
  · rw [Function.update_of_ne hj]
    have hj' : (j : ℕ) ≠ P.length + 1 := fun h => hj (Fin.ext h)
    simp only [bitsOf]
    split_ifs with h0
    · rfl
    · rcases Nat.lt_or_ge ((j : ℕ) - 1) P.length with hlt | hge
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) - 1 - P.length = k + 1 :=
          ⟨(j : ℕ) - 1 - P.length - 1, by omega⟩
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hk]

theorem bitsOf_succ (l : List Bool) (i : ℕ) (h : i + 1 < n + 2) :
    bitsOf (n := n) l ⟨i + 1, h⟩ = l.getD i false := by
  simp [bitsOf]

end Img

theorem toBits_zero (n : ℕ) : toBits n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [toBits, ih, List.replicate_succ]

theorem all_take_succ (l : List Bool) (f : Bool → Bool) (i : ℕ) (hi : i < l.length) :
    (l.take (i + 1)).all f = ((l.take i).all f && f (l.getD i false)) := by
  have hd : l.getD i false = l[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [List.take_succ_eq_append_getElem hi, hd, List.all_append]
  simp only [List.all_cons, List.all_nil, Bool.and_true]

/-! ## Part 3 – Steps and loops of `E` -/

section Loops

variable (D : DTM (Option α) Γ σ) (w : List α)

/-- Configurations of `E` on `w` (with `n = |w|` work cells). -/
abbrev ECfg (Γ σ : Type) (n : ℕ) := Space.Config (ECell Γ) (St σ) n n

/-- `E`'s step relation on `w`. -/
abbrev S : ECfg Γ σ w.length → ECfg Γ σ w.length → Prop := (E D).toNTM.Next w

/-- Intermediate (non-milestone) configurations. -/
def NR (c : ECfg Γ σ w.length) : Prop := c.state.isReady = false

/-- A step into an intermediate configuration. -/
def PS (a b : ECfg Γ σ w.length) : Prop := S D w a b ∧ NR w b

/-- One step of `E`, from its transition. -/
theorem enext_mk {s s' : St σ} {r r' h h' : Fin (w.length + 2)}
    {T T' : Fin (w.length + 2) → ECell Γ} {di dw : Dir} {g : ECell Γ}
    (hstep : (E D).step s (inputAt w r) (T h) = some (s', di, g, dw))
    (hr : r' = move r di) (hh : h' = move h dw) (hT : T' = Function.update T h g) :
    S D w ⟨s, r, h, T⟩ ⟨s', r', h', T'⟩ := by
  subst hr hh hT
  exact ⟨_, _, _, _, hstep, rfl⟩

/-- No step of `E` when its transition is undefined. -/
theorem estuck {c : ECfg Γ σ w.length}
    (h : (E D).step c.state (inputAt w c.ihead) (c.tape c.whead) = none) (c' : ECfg Γ σ w.length) :
    ¬ S D w c c' := by
  rintro ⟨q', di, g, dw, hm, -⟩
  have hm' : (E D).step c.state (inputAt w c.ihead) (c.tape c.whead) = some (q', di, g, dw) := hm
  rw [h] at hm'
  cases hm'

/-- A path through intermediate configurations, followed by one last step, is `Via`. -/
theorem via_of_path {x y z : ECfg Γ σ w.length}
    (hp : Relation.ReflTransGen (PS D w) x y) (hs : S D w y z) : Via (S D w) (NR w) x z := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact .single hs
  | head h _ ih => exact .cons h.1 h.2 ih

/-- A path through intermediate configurations, from a milestone to an intermediate one. -/
theorem eq_or_via_of_path {x z : ECfg Γ σ w.length}
    (hp : Relation.ReflTransGen (PS D w) x z) : x = z ∨ (Via (S D w) (NR w) x z ∧ NR w z) := by
  rcases Relation.ReflTransGen.cases_tail hp with rfl | ⟨y, hxy, hyz⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨via_of_path D w hxy hyz.1, hyz.2⟩

variable {D w}

/-- `goL`: walk left to cell 0. -/
theorem goL_loop (q : σ) (k : Kind) (r : Fin (w.length + 2)) (t : Fin (w.length + 2) → Γ)
    (b mk : Fin (w.length + 2) → Bool) :
    ∀ j (hj : j < w.length + 2), Relation.ReflTransGen (PS D w)
      ⟨.goL q k, r, ⟨j, hj⟩, img t b mk⟩ ⟨.goL q k, r, ⟨0, by omega⟩, img t b mk⟩ := by
  intro j
  induction j with
  | zero => intro _; exact .refl
  | succ j ih =>
    intro hj
    refine .head ⟨enext_mk D w (s' := .goL q k) (di := .stay) (dw := .left)
      (g := img t b mk ⟨j + 1, hj⟩) ?_ rfl (move_left_mk _ _).symm
      (Function.update_eq_self _ _).symm, rfl⟩ (ih (by omega))
    have htag := tagOf_ne_L (n := w.length) (j := j + 1) (by omega) hj
    simp [E, img, htag]

/-- `findR`: walk right to the mark. -/
theorem findR_loop (q : σ) (r : Fin (w.length + 2)) (t : Fin (w.length + 2) → Γ)
    (b : Fin (w.length + 2) → Bool) (h : Fin (w.length + 2)) :
    ∀ k j (hj : j < w.length + 2), j + k = h.val → Relation.ReflTransGen (PS D w)
      ⟨.findR q, r, ⟨j, hj⟩, img t b (markAt h)⟩ ⟨.findR q, r, h, img t b (markAt h)⟩ := by
  intro k
  induction k with
  | zero =>
    intro j hj hjk
    have : (⟨j, hj⟩ : Fin (w.length + 2)) = h := Fin.ext (by simp; omega)
    rw [this]
  | succ k ih =>
    intro j hj hjk
    have hm : markAt h ⟨j, hj⟩ = false := by
      simp only [markAt, decide_eq_false_iff_not]; intro he; rw [← he] at hjk; simp at hjk
    refine .head ⟨enext_mk D w (s' := .findR q) (di := .stay) (dw := .right)
      (g := img t b (markAt h) ⟨j, hj⟩) ?_ rfl (move_right_mk _ (by omega)).symm
      (Function.update_eq_self _ _).symm, rfl⟩ (ih (j + 1) (by omega) (by omega))
    simp [E, img, hm]

/-- `back`: walk left to the mark. -/
theorem back_loop (q : σ) (o z : Bool) (r : Fin (w.length + 2)) (t : Fin (w.length + 2) → Γ)
    (b : Fin (w.length + 2) → Bool) (h : Fin (w.length + 2)) :
    ∀ k j (hj : j < w.length + 2), j = h.val + k → Relation.ReflTransGen (PS D w)
      ⟨.back q o z, r, ⟨j, hj⟩, img t b (markAt h)⟩ ⟨.back q o z, r, h, img t b (markAt h)⟩ := by
  intro k
  induction k with
  | zero =>
    intro j hj hjk
    have : (⟨j, hj⟩ : Fin (w.length + 2)) = h := Fin.ext (by simp; omega)
    rw [this]
  | succ k ih =>
    intro j hj hjk
    have hm : markAt h ⟨j, hj⟩ = false := by
      simp only [markAt, decide_eq_false_iff_not]; intro he; rw [← he] at hjk; simp at hjk
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine .head ⟨enext_mk D w (s' := .back q o z) (di := .stay) (dw := .left)
      (g := img t b (markAt h) ⟨j' + 1, hj⟩) ?_ rfl (move_left_mk _ _).symm
      (Function.update_eq_self _ _).symm, rfl⟩ (ih j' (by omega) (by omega))
    simp [E, img, hm]

/-- `scan`: walk right over the counter, accumulating *all ones* / *all zeros*. -/
theorem scan_loop (q : σ) (r : Fin (w.length + 2)) (t : Fin (w.length + 2) → Γ)
    (mk : Fin (w.length + 2) → Bool) (l : List Bool) (hl : l.length = w.length) :
    ∀ i (hi : i ≤ w.length), Relation.ReflTransGen (PS D w)
      ⟨.scan q true true, r, ⟨1, by omega⟩, img t (bitsOf l) mk⟩
      ⟨.scan q ((l.take i).all id) ((l.take i).all fun x => !x), r, ⟨i + 1, by omega⟩,
        img t (bitsOf l) mk⟩ := by
  intro i
  induction i with
  | zero => intro _; exact .refl
  | succ i ih =>
    intro hi
    refine (ih (by omega)).tail ⟨enext_mk D w (di := .stay) (dw := .right)
      (g := img t (bitsOf l) mk ⟨i + 1, by omega⟩) ?_ rfl (move_right_mk _ (by omega)).symm
      (Function.update_eq_self _ _).symm, rfl⟩
    rw [all_take_succ _ _ _ (by omega), all_take_succ _ _ _ (by omega)]
    have htag := tagOf_mid (n := w.length) (j := i + 1) (by omega) (by omega) (by omega)
    simp [E, img, htag, bitsOf_succ]

/-- `run inc`: carry through the `1`s, then set the first `0` to `1`. -/
theorem run_inc (q : σ) (r : Fin (w.length + 2)) (t : Fin (w.length + 2) → Γ)
    (mk : Fin (w.length + 2) → Bool) :
    ∀ (Sf P : List Bool) (i : ℕ) (hi : i = P.length + 1) (hn : P.length + Sf.length = w.length),
      Sf.all id = false → ∃ j, Relation.ReflTransGen (PS D w)
        ⟨.run q .inc, r, ⟨i, by omega⟩, img t (bitsOf (P ++ Sf)) mk⟩
        ⟨.goL q .find, r, j, img t (bitsOf (P ++ inc Sf)) mk⟩ := by
  intro Sf
  induction Sf with
  | nil => intro _ _ _ _ h; simp at h
  | cons x Sf ih =>
    intro P i hi hn hall
    have hn' : P.length + Sf.length + 1 = w.length := by simp at hn; omega
    have hb : bitsOf (n := w.length) (P ++ x :: Sf) ⟨i, by omega⟩ = x := by
      subst hi; simp [bitsOf, List.getD_eq_getElem?_getD]
    have hi2 : i < w.length + 2 := by omega
    have htag := tagOf_mid (n := w.length) (j := i) (by omega) (by omega) hi2
    cases x with
    | false =>
      refine ⟨⟨i, hi2⟩, .single ⟨enext_mk D w (s' := .goL q .find) (di := .stay)
        (dw := .stay) (g := ⟨t ⟨i, hi2⟩, true, mk ⟨i, hi2⟩, tagOf ⟨i, hi2⟩⟩)
        ?_ rfl rfl ?_, rfl⟩⟩
      · simp [E, img, hb, htag]
      · rw [update_img, update_bitsOf P Sf false true i hi, Function.update_eq_self,
          Function.update_eq_self]
        rfl
    | true =>
      have hall' : Sf.all id = false := by simpa using hall
      obtain ⟨j, hj⟩ := ih (P ++ [false]) (i + 1) (by simp [hi]) (by simp; omega) hall'
      refine ⟨j, .head (b := ⟨.run q .inc, r, ⟨i + 1, by omega⟩,
          img t (bitsOf (P ++ [false] ++ Sf)) mk⟩)
        ⟨enext_mk D w (s' := .run q .inc) (di := .stay) (dw := .right)
        (g := ⟨t ⟨i, hi2⟩, false, mk ⟨i, hi2⟩, tagOf ⟨i, hi2⟩⟩)
        ?_ rfl (move_right_mk (k := i) _ (by omega)).symm ?_, by rfl⟩ ?_⟩
      · simp [E, img, hb, htag]
      · rw [update_img, update_bitsOf P Sf true false i hi, Function.update_eq_self,
          Function.update_eq_self]
        simp
      · simpa [inc] using hj

/-- `run dec`: borrow through the `0`s, then set the first `1` to `0`. -/
theorem run_dec (q : σ) (r : Fin (w.length + 2)) (t : Fin (w.length + 2) → Γ)
    (mk : Fin (w.length + 2) → Bool) :
    ∀ (Sf P : List Bool) (i : ℕ) (hi : i = P.length + 1) (hn : P.length + Sf.length = w.length),
      Sf.all (fun x => !x) = false → ∃ j, Relation.ReflTransGen (PS D w)
        ⟨.run q .dec, r, ⟨i, by omega⟩, img t (bitsOf (P ++ Sf)) mk⟩
        ⟨.goL q .find, r, j, img t (bitsOf (P ++ dec Sf)) mk⟩ := by
  intro Sf
  induction Sf with
  | nil => intro _ _ _ _ h; simp at h
  | cons x Sf ih =>
    intro P i hi hn hall
    have hn' : P.length + Sf.length + 1 = w.length := by simp at hn; omega
    have hb : bitsOf (n := w.length) (P ++ x :: Sf) ⟨i, by omega⟩ = x := by
      subst hi; simp [bitsOf, List.getD_eq_getElem?_getD]
    have hi2 : i < w.length + 2 := by omega
    have htag := tagOf_mid (n := w.length) (j := i) (by omega) (by omega) hi2
    cases x with
    | true =>
      refine ⟨⟨i, hi2⟩, .single ⟨enext_mk D w (s' := .goL q .find) (di := .stay)
        (dw := .stay) (g := ⟨t ⟨i, hi2⟩, false, mk ⟨i, hi2⟩, tagOf ⟨i, hi2⟩⟩)
        ?_ rfl rfl ?_, rfl⟩⟩
      · simp [E, img, hb, htag]
      · rw [update_img, update_bitsOf P Sf true false i hi, Function.update_eq_self,
          Function.update_eq_self]
        rfl
    | false =>
      have hall' : Sf.all (fun x => !x) = false := by simpa using hall
      obtain ⟨j, hj⟩ := ih (P ++ [true]) (i + 1) (by simp [hi]) (by simp; omega) hall'
      refine ⟨j, .head (b := ⟨.run q .dec, r, ⟨i + 1, by omega⟩,
          img t (bitsOf (P ++ [true] ++ Sf)) mk⟩)
        ⟨enext_mk D w (s' := .run q .dec) (di := .stay) (dw := .right)
        (g := ⟨t ⟨i, hi2⟩, true, mk ⟨i, hi2⟩, tagOf ⟨i, hi2⟩⟩)
        ?_ rfl (move_right_mk (k := i) _ (by omega)).symm ?_, by rfl⟩ ?_⟩
      · simp [E, img, hb, htag]
      · rw [update_img, update_bitsOf P Sf false true i hi, Function.update_eq_self,
          Function.update_eq_self]
        simp
      · simpa [dec] using hj

end Loops

theorem move_val_left {m : ℕ} (i : Fin (m + 1)) : (move i .left).val = i.val - 1 := rfl

theorem move_val_stay {m : ℕ} (i : Fin (m + 1)) : (move i .stay).val = i.val := rfl

theorem move_val_right {m : ℕ} (i : Fin (m + 1)) :
    (move i .right).val = if i.val + 1 < m + 1 then i.val + 1 else i.val := by
  simp only [move]; split_ifs <;> rfl

/-! ## Part 4 – Milestones and one macro-step -/

section Macro

variable (D : DTM (Option α) Γ σ) (w : List α)

/-- Configurations of `D` on the virtual input, with `n` work cells. -/
abbrev DCfg (Γ σ : Type) (w : List α) := Space.Config Γ σ (vpad w).length w.length

/-- `E`'s input head for `D`'s input head `p`. -/
def rOf (p : Fin ((vpad w).length + 2)) : Fin (w.length + 2) :=
  ⟨min p.val (w.length + 1), by omega⟩

/-- **The milestone** of a configuration `d` of `D`. -/
def φ (d : DCfg Γ σ w) : ECfg Γ σ w.length :=
  ⟨.ready d.state, rOf w d.ihead, d.whead,
    img d.tape (bitsOf (toBits w.length (d.ihead.val - (w.length + 1)))) (markAt d.whead)⟩

/-- `E` starts at the milestone of `D`'s start. -/
theorem init_eq : (E D).toNTM.init w w.length = φ w ((D.toNTM).init (vpad w) w.length) := by
  refine Space.Config.ext rfl (Fin.ext (by simp [NTM.init, φ, rOf])) rfl ?_
  funext j
  simp only [NTM.init, φ, img, NTM.workInit, DTM.toNTM, E]
  simp only [tagOf, bitsOf, markAt]
  by_cases h0 : (j : ℕ) = 0
  · have : j = 0 := Fin.ext h0
    subst this
    simp
  · have hj0 : j ≠ 0 := fun h => h0 (by simp [h])
    by_cases h1 : (j : ℕ) = w.length + 1
    · simp [h1, hj0, List.getD_eq_getElem?_getD, toBits_zero]
    · simp [h1, hj0, List.getD_eq_getElem?_getD, toBits_zero, List.getElem?_replicate]
      split <;> rfl

/-- The virtual symbol in the padding is `vsym (all ones)`. -/
theorem inputAt_vpad_eq_vsym (p : Fin ((vpad w).length + 2)) (hp : w.length + 1 ≤ p.val) :
    inputAt (vpad w) p =
      vsym ((toBits w.length (p.val - (w.length + 1))).all id) := by
  have hlen := vpad_length w
  have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  have he : p.val - (w.length + 1) < 2 ^ w.length := by have := p.isLt; omega
  have hp' : p = ⟨w.length + 1 + (p.val - (w.length + 1)), by omega⟩ := Fin.ext (by simp; omega)
  have key := inputAt_vpad_high w _ he
  rw [← hp'] at key
  rw [key]
  simp only [vsym]
  by_cases h : p.val - (w.length + 1) = 2 ^ w.length - 1
  · have := (all_toBits_eq_true _ _ he).mpr h
    rw [this]; simp [h]
  · have : (toBits w.length (p.val - (w.length + 1))).all id = false := by
      rw [Bool.eq_false_iff]; exact fun h' => h ((all_toBits_eq_true _ _ he).mp h')
    rw [this]; simp [h]

/-- **One step of `D`, input head on `w`.** -/
theorem macro_low (d : DCfg Γ σ w) (hp : d.ihead.val ≤ w.length) :
    (∀ q' di g dw, D.step d.state (inputAt (vpad w) d.ihead) (d.tape d.whead) =
        some (q', di, g, dw) →
      Via (S D w) (NR w) (φ w d)
        (φ w ⟨q', move d.ihead di, move d.whead dw, Function.update d.tape d.whead g⟩)) ∧
    (D.step d.state (inputAt (vpad w) d.ihead) (d.tape d.whead) = none →
      ∃ z, (z = φ w d ∨ (Via (S D w) (NR w) (φ w d) z ∧ NR w z)) ∧ ∀ y, ¬ S D w z y) := by
  obtain ⟨q, p, h, t⟩ := d
  simp only at hp ⊢
  have hlen := vpad_length w
  have hr : rOf w p = ⟨p.val, by omega⟩ := Fin.ext (by simp [rOf]; omega)
  have hx : inputAt (vpad w) p = liftIn (inputAt w ⟨p.val, by omega⟩) := inputAt_vpad_low w p.val hp
  have hR : (inputAt w ⟨p.val, by omega⟩).isRend = false :=
    Bool.eq_false_iff.mpr fun h' => by have := (inputAt_isRend w _).mp h'; simp at this; omega
  have he : p.val - (w.length + 1) = 0 := by omega
  set b : Fin (w.length + 2) → Bool := bitsOf (toBits w.length 0) with hb
  have hφ : φ w ⟨q, p, h, t⟩ = ⟨.ready q, ⟨p.val, by omega⟩, h, img t b (markAt h)⟩ := by
    simp only [φ, hr, he, hb]
  -- `E`'s step at the milestone
  have hE : (E D).step (.ready q) (inputAt w ⟨p.val, by omega⟩) (img t b (markAt h) h) =
      (D.step q (inputAt (vpad w) p) (t h)).map fun m =>
        (.setMark m.1 .nop, m.2.1, ⟨m.2.2.1, b h, false, tagOf h⟩, m.2.2.2) := by
    rw [hx]
    simp [E, img, hR]
  rw [hφ]
  constructor
  · intro q' di g dw hD
    refine .cons (y := ⟨.setMark q' .nop, move ⟨p.val, by omega⟩ di, move h dw,
        img (Function.update t h g) b (fun _ => false)⟩)
      (enext_mk D w (hE.trans (by rw [hD]; rfl)) rfl rfl ?_) (by rfl)
      (.single (enext_mk D w (s' := .ready q') (di := .stay) (dw := .stay)
        (g := ⟨Function.update t h g (move h dw), b (move h dw), true, tagOf (move h dw)⟩)
        (by simp [E, img]) ?_ rfl ?_))
    · rw [update_img, Function.update_eq_self, update_markAt_self]
    · -- the new input head
      simp only [rOf]
      apply Fin.ext
      have hpl := p.isLt
      cases di <;> simp only [move_val_left, move_val_stay, move_val_right] <;>
        (try split_ifs) <;> omega
    · simp only
      rw [update_img, Function.update_eq_self, update_false_markAt]
      have he' : (move p di).val - (w.length + 1) = 0 := by
        have hpl := p.isLt
        cases di <;> simp only [move_val_left, move_val_stay, move_val_right] <;>
          (try split_ifs) <;> omega
      rw [he', Function.update_eq_self]
  · intro hD
    refine ⟨_, Or.inl rfl, fun y => estuck D w ?_ y⟩
    change (E D).step (.ready q) (inputAt w ⟨p.val, by omega⟩) (img t b (markAt h) h) = none
    rw [hE, hD]
    rfl

/-- The counter value after an operation. -/
def opVal : Op → ℕ → ℕ
  | .nop, e => e
  | .inc, e => e + 1
  | .dec, e => e - 1

/-- The effect of `D`'s input move inside the padding, on `E`'s input head and counter. -/
theorem high_arith (p : Fin ((vpad w).length + 2)) (hp : w.length + 1 ≤ p.val) (di : Dir) :
    (move (⟨w.length + 1, by omega⟩ : Fin (w.length + 2))
        (inMove di (decide (p.val - (w.length + 1) = 0)))).val =
        min (move p di).val (w.length + 1) ∧
      (move p di).val - (w.length + 1) =
        opVal (opOf di (decide (p.val - (w.length + 1) = 2 ^ w.length - 1))
            (decide (p.val - (w.length + 1) = 0))) (p.val - (w.length + 1)) := by
  have hlen := vpad_length w
  have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  have hpl := p.isLt
  have hrl : (move (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) .left).val = w.length := rfl
  have hrs : (move (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) .stay).val = w.length + 1 :=
    rfl
  cases di with
  | stay =>
    refine ⟨?_, rfl⟩
    rw [show inMove Dir.stay (decide (p.val - (w.length + 1) = 0)) = .stay from rfl, hrs,
      move_val_stay]
    omega
  | right =>
    rw [show inMove Dir.right (decide (p.val - (w.length + 1) = 0)) = .stay from rfl, hrs,
      move_val_right]
    by_cases h1 : p.val - (w.length + 1) = 2 ^ w.length - 1
    · have ho : opOf .right (decide (p.val - (w.length + 1) = 2 ^ w.length - 1))
          (decide (p.val - (w.length + 1) = 0)) = .nop := by simp [opOf, h1]
      rw [ho]; simp only [opVal]
      split_ifs <;> constructor <;> omega
    · have ho : opOf .right (decide (p.val - (w.length + 1) = 2 ^ w.length - 1))
          (decide (p.val - (w.length + 1) = 0)) = .inc := by simp [opOf, h1]
      rw [ho]; simp only [opVal]
      split_ifs <;> constructor <;> omega
  | left =>
    by_cases h0 : p.val - (w.length + 1) = 0
    · have hi : inMove .left (decide (p.val - (w.length + 1) = 0)) = .left := by
        simp [inMove, h0]
      have ho : opOf .left (decide (p.val - (w.length + 1) = 2 ^ w.length - 1))
          (decide (p.val - (w.length + 1) = 0)) = .nop := by simp [opOf, h0]
      rw [hi, ho, hrl, move_val_left]; simp only [opVal]
      constructor <;> omega
    · have hi : inMove .left (decide (p.val - (w.length + 1) = 0)) = .stay := by
        simp [inMove, h0]
      have ho : opOf .left (decide (p.val - (w.length + 1) = 2 ^ w.length - 1))
          (decide (p.val - (w.length + 1) = 0)) = .dec := by simp [opOf, h0]
      rw [hi, ho, hrs, move_val_left]; simp only [opVal]
      constructor <;> omega

/-- **One step of `D`, input head in the padding.** -/
theorem macro_high (d : DCfg Γ σ w) (hp : w.length + 1 ≤ d.ihead.val) :
    (∀ q' di g dw, D.step d.state (inputAt (vpad w) d.ihead) (d.tape d.whead) =
        some (q', di, g, dw) →
      Via (S D w) (NR w) (φ w d)
        (φ w ⟨q', move d.ihead di, move d.whead dw, Function.update d.tape d.whead g⟩)) ∧
    (D.step d.state (inputAt (vpad w) d.ihead) (d.tape d.whead) = none →
      ∃ z, (z = φ w d ∨ (Via (S D w) (NR w) (φ w d) z ∧ NR w z)) ∧ ∀ y, ¬ S D w z y) := by
  obtain ⟨q, p, h, t⟩ := d
  simp only at hp ⊢
  have hlen := vpad_length w
  have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  set e := p.val - (w.length + 1) with he_def
  have he : e < 2 ^ w.length := by have := p.isLt; omega
  set l := toBits w.length e with hl_def
  have hl : l.length = w.length := length_toBits _ _
  set O := l.all id with hO_def
  set Z := l.all (fun x => !x) with hZ_def
  have hO : O = decide (e = 2 ^ w.length - 1) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact all_toBits_eq_true _ _ he
  have hZ : Z = decide (e = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact all_toBits_eq_false _ _ he
  set b : Fin (w.length + 2) → Bool := bitsOf l with hb
  set T := img t b (markAt h) with hT
  set r : Fin (w.length + 2) := ⟨w.length + 1, by omega⟩ with hr_def
  have hr : rOf w p = r := Fin.ext (by simp [rOf, r]; omega)
  have hφ : φ w ⟨q, p, h, t⟩ = ⟨.ready q, r, h, T⟩ := by simp only [φ, hr]; rfl
  have hRend : (inputAt w r).isRend = true := (inputAt_isRend w r).mpr rfl
  have hx : inputAt (vpad w) p = vsym O := inputAt_vpad_eq_vsym w p hp
  -- Phase A: from the milestone to `back` at the mark (all intermediate)
  have hA : Relation.ReflTransGen (PS D w) ⟨.ready q, r, h, T⟩ ⟨.back q O Z, r, h, T⟩ := by
    -- ready → goL test
    have s1 : PS D w ⟨.ready q, r, h, T⟩ ⟨.goL q .test, r, h, T⟩ :=
      ⟨enext_mk D w (s' := .goL q .test) (di := .stay) (dw := .stay) (g := T h)
        (by simp [E, hRend]) rfl rfl (Function.update_eq_self _ _).symm, rfl⟩
    -- goL to cell 0
    have s2 := goL_loop (D := D) q .test r t b (markAt h) h.val h.isLt
    -- at cell 0: start the scan
    have s3 : PS D w ⟨.goL q .test, r, ⟨0, by omega⟩, T⟩ ⟨.scan q true true, r, ⟨0, by omega⟩, T⟩ :=
      ⟨enext_mk D w (s' := .scan q true true) (di := .stay) (dw := .stay)
        (g := T ⟨0, by omega⟩) (by simp [E, T, img, tagOf]) rfl rfl
        (Function.update_eq_self _ _).symm, rfl⟩
    have s4 : PS D w ⟨.scan q true true, r, ⟨0, by omega⟩, T⟩
        ⟨.scan q true true, r, ⟨1, by omega⟩, T⟩ :=
      ⟨enext_mk D w (s' := .scan q true true) (di := .stay) (dw := .right)
        (g := T ⟨0, by omega⟩) (by simp [E, T, img, tagOf])
        rfl (move_right_mk _ (by omega)).symm (Function.update_eq_self _ _).symm, rfl⟩
    have s5 := scan_loop (D := D) q r t (markAt h) l hl w.length le_rfl
    rw [List.take_of_length_le (le_of_eq hl)] at s5
    have s6 : PS D w ⟨.scan q O Z, r, ⟨w.length + 1, by omega⟩, T⟩
        ⟨.back q O Z, r, ⟨w.length + 1, by omega⟩, T⟩ :=
      ⟨enext_mk D w (s' := .back q O Z) (di := .stay) (dw := .stay)
        (g := T ⟨w.length + 1, by omega⟩) (by simp [E, T, img, tagOf_last]) rfl rfl
        (Function.update_eq_self _ _).symm, rfl⟩
    have s7 := back_loop (D := D) q O Z r t b h (w.length + 1 - h.val) (w.length + 1) (by omega)
      (by have := h.isLt; omega)
    exact ((((((Relation.ReflTransGen.single s1).trans s2).tail s3).tail s4).trans s5).tail
      s6).trans s7
  -- `E`'s step at the mark
  have hT_h : T h = ⟨t h, b h, true, tagOf h⟩ := by simp [T, img, markAt]
  have hE : (E D).step (.back q O Z) (inputAt w r) (T h) =
      (D.step q (inputAt (vpad w) p) (t h)).map fun m =>
        (.setMark m.1 (opOf m.2.1 O Z), inMove m.2.1 Z, ⟨m.2.2.1, b h, false, tagOf h⟩,
          m.2.2.2) := by
    rw [hT_h, hx]
    simp [E]
  rw [hφ]
  constructor
  · intro q' di g dw hD
    have hE' := hE.trans (by rw [hD])
    set o := opOf di O Z with ho
    set r' := move r (inMove di Z) with hr'
    set h' := move h dw with hh'
    set t' := Function.update t h g with ht'
    -- the step at the mark
    have s8 : S D w ⟨.back q O Z, r, h, T⟩ ⟨.setMark q' o, r', h', img t' b (fun _ => false)⟩ :=
      enext_mk D w hE' rfl rfl (by rw [hT, update_img, Function.update_eq_self,
        update_markAt_self])
    -- arithmetic: where `D`'s input head goes, and the new counter value
    obtain ⟨har, hae⟩ := high_arith w p hp di
    rw [← he_def] at har hae
    rw [← hZ] at har; rw [← hZ, ← hO] at hae
    -- the target milestone
    have htarget : ∀ l', l' = toBits w.length ((move p di).val - (w.length + 1)) →
        (⟨.ready q', r', h', img t' (bitsOf l') (markAt h')⟩ : ECfg Γ σ w.length) =
          φ w ⟨q', move p di, h', t'⟩ := by
      intro l' hl'
      refine Space.Config.ext rfl (Fin.ext ?_) rfl ?_
      · simp only [φ, rOf]; rw [← har]
      · simp only [φ]; rw [hl']
    -- setMark
    have hset : ∀ s', (s' = if o = .nop then St.ready q' else St.goL q' (.run o)) →
        S D w ⟨.setMark q' o, r', h', img t' b (fun _ => false)⟩
          ⟨s', r', h', img t' b (markAt h')⟩ := by
      intro s' hs'
      refine enext_mk D w (s' := s') (di := .stay) (dw := .stay)
        (g := ⟨t' h', b h', true, tagOf h'⟩) (by rw [hs']; simp [E, img]) rfl rfl ?_
      rw [update_img, Function.update_eq_self, update_false_markAt, Function.update_eq_self]
    by_cases hop : o = .nop
    · -- no counter work: setMark goes straight to the milestone
      have hfin := hset (.ready q') (by simp [hop])
      have hl' : l = toBits w.length ((move p di).val - (w.length + 1)) := by
        rw [hae, ← ho, hop]; rfl
      rw [← htarget l hl']
      exact via_of_path D w (hA.tail ⟨s8, rfl⟩) hfin
    · -- counter work: goL, run, goL, findR
      have s9 := hset (.goL q' (.run o)) (by simp [hop])
      have s10 := goL_loop (D := D) q' (.run o) r' t' b (markAt h') h'.val h'.isLt
      have hT0 : img t' b (markAt h') ⟨0, by omega⟩ =
          ⟨t' ⟨0, by omega⟩, b ⟨0, by omega⟩, markAt h' ⟨0, by omega⟩, .L⟩ := by
        simp [img, tagOf]
      have s11 : PS D w ⟨.goL q' (.run o), r', ⟨0, by omega⟩, img t' b (markAt h')⟩
          ⟨.run q' o, r', ⟨1, by omega⟩, img t' b (markAt h')⟩ :=
        ⟨enext_mk D w (s' := .run q' o) (di := .stay) (dw := .right)
          (g := img t' b (markAt h') ⟨0, by omega⟩) (by rw [hT0]; simp [E])
          rfl (move_right_mk _ (by omega)).symm (Function.update_eq_self _ _).symm, rfl⟩
      -- the counter loop
      obtain ⟨l', hl', j, s12⟩ :
          ∃ l', l' = toBits w.length ((move p di).val - (w.length + 1)) ∧ ∃ j,
          Relation.ReflTransGen (PS D w) ⟨.run q' o, r', ⟨1, by omega⟩, img t' b (markAt h')⟩
            ⟨.goL q' .find, r', j, img t' (bitsOf l') (markAt h')⟩ := by
        rcases ho' : o with _ | _ | _
        · exact absurd ho' hop
        · -- increment
          have hO' : O = false := by
            cases hO'' : O
            · rfl
            · rw [ho'] at ho; cases di <;> cases hz : Z <;> simp [opOf, hO'', hz] at ho
          have hne : e ≠ 2 ^ w.length - 1 := by
            intro h'; rw [hO, decide_eq_false_iff_not] at hO'; exact hO' h'
          have hinc : (move p di).val - (w.length + 1) = e + 1 := by rw [hae, ← ho, ho']; rfl
          refine ⟨inc l, by rw [hinc, hl_def, inc_toBits _ _ (by omega)], ?_⟩
          have := run_inc (D := D) q' r' t' (markAt h') l [] 1 rfl (by simp [hl])
            (by rw [← hO_def]; exact hO')
          simpa [b] using this
        · -- decrement
          have hZ' : Z = false := by
            cases hZ'' : Z
            · rfl
            · rw [ho'] at ho; cases di <;> cases hq : O <;> simp [opOf, hZ'', hq] at ho
          have hne : e ≠ 0 := by
            intro h'; rw [hZ, decide_eq_false_iff_not] at hZ'; exact hZ' h'
          have hdec : (move p di).val - (w.length + 1) = e - 1 := by rw [hae, ← ho, ho']; rfl
          refine ⟨dec l, by rw [hdec, hl_def, dec_toBits _ _ (by omega) he], ?_⟩
          have := run_dec (D := D) q' r' t' (markAt h') l [] 1 rfl (by simp [hl])
            (by rw [← hZ_def]; exact hZ')
          simpa [b] using this
      have s13 := goL_loop (D := D) q' .find r' t' (bitsOf l') (markAt h') j.val j.isLt
      have hT0' : img t' (bitsOf (n := w.length) l') (markAt h') ⟨0, by omega⟩ =
          ⟨t' ⟨0, by omega⟩, false, markAt h' ⟨0, by omega⟩, .L⟩ := by
        simp [img, tagOf, bitsOf]
      have s14 : PS D w ⟨.goL q' .find, r', ⟨0, by omega⟩, img t' (bitsOf l') (markAt h')⟩
          ⟨.findR q', r', ⟨0, by omega⟩, img t' (bitsOf l') (markAt h')⟩ :=
        ⟨enext_mk D w (s' := .findR q') (di := .stay) (dw := .stay)
          (g := img t' (bitsOf l') (markAt h') ⟨0, by omega⟩) (by rw [hT0']; simp [E])
          rfl rfl (Function.update_eq_self _ _).symm, rfl⟩
      have s15 := findR_loop (D := D) q' r' t' (bitsOf l') h' h'.val 0 (by omega) (by simp)
      have hfin : S D w ⟨.findR q', r', h', img t' (bitsOf l') (markAt h')⟩
          ⟨.ready q', r', h', img t' (bitsOf l') (markAt h')⟩ :=
        enext_mk D w (s' := .ready q') (di := .stay) (dw := .stay)
          (g := img t' (bitsOf l') (markAt h') h') (by simp [E, img, markAt]) rfl rfl
          (Function.update_eq_self _ _).symm
      rw [← htarget l' hl']
      refine via_of_path D w ?_ hfin
      exact ((((((hA.tail ⟨s8, rfl⟩).tail ⟨s9, rfl⟩).trans s10).tail s11).trans s12).trans
        s13).tail s14 |>.trans s15
  · intro hD
    refine ⟨⟨.back q O Z, r, h, T⟩, ?_, fun y => estuck D w ?_ y⟩
    · rcases eq_or_via_of_path D w hA with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'
    · change (E D).step (.back q O Z) (inputAt w r) (T h) = none
      rw [hE, hD]
      rfl

end Macro

/-! ## Part 5 – Correctness of `E` and the Down theorem -/

/-- **`E` accepts `w` (with `n` cells) iff `D` accepts the virtual input (with `n` cells).** -/
theorem E_accepts_iff (D : DTM (Option α) Γ σ) (w : List α) :
    (E D).toNTM.AcceptsIn w w.length ↔ D.toNTM.AcceptsIn (vpad w) w.length := by
  have hmacro : ∀ d : DCfg Γ σ w,
      (∀ q' di g dw, D.step d.state (inputAt (vpad w) d.ihead) (d.tape d.whead) =
          some (q', di, g, dw) →
        Via (S D w) (NR w) (φ w d)
          (φ w ⟨q', move d.ihead di, move d.whead dw, Function.update d.tape d.whead g⟩)) ∧
      (D.step d.state (inputAt (vpad w) d.ihead) (d.tape d.whead) = none →
        ∃ z, (z = φ w d ∨ (Via (S D w) (NR w) (φ w d) z ∧ NR w z)) ∧ ∀ y, ¬ S D w z y) := by
    intro d
    rcases Nat.lt_or_ge d.ihead.val (w.length + 1) with h | h
    · exact macro_low D w d (by omega)
    · exact macro_high D w d h
  have hstep : ∀ d d', D.toNTM.Next (vpad w) d d' → Via (S D w) (NR w) (φ w d) (φ w d') := by
    rintro d d' ⟨q', di, g, dw, hm, rfl⟩
    exact (hmacro d).1 q' di g dw hm
  have hhalt : ∀ d : DCfg Γ σ w, (∀ d', ¬ D.toNTM.Next (vpad w) d d') →
      ∃ z, (z = φ w d ∨ (Via (S D w) (NR w) (φ w d) z ∧ NR w z)) ∧ ∀ y, ¬ S D w z y := by
    intro d hd
    rcases hs : D.step d.state (inputAt (vpad w) d.ihead) (d.tape d.whead) with _ | ⟨q', di, g, dw⟩
    · exact (hmacro d).2 hs
    · exact absurd ⟨q', di, g, dw, hs, rfl⟩ (hd _)
  have hdet : ∀ x y z, S D w x y → S D w x z → y = z :=
    fun _ _ _ h1 h2 => (E D).next_unique h1 h2
  constructor
  · rintro ⟨c, hc, q, hq, hcs⟩
    rw [init_eq] at hc
    have hny : ¬ NR w c := by simp [NR, hcs, St.isReady]
    obtain ⟨d, hd, rfl⟩ := sound hdet hstep hhalt hc hny
    have : q = d.state := by simpa [φ] using hcs.symm
    exact ⟨d, hd, this ▸ hq⟩
  · rintro ⟨d, hd, hacc⟩
    refine ⟨φ w d, ?_, d.state, hacc, rfl⟩
    rw [init_eq]
    exact complete hstep hd

end PadDown

open PadDown in
/-- **Down, proven:** a deterministic `⌊log₂ m⌋`-space machine for `pad(L)` yields a
deterministic linear-space machine for `L`. -/
theorem padDown (α : Type) : PadDown α := by
  intro L hL
  obtain ⟨Γ, σ, hΓ, hσ, D, hD⟩ := hL
  refine ⟨ECell Γ, St σ, inferInstance, inferInstance, E D, ?_⟩
  ext w
  change (E D).toNTM.AcceptsIn w w.length ↔ w ∈ L
  rw [E_accepts_iff, ← vpad_mem_padL L w, ← hD]
  change _ ↔ D.toNTM.AcceptsIn (vpad w) (Nat.log 2 (vpad w).length)
  rw [log_vpad_length]

/-- **The padding theorem.** If nondeterministic log space collapses to deterministic
log space (`L = NL`), then nondeterministic linear space collapses to deterministic
linear space. -/
theorem nspace_linear_subset_dspace_linear_of_log
    {α : Type}
    (hLNL : NSPACE (Option α) (fun m => Nat.log 2 m) ⊆ DSPACE (Option α) (fun m => Nat.log 2 m)) :
    NSPACE α (fun n => n) ⊆ DSPACE α (fun n => n) :=
  nspace_linear_subset_dspace_linear hLNL (padDown α)

end Automata.Space
