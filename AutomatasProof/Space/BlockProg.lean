/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.DetSim
import AutomatasProof.Space.FromLBA

/-!
# Block programs: a deterministic programming model with many blocks

Savitch's algorithm needs a **stack** of frames, far more than one cell per input
letter. This file gives a programming model for such algorithms and compiles it into a
deterministic space-bounded machine (`DTM`), once and for all.

## The model

The work tape (`S` cells) is cut into **blocks** of `n + 2` cells each (`n = |w|`). Cell `i`
of every block sits "under" cell `i` of the input tape `⊢ w ⊣`. Block `j` starts at work cell
`pos n j 0 = 1 + j·(n+2)`. A **block program** has finitely many instructions; at any time it
is at one block `j`. An instruction is one of

* `pass s₀ δ k` – sweep block `j` from left to right with a deterministic transducer `δ`, which
  reads the input letter under the cell and the cell, and rewrites the cell. Then continue
  with instruction `k s`, where `s` is the final transducer state;
* `copy s₀ δ k` – the same for the **pair** of blocks `j, j+1`: `δ` reads cell `i` of both
  blocks and rewrites both. (Used to pass arguments to a callee in block `j+1`.);
* `right k`, `left k` – move to block `j ± 1`;
* `stop`.

## The compiled machine (`dtm`)

* A `pass` is one sweep of both heads to the right and one walk back.
* `right`/`left` use the input tape as a **ruler**: walking the input head from `⊢` to `⊣`
  moves the work head by exactly `n + 1` cells.
* A `copy` works cell by cell. It marks the source cell with a cursor `sc`, finds the target
  cell, writes it, leaves a cursor `tc` on it, and walks back to `sc`. For cell `0` the target
  is found with the ruler, for cell `i ≥ 1` as the cell right after the cursor `tc`.

## The result

`accepts_iff`: if every run of the program that gets stuck stops at a `stop`
instruction, then the machine accepts `w` iff the program reaches an accepting instruction.
The proof uses the milestone method of `DetSim`: each program step is a `Via` path of the
machine.
-/

namespace Automata.Space.BlockProg

open Automata.LBA (Dir move)
open Automata.Space.DetSim

/-! ## The programming model -/

/-- An instruction of a block program. -/
inductive Kind (α Cw TS Ins : Type) where
  | pass (s0 : TS) (δ : TS → InSym α → Cw → TS × Cw) (k : TS → Ins)
  | copy (s0 : TS) (δ : TS → Cw → Cw → TS × Cw × Cw) (k : TS → Ins)
  | right (k : Ins)
  | left (k : Ins)
  | stop

/-- Work-tape symbols: the endmarkers, or a cell content with two cursor bits. -/
inductive W (Cw : Type) where
  | lm
  | rm
  | c (x : Cw) (sc tc : Bool)
  deriving Fintype

/-- States of the compiled machine. -/
inductive Q (Cw TS Ins : Type) where
  | boot0
  | boot1
  | zacc
  | zrej
  | ms (I : Ins)
  | p1 (I : Ins) (s : TS)
  | bk (J : Ins)
  | rA (J : Ins)
  | rB (J : Ins)
  | lA (J : Ins)
  | cS (I : Ins) (s : TS)
  | cA (I : Ins) (s : TS) (x : Cw)
  | cB (I : Ins) (s : TS) (x : Cw)
  | cR (I : Ins) (s : TS) (x : Cw) (l : Bool)
  | cT (I : Ins) (s : TS) (x : Cw) (l : Bool)
  | cL (I : Ins) (s : TS) (x : Cw) (l : Bool)
  deriving Fintype

variable {α Cw TS Ins : Type}

/-- The continuation of a `pass`/`copy` instruction. -/
def kOf (P : Ins → Kind α Cw TS Ins) (I : Ins) (s : TS) : Ins :=
  match P I with
  | .pass _ _ k => k s
  | .copy _ _ k => k s
  | _ => I

/-- The transition function of the compiled machine. -/
def step (P : Ins → Kind α Cw TS Ins) (I0 : Ins) (acc0 : Bool) :
    Q Cw TS Ins → InSym α → W Cw → Option (Q Cw TS Ins × Dir × W Cw × Dir)
  | .boot0, _, g => some (.boot1, .right, g, .right)
  | .boot1, z, g => if z.isRend then some (if acc0 then .zacc else .zrej, .stay, g, .stay)
      else some (.ms I0, .left, g, .stay)
  | .ms I, _, g => match P I with
      | .pass s0 _ _ => some (.p1 I s0, .stay, g, .stay)
      | .copy s0 _ _ => some (.cS I s0, .stay, g, .stay)
      | .right J => some (.rA J, .stay, g, .stay)
      | .left J => some (.lA J, .stay, g, .stay)
      | .stop => none
  | .p1 I s, z, .c x _ _ => match P I with
      | .pass _ δ k =>
        if z.isRend then some (.bk (k (δ s z x).1), .left, .c (δ s z x).2 false false, .left)
        else some (.p1 I (δ s z x).1, .right, .c (δ s z x).2 false false, .right)
      | _ => none
  | .bk J, z, g => if z.isLend then some (.ms J, .stay, g, .stay)
      else some (.bk J, .left, g, .left)
  | .rA J, z, g => if z.isRend then some (.rB J, .stay, g, .right)
      else some (.rA J, .right, g, .right)
  | .rB J, z, g => if z.isLend then some (.ms J, .stay, g, .stay)
      else some (.rB J, .left, g, .stay)
  | .lA J, z, g => if z.isRend then some (.rB J, .stay, g, .left)
      else some (.lA J, .right, g, .left)
  | .cS I s, z, .c x _ _ => if z.isLend then some (.cA I s x, .right, .c x true false, .right)
      else some (.cR I s x z.isRend, .stay, .c x true false, .right)
  | .cA I s x, z, g => if z.isRend then some (.cB I s x, .stay, g, .right)
      else some (.cA I s x, .right, g, .right)
  | .cB I s x, z, g => if z.isLend then some (.cT I s x false, .stay, g, .stay)
      else some (.cB I s x, .left, g, .stay)
  | .cR I s x l, _, .c y sc tc => if tc then some (.cT I s x l, .stay, .c y sc false, .right)
      else some (.cR I s x l, .stay, .c y sc tc, .right)
  | .cT I s x l, _, .c y _ _ => match P I with
      | .copy _ δ _ =>
        some (.cL I (δ s x y).1 (δ s x y).2.1 l, .stay, .c (δ s x y).2.2 false !l, .left)
      | _ => none
  | .cL I s x l, _, .c y sc tc => if sc then
        (if l then some (.bk (kOf P I s), .left, .c x false false, .left)
         else some (.cS I s, .right, .c x false false, .right))
      else some (.cL I s x l, .stay, .c y sc tc, .left)
  | _, _, _ => none

/-- **The compiled machine.** `acc0` says whether the empty word is accepted. -/
def dtm (P : Ins → Kind α Cw TS Ins) (I0 : Ins) (acc0 : Bool) (dflt : Cw) (accI : Set Ins) :
    DTM α (W Cw) (Q Cw TS Ins) where
  blank := .c dflt false false
  wl := .lm
  wr := .rm
  step := step P I0 acc0
  start := .boot0
  accept := {q | q = .zacc ∨ ∃ I ∈ accI, q = .ms I}

/-! ## Block semantics -/

/-- Work cell of cell `i` of block `j`. -/
def pos (n j i : ℕ) : ℕ := 1 + j * (n + 2) + i

/-- Number of blocks that fit on `S` work cells. -/
def nb (n S : ℕ) : ℕ := S / (n + 2)

/-- The input tape as a function on `ℕ`. -/
def zN (w : List α) (k : ℕ) : InSym α :=
  if h : k < w.length + 2 then inputAt w ⟨k, h⟩ else .rend

/-- Transducer state before cell `k` of a pass. -/
def sc1 (δ : TS → InSym α → Cw → TS × Cw) (s0 : TS) (z : ℕ → InSym α) (b : ℕ → Cw) :
    ℕ → TS
  | 0 => s0
  | k + 1 => (δ (sc1 δ s0 z b k) (z k) (b k)).1

/-- New content of cell `k` after a pass. -/
def o1 (δ : TS → InSym α → Cw → TS × Cw) (s0 : TS) (z : ℕ → InSym α) (b : ℕ → Cw)
    (k : ℕ) : Cw := (δ (sc1 δ s0 z b k) (z k) (b k)).2

/-- Transducer state before cell `k` of a copy. -/
def sc2 (δ : TS → Cw → Cw → TS × Cw × Cw) (s0 : TS) (a b : ℕ → Cw) : ℕ → TS
  | 0 => s0
  | k + 1 => (δ (sc2 δ s0 a b k) (a k) (b k)).1

/-- New content of cell `k` of the source block after a copy. -/
def oA (δ : TS → Cw → Cw → TS × Cw × Cw) (s0 : TS) (a b : ℕ → Cw) (k : ℕ) : Cw :=
  (δ (sc2 δ s0 a b k) (a k) (b k)).2.1

/-- New content of cell `k` of the target block after a copy. -/
def oB (δ : TS → Cw → Cw → TS × Cw × Cw) (s0 : TS) (a b : ℕ → Cw) (k : ℕ) : Cw :=
  (δ (sc2 δ s0 a b k) (a k) (b k)).2.2

/-- Cells `< k` rewritten. -/
def mix (o b : ℕ → Cw) (k : ℕ) : ℕ → Cw := fun i => if i < k then o i else b i

/-- A state of a block program: instruction, current block, contents of all blocks. -/
structure HS (Cw Ins : Type) where
  ins : Ins
  j : ℕ
  F : ℕ → ℕ → Cw

/-- **One step of a block program.** Blocks must fit on the tape. -/
def hstep (P : Ins → Kind α Cw TS Ins) (w : List α) (S : ℕ) (d : HS Cw Ins) :
    Option (HS Cw Ins) :=
  match P d.ins with
  | .pass s0 δ k => if d.j < nb w.length S then
      some ⟨k (sc1 δ s0 (zN w) (d.F d.j) (w.length + 2)), d.j,
        Function.update d.F d.j (mix (o1 δ s0 (zN w) (d.F d.j)) (d.F d.j) (w.length + 2))⟩
      else none
  | .copy s0 δ k => if d.j + 1 < nb w.length S then
      some ⟨k (sc2 δ s0 (d.F d.j) (d.F (d.j + 1)) (w.length + 2)), d.j,
        Function.update (Function.update d.F d.j
          (mix (oA δ s0 (d.F d.j) (d.F (d.j + 1))) (d.F d.j) (w.length + 2))) (d.j + 1)
          (mix (oB δ s0 (d.F d.j) (d.F (d.j + 1))) (d.F (d.j + 1)) (w.length + 2))⟩
      else none
  | .right J => if d.j + 1 < nb w.length S then some ⟨J, d.j + 1, d.F⟩ else none
  | .left J => if 1 ≤ d.j ∧ d.j < nb w.length S then some ⟨J, d.j - 1, d.F⟩ else none
  | .stop => none

/-! ## Tapes and configurations -/

/-- The work tape showing the blocks `F`, with cursor `sc` at `sp` and `tc` at `tp`
(`0` = no cursor). -/
def tapeN (n S : ℕ) (F : ℕ → ℕ → Cw) (sp tp p : ℕ) : W Cw :=
  if p = 0 then .lm else if p = S + 1 then .rm
  else .c (F ((p - 1) / (n + 2)) ((p - 1) % (n + 2))) (decide (p = sp)) (decide (p = tp))

/-- The same, as a work tape. -/
def tapeC (n S : ℕ) (F : ℕ → ℕ → Cw) (sp tp : ℕ) : Fin (S + 2) → W Cw :=
  fun p => tapeN n S F sp tp p

/-- A clamped position. -/
def fn (k a : ℕ) : Fin (k + 1) := ⟨min a k, by omega⟩

theorem fn_val (k a : ℕ) (h : a ≤ k) : (fn k a : ℕ) = a := by simp [fn]; omega

theorem move_fn_right (k a : ℕ) : move (fn k a) .right = fn k (a + 1) := by
  apply Fin.ext
  by_cases h : a < k
  · have e : move (fn k a) .right = ⟨a + 1, by omega⟩ := by
      apply Fin.ext; simp [move, fn, h, Nat.min_eq_left h.le]
    rw [e]; simp [fn]; omega
  · have hm : min a k = k := by omega
    have e : move (fn k a) .right = ⟨k, by omega⟩ := by
      apply Fin.ext; simp only [move, fn, hm]; simp
    rw [e]; simp [fn]; omega

theorem move_fn_left (k a : ℕ) (h : a ≤ k) : move (fn k a) .left = fn k (a - 1) := by
  apply Fin.ext
  simp only [move, fn]
  omega

theorem move_fn_stay (k a : ℕ) : move (fn k a) .stay = fn k a := rfl

/-- Positions inside a fitting block. -/
theorem pos_le {n S j i : ℕ} (hj : j < nb n S) (hi : i < n + 2) : pos n j i ≤ S := by
  have h1 : (j + 1) * (n + 2) ≤ S := (Nat.le_div_iff_mul_le (by omega)).1 hj
  unfold pos
  nlinarith

theorem pos_div {n j i : ℕ} (hi : i < n + 2) : (pos n j i - 1) / (n + 2) = j := by
  unfold pos
  rw [show 1 + j * (n + 2) + i - 1 = i + (n + 2) * j by ring_nf; omega]
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi]
  simp

theorem pos_mod {n j i : ℕ} (hi : i < n + 2) : (pos n j i - 1) % (n + 2) = i := by
  unfold pos
  rw [show 1 + j * (n + 2) + i - 1 = i + (n + 2) * j by ring_nf; omega]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

/-- Reading a block cell. -/
theorem tapeN_pos {n S j i : ℕ} (F : ℕ → ℕ → Cw) (sp tp : ℕ) (hj : j < nb n S)
    (hi : i < n + 2) :
    tapeN n S F sp tp (pos n j i) =
      .c (F j i) (decide (pos n j i = sp)) (decide (pos n j i = tp)) := by
  have := pos_le hj hi
  have h0 : pos n j i ≠ 0 := by unfold pos; omega
  have h1 : pos n j i ≠ S + 1 := by omega
  simp only [tapeN, h0, h1, ↓reduceIte, pos_div hi, pos_mod hi]

theorem tapeC_fn {n S : ℕ} (F : ℕ → ℕ → Cw) (sp tp p : ℕ) (h : p ≤ S + 1) :
    tapeC n S F sp tp (fn (S + 1) p) = tapeN n S F sp tp p := by
  simp only [tapeC, fn_val _ _ h]

/-- Replace cell `i` of block `j`. -/
def setc (F : ℕ → ℕ → Cw) (j i : ℕ) (v : Cw) : ℕ → ℕ → Cw :=
  Function.update F j (Function.update (F j) i v)

/-- **Writing a block cell.** -/
theorem tapeC_write {n S j i : ℕ} (F : ℕ → ℕ → Cw) (sp tp sp' tp' : ℕ) (v : Cw)
    (hj : j < nb n S) (hi : i < n + 2)
    (hs : ∀ q, q ≠ pos n j i → q ≠ 0 → (q = sp ↔ q = sp'))
    (ht : ∀ q, q ≠ pos n j i → q ≠ 0 → (q = tp ↔ q = tp')) :
    Function.update (tapeC n S F sp tp) (fn (S + 1) (pos n j i))
        (.c v (decide (pos n j i = sp')) (decide (pos n j i = tp'))) =
      tapeC n S (setc F j i v) sp' tp' := by
  have hle := pos_le hj hi
  funext p
  by_cases hp : p = fn (S + 1) (pos n j i)
  · subst hp
    rw [Function.update_self, tapeC_fn _ _ _ _ (by omega), tapeN_pos _ _ _ hj hi]
    simp [setc]
  · rw [Function.update_of_ne hp]
    have hpv : (p : ℕ) ≠ pos n j i := by
      intro h; apply hp; apply Fin.ext; rw [fn_val _ _ (by omega)]; exact h
    simp only [tapeC, tapeN]
    split_ifs with h0 h1
    · rfl
    · rfl
    · have e1 := hs p hpv h0
      have e2 := ht p hpv h0
      congr 1
      · simp only [setc]
        by_cases hb : ((p : ℕ) - 1) / (n + 2) = j
        · rw [hb, Function.update_self]
          rw [Function.update_of_ne]
          intro hm
          apply hpv
          have := Nat.div_add_mod ((p : ℕ) - 1) (n + 2)
          rw [hb, hm] at this
          unfold pos
          rw [Nat.mul_comm] at this
          omega
        · rw [Function.update_of_ne hb]
      · simp [e1]
      · simp [e2]

theorem mix_succ (o b : ℕ → Cw) (k : ℕ) :
    Function.update (mix o b k) k (o k) = mix o b (k + 1) := by
  funext i
  simp only [mix, Function.update_apply]
  split_ifs <;> first | rfl | (subst_vars; rfl) | omega

theorem mix_at (o b : ℕ → Cw) (k : ℕ) : mix o b k k = b k := by simp [mix]

theorem mix_zero (o b : ℕ → Cw) : mix o b 0 = b := by funext i; simp [mix]

theorem setc_update (F : ℕ → ℕ → Cw) (j k : ℕ) (m : ℕ → Cw) (v : Cw) :
    setc (Function.update F j m) j k v = Function.update F j (Function.update m k v) := by
  simp [setc]

theorem setc_self (F : ℕ → ℕ → Cw) (j i : ℕ) : setc F j i (F j i) = F := by
  simp [setc]

theorem zN_isLend (w : List α) {a : ℕ} (h : a ≤ w.length + 1) :
    (zN w a).isLend = true ↔ a = 0 := by
  simp only [zN, show a < w.length + 2 by omega, ↓reduceDIte]
  exact inputAt_isLend w _

theorem zN_isRend (w : List α) {a : ℕ} (h : a ≤ w.length + 1) :
    (zN w a).isRend = true ↔ a = w.length + 1 := by
  simp only [zN, show a < w.length + 2 by omega, ↓reduceDIte]
  exact inputAt_isRend w _

theorem zN_lend_f (w : List α) {a : ℕ} (h : a ≤ w.length + 1) (h0 : a ≠ 0) :
    (zN w a).isLend = false := by
  have := (zN_isLend w h).not.2 h0
  simpa using this

theorem zN_rend_f (w : List α) {a : ℕ} (h : a ≤ w.length + 1) (h0 : a ≠ w.length + 1) :
    (zN w a).isRend = false := by
  have := (zN_isRend w h).not.2 h0
  simpa using this

/-! ## Runs of the compiled machine -/

section Run

variable (P : Ins → Kind α Cw TS Ins) (I0 : Ins) (acc0 : Bool) (dflt : Cw) (accI : Set Ins)
  (w : List α) (S : ℕ)

/-- Configurations of the compiled machine. -/
abbrev Cfg (Cw TS Ins : Type) (n S : ℕ) := Config (W Cw) (Q Cw TS Ins) n S

/-- Its step relation. -/
abbrev Nx : Cfg Cw TS Ins w.length S → Cfg Cw TS Ins w.length S → Prop :=
  (dtm P I0 acc0 dflt accI).toNTM.Next w

/-- Milestones are the `ms` states (and `zacc`); everything else is intermediate. -/
def isMid : Q Cw TS Ins → Bool
  | .ms _ => false
  | .zacc => false
  | _ => true

/-- Intermediate configurations. -/
def Mid (c : Cfg Cw TS Ins w.length S) : Prop := isMid c.state = true

/-- A step into an intermediate configuration. -/
def PS (a b : Cfg Cw TS Ins w.length S) : Prop := Nx P I0 acc0 dflt accI w S a b ∧ Mid w S b

/-- A configuration from natural-number head positions. -/
def mkc (q : Q Cw TS Ins) (a b : ℕ) (T : Fin (S + 2) → W Cw) : Cfg Cw TS Ins w.length S :=
  ⟨q, fn (w.length + 1) a, fn (S + 1) b, T⟩

variable {P I0 acc0 dflt accI w S}

theorem nx {q q' : Q Cw TS Ins} {a b a' b' : ℕ} {T T' : Fin (S + 2) → W Cw} {di dw : Dir}
    {g : W Cw} (ha : a ≤ w.length + 1)
    (h : step P I0 acc0 q (zN w a) (T (fn (S + 1) b)) = some (q', di, g, dw))
    (ha' : move (fn (w.length + 1) a) di = fn (w.length + 1) a')
    (hb' : move (fn (S + 1) b) dw = fn (S + 1) b')
    (hT : T' = Function.update T (fn (S + 1) b) g) :
    Nx P I0 acc0 dflt accI w S (mkc w S q a b T) (mkc w S q' a' b' T') := by
  refine ⟨q', di, g, dw, ?_, ?_⟩
  · have hz : inputAt w (fn (w.length + 1) a) = zN w a := by
      simp only [zN, show a < w.length + 2 by omega, ↓reduceDIte]
      congr 1
      exact Fin.ext (fn_val _ _ ha)
    change step P I0 acc0 q _ _ = _
    simp only [mkc]
    rw [hz]
    exact h
  · simp only [mkc, ha', hb', hT]

/-- A path through intermediate configurations, then one last step, is `Via`. -/
theorem via_of_path {x y z : Cfg Cw TS Ins w.length S}
    (hp : Relation.ReflTransGen (PS P I0 acc0 dflt accI w S) x y)
    (hs : Nx P I0 acc0 dflt accI w S y z) : Via (Nx P I0 acc0 dflt accI w S) (Mid w S) x z := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact .single hs
  | head h _ ih => exact .cons h.1 h.2 ih

/-- A loop that keeps the state and the tape. -/
theorem walk {q : Q Cw TS Ins} (hq : isMid q = true) (T : Fin (S + 2) → W Cw)
    (ia wa : ℕ → ℕ) (m : ℕ)
    (h : ∀ t < m, Nx P I0 acc0 dflt accI w S (mkc w S q (ia t) (wa t) T)
      (mkc w S q (ia (t + 1)) (wa (t + 1)) T)) :
    Relation.ReflTransGen (PS P I0 acc0 dflt accI w S) (mkc w S q (ia 0) (wa 0) T)
      (mkc w S q (ia m) (wa m) T) := by
  induction m with
  | zero => exact .refl
  | succ m ih =>
    exact (ih fun t ht => h t (by omega)).tail ⟨h m (by omega), hq⟩

/-- Moving left by one, in the form the loops need. -/
theorem mvL {k a b : ℕ} (h : a ≤ k) (hb : b = a - 1) : move (fn k a) .left = fn k b := by
  rw [move_fn_left _ _ h, hb]

theorem mvR {k a b : ℕ} (hb : b = a + 1) : move (fn k a) .right = fn k b := by
  rw [move_fn_right, hb]

/-- `bk`: walk both heads back until the input head is on `⊢`. -/
theorem bk_loop (J : Ins) (T : Fin (S + 2) → W Cw) (i p : ℕ) (hi : i ≤ w.length + 1)
    (hp : i ≤ p) (hpS : p ≤ S + 1) :
    Relation.ReflTransGen (PS P I0 acc0 dflt accI w S) (mkc w S (.bk J) i p T)
      (mkc w S (.bk J) 0 (p - i) T) := by
  have := walk (P := P) (I0 := I0) (acc0 := acc0) (dflt := dflt) (accI := accI)
    (q := .bk J) rfl T (fun t => i - t) (fun t => p - t) i (fun t ht => by
      have hz : (zN w (i - t)).isLend = false := zN_lend_f w (by omega) (by omega)
      refine nx (w := w) (by omega) ?_ (mvL (by omega) (by omega)) (mvL (by omega) (by omega))
        (Function.update_eq_self _ _).symm
      simp only [step, hz, Bool.false_eq_true, ↓reduceIte])
  simpa using this

theorem bk_end (J : Ins) (T : Fin (S + 2) → W Cw) (p : ℕ) :
    Nx P I0 acc0 dflt accI w S (mkc w S (.bk J) 0 p T) (mkc w S (.ms J) 0 p T) := by
  have hz : (zN w 0).isLend = true := (zN_isLend w (by omega)).2 rfl
  refine nx (w := w) (by omega) ?_ (move_fn_stay _ _) (move_fn_stay _ _)
    (Function.update_eq_self _ _).symm
  simp only [step, hz, ↓reduceIte]

theorem tapeC_write' {n S j i : ℕ} (F : ℕ → ℕ → Cw) (sp tp sp' tp' : ℕ) (v : Cw) (b1 b2 : Bool)
    (hj : j < nb n S) (hi : i < n + 2) (hb1 : b1 = decide (pos n j i = sp'))
    (hb2 : b2 = decide (pos n j i = tp'))
    (hs : ∀ q, q ≠ pos n j i → q ≠ 0 → (q = sp ↔ q = sp'))
    (ht : ∀ q, q ≠ pos n j i → q ≠ 0 → (q = tp ↔ q = tp')) :
    Function.update (tapeC n S F sp tp) (fn (S + 1) (pos n j i)) (.c v b1 b2) =
      tapeC n S (setc F j i v) sp' tp' := by
  subst hb1 hb2
  exact tapeC_write F sp tp sp' tp' v hj hi hs ht

theorem pos_succ (n j i : ℕ) : pos n j (i + 1) = pos n j i + 1 := by unfold pos; omega

theorem pos_next (n j : ℕ) : pos n (j + 1) 0 = pos n j (n + 1) + 1 := by unfold pos; ring

theorem pos_ne0 (n j i : ℕ) : pos n j i ≠ 0 := by unfold pos; omega

/-! ### Passes -/

section Pass

variable {I : Ins} {s0 : TS} {δ : TS → InSym α → Cw → TS × Cw} {kk : TS → Ins}
  {F : ℕ → ℕ → Cw} {j : ℕ}

/-- The tape during a pass, before cell `k`. -/
abbrev pT (w : List α) (S : ℕ) (δ : TS → InSym α → Cw → TS × Cw) (s0 : TS)
    (F : ℕ → ℕ → Cw) (j k : ℕ) : Fin (S + 2) → W Cw :=
  tapeC w.length S (Function.update F j (mix (o1 δ s0 (zN w) (F j)) (F j) k)) 0 0

theorem p1_run (hP : P I = .pass s0 δ kk) (hj : j < nb w.length S) :
    ∀ m k, k + m = w.length + 1 →
    Relation.ReflTransGen (PS P I0 acc0 dflt accI w S)
      (mkc w S (.p1 I (sc1 δ s0 (zN w) (F j) k)) k (pos w.length j k) (pT w S δ s0 F j k))
      (mkc w S (.bk (kk (sc1 δ s0 (zN w) (F j) (w.length + 2)))) w.length
        (pos w.length j w.length) (pT w S δ s0 F j (w.length + 2))) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk' : k = w.length + 1 := by omega
    subst hk'
    have hle := pos_le hj (show w.length + 1 < w.length + 2 by omega)
    have hz : (zN w (w.length + 1)).isRend = true := (zN_isRend w (by omega)).2 rfl
    refine .single ⟨nx (w := w) (g := .c (o1 δ s0 (zN w) (F j) (w.length + 1)) false false)
      (by omega) ?_ (mvL (by omega) rfl) (mvL (by omega) ?_) ?_, rfl⟩
    · simp only [pT]
      rw [tapeC_fn _ _ _ _ (by omega), tapeN_pos _ _ _ hj (by omega)]
      simp only [step, hP, hz, ↓reduceIte, Function.update_self, mix_at]
      rfl
    · unfold pos; omega
    · simp only [pT]
      rw [tapeC_write' _ 0 0 0 0 _ _ _ hj (by omega) (by simp [pos_ne0]) (by simp [pos_ne0])
        (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl), setc_update, mix_succ]
  | succ m ih =>
    intro k hk
    have hle := pos_le hj (show k < w.length + 2 by omega)
    have hz : (zN w k).isRend = false := zN_rend_f w (by omega) (by omega)
    refine .head ⟨nx (w := w) (q' := .p1 I (sc1 δ s0 (zN w) (F j) (k + 1)))
      (g := .c (o1 δ s0 (zN w) (F j) k) false false)
      (by omega) ?_ (mvR rfl) (mvR (pos_succ _ _ _).symm) ?_, rfl⟩ (ih (k + 1) (by omega))
    · simp only [pT]
      rw [tapeC_fn _ _ _ _ (by omega), tapeN_pos _ _ _ hj (by omega)]
      simp only [step, hP, hz, Bool.false_eq_true, ↓reduceIte, Function.update_self, mix_at]
      rfl
    · simp only [pT]
      rw [tapeC_write' _ 0 0 0 0 _ _ _ hj (by omega) (by simp [pos_ne0]) (by simp [pos_ne0])
        (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl), setc_update, mix_succ]

/-- **A `pass` instruction is a `Via` path between milestones.** -/
theorem pass_via (hP : P I = .pass s0 δ kk) (hj : j < nb w.length S) :
    Via (Nx P I0 acc0 dflt accI w S) (Mid w S)
      (mkc w S (.ms I) 0 (pos w.length j 0) (tapeC w.length S F 0 0))
      (mkc w S (.ms (kk (sc1 δ s0 (zN w) (F j) (w.length + 2)))) 0 (pos w.length j 0)
        (pT w S δ s0 F j (w.length + 2))) := by
  have h0 : pT w S δ s0 F j 0 = tapeC w.length S F 0 0 := by
    simp only [pT, mix_zero, Function.update_eq_self]
  have hfirst : Nx P I0 acc0 dflt accI w S
      (mkc w S (.ms I) 0 (pos w.length j 0) (tapeC w.length S F 0 0))
      (mkc w S (.p1 I (sc1 δ s0 (zN w) (F j) 0)) 0 (pos w.length j 0)
        (pT w S δ s0 F j 0)) := by
    rw [h0]
    refine nx (w := w) (by omega) ?_ (move_fn_stay _ _) (move_fn_stay _ _)
      (Function.update_eq_self _ _).symm
    simp only [step, hP]
    rfl
  refine .cons hfirst rfl
    (via_of_path ((p1_run (w := w) hP hj (w.length + 1) 0 (by omega)).trans ?_) (bk_end _ _ _))
  have := bk_loop (P := P) (I0 := I0) (acc0 := acc0) (dflt := dflt) (accI := accI) (w := w)
    (kk (sc1 δ s0 (zN w) (F j) (w.length + 2))) (pT w S δ s0 F j (w.length + 2)) w.length
    (pos w.length j w.length) (by omega) (by unfold pos; omega)
    (by have := pos_le hj (show w.length < w.length + 2 by omega); omega)
  rwa [show pos w.length j w.length - w.length = pos w.length j 0 by unfold pos; omega] at this

end Pass

/-! ### Moving between blocks -/

/-- **`right`: the ruler moves the work head by one block.** -/
theorem right_via {I J : Ins} {j : ℕ} (T : Fin (S + 2) → W Cw) (hP : P I = .right J)
    (hj : j + 1 < nb w.length S) :
    Via (Nx P I0 acc0 dflt accI w S) (Mid w S) (mkc w S (.ms I) 0 (pos w.length j 0) T)
      (mkc w S (.ms J) 0 (pos w.length (j + 1) 0) T) := by
  have hle := pos_le hj (show 0 < w.length + 2 by omega)
  have hpn : pos w.length (j + 1) 0 = pos w.length j 0 + (w.length + 1) + 1 := by
    unfold pos; ring
  have hfirst : Nx P I0 acc0 dflt accI w S (mkc w S (.ms I) 0 (pos w.length j 0) T)
      (mkc w S (.rA J) 0 (pos w.length j 0) T) := by
    refine nx (w := w) (by omega) ?_ (move_fn_stay _ _) (move_fn_stay _ _)
      (Function.update_eq_self _ _).symm
    simp only [step, hP]
  have hA := walk (P := P) (I0 := I0) (acc0 := acc0) (dflt := dflt) (accI := accI)
    (q := .rA J) rfl T (fun t => t) (fun t => pos w.length j 0 + t) (w.length + 1)
    (fun t ht => by
      have hz : (zN w t).isRend = false := zN_rend_f w (by omega) (by omega)
      refine nx (w := w) (by omega) ?_ (mvR rfl) (mvR (by omega))
        (Function.update_eq_self _ _).symm
      simp only [step, hz, Bool.false_eq_true, ↓reduceIte])
  have hmid : Nx P I0 acc0 dflt accI w S
      (mkc w S (.rA J) (w.length + 1) (pos w.length j 0 + (w.length + 1)) T)
      (mkc w S (.rB J) (w.length + 1) (pos w.length (j + 1) 0) T) := by
    have hz : (zN w (w.length + 1)).isRend = true := (zN_isRend w (by omega)).2 rfl
    refine nx (w := w) (by omega) ?_ (move_fn_stay _ _) (mvR (by omega))
      (Function.update_eq_self _ _).symm
    simp only [step, hz, ↓reduceIte]
  have hB := walk (P := P) (I0 := I0) (acc0 := acc0) (dflt := dflt) (accI := accI)
    (q := .rB J) rfl T (fun t => w.length + 1 - t) (fun _ => pos w.length (j + 1) 0)
    (w.length + 1) (fun t ht => by
      have hz : (zN w (w.length + 1 - t)).isLend = false := zN_lend_f w (by omega) (by omega)
      refine nx (w := w) (by omega) ?_ (mvL (by omega) (by omega)) (move_fn_stay _ _)
        (Function.update_eq_self _ _).symm
      simp only [step, hz, Bool.false_eq_true, ↓reduceIte])
  have hlast : Nx P I0 acc0 dflt accI w S (mkc w S (.rB J) 0 (pos w.length (j + 1) 0) T)
      (mkc w S (.ms J) 0 (pos w.length (j + 1) 0) T) := by
    have hz : (zN w 0).isLend = true := (zN_isLend w (by omega)).2 rfl
    refine nx (w := w) (by omega) ?_ (move_fn_stay _ _) (move_fn_stay _ _)
      (Function.update_eq_self _ _).symm
    simp only [step, hz, ↓reduceIte]
  simp only [Nat.sub_zero, Nat.sub_self] at hA hB
  exact .cons hfirst rfl (via_of_path ((hA.tail ⟨hmid, rfl⟩).trans hB) hlast)

/-- **`left`: the same, to the left.** -/
theorem left_via {I J : Ins} {j : ℕ} (T : Fin (S + 2) → W Cw) (hP : P I = .left J)
    (hj1 : 1 ≤ j) (hj : j < nb w.length S) :
    Via (Nx P I0 acc0 dflt accI w S) (Mid w S) (mkc w S (.ms I) 0 (pos w.length j 0) T)
      (mkc w S (.ms J) 0 (pos w.length (j - 1) 0) T) := by
  have hle := pos_le hj (show 0 < w.length + 2 by omega)
  have hpj : pos w.length j 0 = pos w.length (j - 1) 0 + (w.length + 2) := by
    unfold pos
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hfirst : Nx P I0 acc0 dflt accI w S (mkc w S (.ms I) 0 (pos w.length j 0) T)
      (mkc w S (.lA J) 0 (pos w.length j 0) T) := by
    refine nx (w := w) (by omega) ?_ (move_fn_stay _ _) (move_fn_stay _ _)
      (Function.update_eq_self _ _).symm
    simp only [step, hP]
  have hA := walk (P := P) (I0 := I0) (acc0 := acc0) (dflt := dflt) (accI := accI)
    (q := .lA J) rfl T (fun t => t) (fun t => pos w.length j 0 - t) (w.length + 1)
    (fun t ht => by
      have hz : (zN w t).isRend = false := zN_rend_f w (by omega) (by omega)
      refine nx (w := w) (by omega) ?_ (mvR rfl) (mvL (by omega) (by omega))
        (Function.update_eq_self _ _).symm
      simp only [step, hz, Bool.false_eq_true, ↓reduceIte])
  have hmid : Nx P I0 acc0 dflt accI w S
      (mkc w S (.lA J) (w.length + 1) (pos w.length j 0 - (w.length + 1)) T)
      (mkc w S (.rB J) (w.length + 1) (pos w.length (j - 1) 0) T) := by
    have hz : (zN w (w.length + 1)).isRend = true := (zN_isRend w (by omega)).2 rfl
    refine nx (w := w) (by omega) ?_ (move_fn_stay _ _) (mvL (by omega) (by omega))
      (Function.update_eq_self _ _).symm
    simp only [step, hz, ↓reduceIte]
  have hB := walk (P := P) (I0 := I0) (acc0 := acc0) (dflt := dflt) (accI := accI)
    (q := .rB J) rfl T (fun t => w.length + 1 - t) (fun _ => pos w.length (j - 1) 0)
    (w.length + 1) (fun t ht => by
      have hz : (zN w (w.length + 1 - t)).isLend = false := zN_lend_f w (by omega) (by omega)
      refine nx (w := w) (by omega) ?_ (mvL (by omega) (by omega)) (move_fn_stay _ _)
        (Function.update_eq_self _ _).symm
      simp only [step, hz, Bool.false_eq_true, ↓reduceIte])
  have hlast : Nx P I0 acc0 dflt accI w S (mkc w S (.rB J) 0 (pos w.length (j - 1) 0) T)
      (mkc w S (.ms J) 0 (pos w.length (j - 1) 0) T) := by
    have hz : (zN w 0).isLend = true := (zN_isLend w (by omega)).2 rfl
    refine nx (w := w) (by omega) ?_ (move_fn_stay _ _) (move_fn_stay _ _)
      (Function.update_eq_self _ _).symm
    simp only [step, hz, ↓reduceIte]
  simp only [Nat.sub_zero, Nat.sub_self] at hA hB
  exact .cons hfirst rfl (via_of_path ((hA.tail ⟨hmid, rfl⟩).trans hB) hlast)

/-! ### Copies -/

theorem tapeC_int {n S : ℕ} (F : ℕ → ℕ → Cw) (sp tp q : ℕ) (h1 : 1 ≤ q) (h2 : q ≤ S) :
    tapeC n S F sp tp (fn (S + 1) q) =
      .c (F ((q - 1) / (n + 2)) ((q - 1) % (n + 2))) (decide (q = sp)) (decide (q = tp)) := by
  rw [tapeC_fn _ _ _ _ (by omega)]
  simp only [tapeN, show q ≠ 0 by omega, show q ≠ S + 1 by omega, ↓reduceIte]

section Copy

variable {I : Ins} {s0 : TS} {δ : TS → Cw → Cw → TS × Cw × Cw} {kk : TS → Ins}
  {F : ℕ → ℕ → Cw} {j : ℕ}

/-- The blocks during a copy, before cell `i`. -/
abbrev cF (δ : TS → Cw → Cw → TS × Cw × Cw) (s0 : TS) (F : ℕ → ℕ → Cw) (j i : ℕ) :
    ℕ → ℕ → Cw :=
  Function.update (Function.update F j (mix (oA δ s0 (F j) (F (j + 1))) (F j) i)) (j + 1)
    (mix (oB δ s0 (F j) (F (j + 1))) (F (j + 1)) i)

/-- The position of the target cursor before cell `i` (`0` = none). -/
def tpi (n j i : ℕ) : ℕ := if i = 0 then 0 else pos n (j + 1) (i - 1)

theorem cF_j (i : ℕ) : cF δ s0 F j i j i = F j i := by
  simp [cF, mix]

theorem cF_j1 (i : ℕ) : cF δ s0 F j i (j + 1) i = F (j + 1) i := by
  simp [cF, mix]

theorem cF_zero : cF δ s0 F j 0 = F := by
  simp [cF, mix_zero]

theorem upd2 {β : Type} (F : ℕ → β) (j : ℕ) (x x' y : β) :
    Function.update (Function.update (Function.update F j x) (j + 1) y) j x' =
      Function.update (Function.update F j x') (j + 1) y := by
  funext a
  by_cases ha : a = j + 1
  · subst ha; simp
  · by_cases hb : a = j
    · subst hb; simp
    · simp [ha, hb]

theorem cF_succ (i : ℕ) :
    setc (setc (cF δ s0 F j i) (j + 1) i (oB δ s0 (F j) (F (j + 1)) i)) j i
      (oA δ s0 (F j) (F (j + 1)) i) = cF δ s0 F j (i + 1) := by
  simp only [setc, cF, Function.update_self, Function.update_idem, mix_succ,
    Function.update_of_ne (show j ≠ j + 1 by omega), upd2]

theorem pos_j1 (n j i : ℕ) : pos n (j + 1) i = pos n j i + (n + 2) := by unfold pos; ring

variable (P I0 acc0 dflt accI w S) in
/-- From the source cell to the target cell. -/
theorem copy_toT (hj : j + 1 < nb w.length S) (i : ℕ) (hi : i ≤ w.length + 1) :
    Relation.ReflTransGen (PS P I0 acc0 dflt accI w S)
      (mkc w S (.cS I (sc2 δ s0 (F j) (F (j + 1)) i)) i (pos w.length j i)
        (tapeC w.length S (cF δ s0 F j i) 0 (tpi w.length j i)))
      (mkc w S (.cT I (sc2 δ s0 (F j) (F (j + 1)) i) (F j i) (zN w i).isRend) i
        (pos w.length (j + 1) i) (tapeC w.length S (cF δ s0 F j i) (pos w.length j i) 0)) := by
  have hj' : j < nb w.length S := by omega
  have hle := pos_le hj (show i < w.length + 2 by omega)
  have hp1 := pos_j1 w.length j i
  have hn0 := pos_ne0 w.length j i
  set s := sc2 δ s0 (F j) (F (j + 1)) i
  -- the source cell gets the cursor `sc`
  have hw : Function.update (tapeC w.length S (cF δ s0 F j i) 0 (tpi w.length j i))
      (fn (S + 1) (pos w.length j i)) (.c (F j i) true false) =
      tapeC w.length S (cF δ s0 F j i) (pos w.length j i) (tpi w.length j i) := by
    have hb2 : false = decide (pos w.length j i = tpi w.length j i) := by
      symm
      simp only [tpi]
      split_ifs
      · simp [hn0]
      · simp only [decide_eq_false_iff_not]
        rw [pos_j1]; unfold pos; omega
    rw [tapeC_write' _ 0 _ (pos w.length j i) _ _ true false hj' (by omega) (by simp)
      hb2 (fun q h1 h2 => ⟨fun h => absurd h h2, fun h => absurd h h1⟩) (fun _ _ _ => Iff.rfl),
      ← cF_j (δ := δ) (s0 := s0) (F := F) (j := j) i, setc_self]
  have hrd : tapeC w.length S (cF δ s0 F j i) 0 (tpi w.length j i)
      (fn (S + 1) (pos w.length j i)) =
      .c (F j i) (decide (pos w.length j i = 0)) (decide (pos w.length j i = tpi w.length j i)) :=
    by rw [tapeC_fn _ _ _ _ (by omega), tapeN_pos _ _ _ hj' (by omega), cF_j]
  by_cases hi0 : i = 0
  · subst hi0
    have hz : (zN w 0).isLend = true := (zN_isLend w (by omega)).2 rfl
    have hzr : (zN w 0).isRend = false := zN_rend_f w (by omega) (by omega)
    rw [hzr]
    set T' := tapeC w.length S (cF δ s0 F j 0) (pos w.length j 0) 0 with hT'
    have htpi : tpi w.length j 0 = 0 := rfl
    have h1 : Nx P I0 acc0 dflt accI w S
        (mkc w S (.cS I s) 0 (pos w.length j 0) (tapeC w.length S (cF δ s0 F j 0) 0
          (tpi w.length j 0)))
        (mkc w S (.cA I s (F j 0)) 1 (pos w.length j 0 + 1) T') := by
      refine nx (w := w) (g := .c (F j 0) true false) (by omega) ?_ (mvR rfl) (mvR rfl) ?_
      · rw [hrd]; simp only [step, hz, ↓reduceIte]
      · rw [hw, htpi]
    have hA := walk (P := P) (I0 := I0) (acc0 := acc0) (dflt := dflt) (accI := accI)
      (q := .cA I s (F j 0)) rfl T' (fun t => 1 + t) (fun t => pos w.length j 0 + 1 + t)
      w.length (fun t ht => by
        have hz : (zN w (1 + t)).isRend = false := zN_rend_f w (by omega) (by omega)
        refine nx (w := w) (by omega) ?_ (mvR (by omega)) (mvR (by omega))
          (Function.update_eq_self _ _).symm
        simp only [step, hz, Bool.false_eq_true, ↓reduceIte])
    have h2 : Nx P I0 acc0 dflt accI w S
        (mkc w S (.cA I s (F j 0)) (1 + w.length) (pos w.length j 0 + 1 + w.length) T')
        (mkc w S (.cB I s (F j 0)) (w.length + 1) (pos w.length (j + 1) 0) T') := by
      have hz : (zN w (1 + w.length)).isRend = true := (zN_isRend w (by omega)).2 (by omega)
      refine nx (w := w) (by omega) ?_ (by rw [move_fn_stay]; congr 1; omega)
        (mvR (by omega)) (Function.update_eq_self _ _).symm
      simp only [step, hz, ↓reduceIte]
    have hB := walk (P := P) (I0 := I0) (acc0 := acc0) (dflt := dflt) (accI := accI)
      (q := .cB I s (F j 0)) rfl T' (fun t => w.length + 1 - t)
      (fun _ => pos w.length (j + 1) 0) (w.length + 1) (fun t ht => by
        have hz : (zN w (w.length + 1 - t)).isLend = false := zN_lend_f w (by omega) (by omega)
        refine nx (w := w) (by omega) ?_ (mvL (by omega) (by omega)) (move_fn_stay _ _)
          (Function.update_eq_self _ _).symm
        simp only [step, hz, Bool.false_eq_true, ↓reduceIte])
    have h3 : Nx P I0 acc0 dflt accI w S
        (mkc w S (.cB I s (F j 0)) 0 (pos w.length (j + 1) 0) T')
        (mkc w S (.cT I s (F j 0) false) 0 (pos w.length (j + 1) 0) T') := by
      have hz : (zN w 0).isLend = true := (zN_isLend w (by omega)).2 rfl
      refine nx (w := w) (by omega) ?_ (move_fn_stay _ _) (move_fn_stay _ _)
        (Function.update_eq_self _ _).symm
      simp only [step, hz, ↓reduceIte]
    simp only [Nat.add_zero, Nat.sub_self] at hA hB
    exact .head ⟨h1, rfl⟩ (((hA.tail ⟨h2, rfl⟩).trans hB).tail ⟨h3, rfl⟩)
  · have hz : (zN w i).isLend = false := zN_lend_f w (by omega) hi0
    have htp : tpi w.length j i = pos w.length (j + 1) (i - 1) := by simp [tpi, hi0]
    have htp' : pos w.length (j + 1) (i - 1) = pos w.length j i + 1 + w.length := by
      rw [pos_j1]; unfold pos; omega
    have hle1 := pos_le hj (show i - 1 < w.length + 2 by omega)
    set T' := tapeC w.length S (cF δ s0 F j i) (pos w.length j i) (tpi w.length j i) with hT'
    have h1 : Nx P I0 acc0 dflt accI w S
        (mkc w S (.cS I s) i (pos w.length j i) (tapeC w.length S (cF δ s0 F j i) 0
          (tpi w.length j i)))
        (mkc w S (.cR I s (F j i) (zN w i).isRend) i (pos w.length j i + 1) T') := by
      refine nx (w := w) (by omega) ?_ (move_fn_stay _ _) (mvR rfl) hw.symm
      rw [hrd]; simp only [step, hz, Bool.false_eq_true, ↓reduceIte]
    have hscan : ∀ t < w.length, step P I0 acc0 (.cR I s (F j i) (zN w i).isRend) (zN w i)
        (T' (fn (S + 1) (pos w.length j i + 1 + t))) =
        some (.cR I s (F j i) (zN w i).isRend, .stay,
          T' (fn (S + 1) (pos w.length j i + 1 + t)), .right) := by
      intro t ht
      have hd : decide (pos w.length j i + 1 + t = tpi w.length j i) = false := by
        rw [htp, decide_eq_false_iff_not]; omega
      rw [hT', tapeC_int _ _ _ _ (by omega) (by omega), hd]
      simp [step]
    have hR := walk (P := P) (I0 := I0) (acc0 := acc0) (dflt := dflt) (accI := accI)
      (q := .cR I s (F j i) (zN w i).isRend) rfl T' (fun _ => i)
      (fun t => pos w.length j i + 1 + t) w.length (fun t ht =>
        nx (w := w) (by omega) (hscan t ht) (move_fn_stay _ _) (mvR (by omega))
          (Function.update_eq_self _ _).symm)
    have h2 : Nx P I0 acc0 dflt accI w S
        (mkc w S (.cR I s (F j i) (zN w i).isRend) i (pos w.length j i + 1 + w.length) T')
        (mkc w S (.cT I s (F j i) (zN w i).isRend) i (pos w.length (j + 1) i)
          (tapeC w.length S (cF δ s0 F j i) (pos w.length j i) 0)) := by
      have hrd2 : T' (fn (S + 1) (pos w.length j i + 1 + w.length)) =
          .c (cF δ s0 F j i (j + 1) (i - 1)) false true := by
        rw [hT', ← htp', tapeC_fn _ _ _ _ (by omega), tapeN_pos _ _ _ hj (by omega), htp]
        simp only [decide_true]
        congr 1
        simp only [decide_eq_false_iff_not]
        omega
      refine nx (w := w) (g := .c (cF δ s0 F j i (j + 1) (i - 1)) false false) (by omega) ?_
        (move_fn_stay _ _) (mvR (by rw [pos_j1]; unfold pos; omega)) ?_
      · rw [hrd2]; simp [step]
      · rw [hT', ← htp']
        rw [tapeC_write' _ _ _ (pos w.length j i) 0 _ false false hj (by omega)
          (by rw [eq_comm, decide_eq_false_iff_not]; omega) (by simp [pos_ne0])
          (fun _ _ _ => Iff.rfl) ?_, setc_self]
        intro q h1 h2
        rw [htp]
        exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    simp only [Nat.add_zero] at hR
    exact .head ⟨h1, rfl⟩ (hR.tail ⟨h2, rfl⟩)

variable (P I0 acc0 dflt accI w S) in
/-- From the target cell back to the source cursor. -/
theorem copy_fromT (hP : P I = .copy s0 δ kk) (hj : j + 1 < nb w.length S) (i : ℕ)
    (hi : i ≤ w.length + 1) (l : Bool) :
    Relation.ReflTransGen (PS P I0 acc0 dflt accI w S)
      (mkc w S (.cT I (sc2 δ s0 (F j) (F (j + 1)) i) (F j i) l) i
        (pos w.length (j + 1) i) (tapeC w.length S (cF δ s0 F j i) (pos w.length j i) 0))
      (mkc w S (.cL I (sc2 δ s0 (F j) (F (j + 1)) (i + 1)) (oA δ s0 (F j) (F (j + 1)) i) l) i
        (pos w.length j i)
        (tapeC w.length S (setc (cF δ s0 F j i) (j + 1) i (oB δ s0 (F j) (F (j + 1)) i))
          (pos w.length j i) (if l then 0 else pos w.length (j + 1) i))) := by
  have hle := pos_le hj (show i < w.length + 2 by omega)
  have hp1 := pos_j1 w.length j i
  have hn0 := pos_ne0 w.length j i
  set tp' := if l then 0 else pos w.length (j + 1) i with htp'
  set T' := tapeC w.length S (setc (cF δ s0 F j i) (j + 1) i (oB δ s0 (F j) (F (j + 1)) i))
    (pos w.length j i) tp' with hT'
  set q' := Q.cL I (sc2 δ s0 (F j) (F (j + 1)) (i + 1)) (oA δ s0 (F j) (F (j + 1)) i) l
    with hq'
  have h1 : Nx P I0 acc0 dflt accI w S
      (mkc w S (.cT I (sc2 δ s0 (F j) (F (j + 1)) i) (F j i) l) i
        (pos w.length (j + 1) i) (tapeC w.length S (cF δ s0 F j i) (pos w.length j i) 0))
      (mkc w S q' i (pos w.length (j + 1) i - 1) T') := by
    refine nx (w := w) (g := .c (oB δ s0 (F j) (F (j + 1)) i) false !l) (by omega) ?_
      (move_fn_stay _ _) (mvL (by omega) rfl) ?_
    · rw [tapeC_fn _ _ _ _ (by omega), tapeN_pos _ _ _ hj (by omega), cF_j1]
      simp only [step, hP]
      rfl
    · rw [hT', tapeC_write' _ _ _ (pos w.length j i) tp' _ false (!l) hj (by omega)
        (by rw [eq_comm, decide_eq_false_iff_not]; omega) ?_ (fun _ _ _ => Iff.rfl) ?_]
      · cases l <;> simp [htp', pos_ne0]
      · intro q h1 h2
        cases l
        · simp only [htp', Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => absurd h h2, fun h => absurd h h1⟩
        · simp [htp']
  have hscan : ∀ t < w.length + 1, step P I0 acc0 q' (zN w i)
      (T' (fn (S + 1) (pos w.length (j + 1) i - 1 - t))) =
      some (q', .stay, T' (fn (S + 1) (pos w.length (j + 1) i - 1 - t)), .left) := by
    intro t ht
    have hd : decide (pos w.length (j + 1) i - 1 - t = pos w.length j i) = false := by
      rw [decide_eq_false_iff_not]; omega
    rw [hT', tapeC_int _ _ _ _ (by omega) (by omega), hd, hq']
    simp [step]
  have hL := walk (P := P) (I0 := I0) (acc0 := acc0) (dflt := dflt) (accI := accI)
    (q := q') rfl T' (fun _ => i) (fun t => pos w.length (j + 1) i - 1 - t) (w.length + 1)
    (fun t ht => nx (w := w) (by omega) (hscan t ht) (move_fn_stay _ _)
      (mvL (by omega) (by omega)) (Function.update_eq_self _ _).symm)
  simp only [Nat.sub_zero] at hL
  rw [show pos w.length (j + 1) i - 1 - (w.length + 1) = pos w.length j i by omega] at hL
  exact .head ⟨h1, rfl⟩ hL

variable (P I0 acc0 dflt accI w S) in
/-- **All cells of a copy.** -/
theorem copy_run (hP : P I = .copy s0 δ kk) (hj : j + 1 < nb w.length S) :
    ∀ m i, i + m = w.length + 1 →
    Relation.ReflTransGen (PS P I0 acc0 dflt accI w S)
      (mkc w S (.cS I (sc2 δ s0 (F j) (F (j + 1)) i)) i (pos w.length j i)
        (tapeC w.length S (cF δ s0 F j i) 0 (tpi w.length j i)))
      (mkc w S (.bk (kk (sc2 δ s0 (F j) (F (j + 1)) (w.length + 2)))) w.length
        (pos w.length j w.length) (tapeC w.length S (cF δ s0 F j (w.length + 2)) 0 0)) := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have hi' : i = w.length + 1 := by omega
    subst hi'
    have hzr : (zN w (w.length + 1)).isRend = true := (zN_isRend w (by omega)).2 rfl
    have hT := copy_toT P I0 acc0 dflt accI w S (I := I) (s0 := s0) (δ := δ) (F := F) hj
      (w.length + 1) le_rfl
    have hF := copy_fromT P I0 acc0 dflt accI w S hP hj (F := F) (w.length + 1) le_rfl true
    rw [hzr] at hT
    have hle := pos_le hj (show w.length + 1 < w.length + 2 by omega)
    have hp1 := pos_j1 w.length j (w.length + 1)
    have hlast : Nx P I0 acc0 dflt accI w S
        (mkc w S (.cL I (sc2 δ s0 (F j) (F (j + 1)) (w.length + 1 + 1))
          (oA δ s0 (F j) (F (j + 1)) (w.length + 1)) true) (w.length + 1)
          (pos w.length j (w.length + 1))
          (tapeC w.length S (setc (cF δ s0 F j (w.length + 1)) (j + 1) (w.length + 1)
            (oB δ s0 (F j) (F (j + 1)) (w.length + 1))) (pos w.length j (w.length + 1))
            (if true = true then 0 else pos w.length (j + 1) (w.length + 1))))
        (mkc w S (.bk (kk (sc2 δ s0 (F j) (F (j + 1)) (w.length + 2)))) w.length
          (pos w.length j w.length) (tapeC w.length S (cF δ s0 F j (w.length + 2)) 0 0)) := by
      refine nx (w := w) (g := .c (oA δ s0 (F j) (F (j + 1)) (w.length + 1)) false false)
        (by omega) ?_ (mvL (by omega) rfl) (mvL (by omega) (by unfold pos; omega)) ?_
      · rw [tapeC_fn _ _ _ _ (by omega), tapeN_pos _ _ _ (by omega) (by omega)]
        simp [step, kOf, hP]
      · simp only [↓reduceIte]
        rw [tapeC_write' (n := w.length) (S := S) (j := j) (i := w.length + 1) _ _ _ 0 0 _
          false false (by omega)
          (by omega) (by simp [pos_ne0])
          (by simp [pos_ne0]) (fun q h1 h2 => ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
          (fun _ _ _ => Iff.rfl), cF_succ]
    exact (hT.trans hF).tail ⟨hlast, rfl⟩
  | succ m ih =>
    intro i hi
    have hzr : (zN w i).isRend = false := zN_rend_f w (by omega) (by omega)
    have hT := copy_toT P I0 acc0 dflt accI w S (I := I) (s0 := s0) (δ := δ) (F := F) hj i
      (by omega)
    have hF := copy_fromT P I0 acc0 dflt accI w S hP hj (F := F) i (by omega) false
    rw [hzr] at hT
    have hle := pos_le hj (show i < w.length + 2 by omega)
    have hp1 := pos_j1 w.length j i
    have hnext : Nx P I0 acc0 dflt accI w S
        (mkc w S (.cL I (sc2 δ s0 (F j) (F (j + 1)) (i + 1))
          (oA δ s0 (F j) (F (j + 1)) i) false) i (pos w.length j i)
          (tapeC w.length S (setc (cF δ s0 F j i) (j + 1) i (oB δ s0 (F j) (F (j + 1)) i))
            (pos w.length j i) (if false = true then 0 else pos w.length (j + 1) i)))
        (mkc w S (.cS I (sc2 δ s0 (F j) (F (j + 1)) (i + 1))) (i + 1) (pos w.length j (i + 1))
          (tapeC w.length S (cF δ s0 F j (i + 1)) 0 (tpi w.length j (i + 1)))) := by
      have hp1 := pos_j1 w.length j i
      refine nx (w := w) (g := .c (oA δ s0 (F j) (F (j + 1)) i) false false)
        (by omega) ?_ (mvR rfl) (mvR (pos_succ _ _ _).symm) ?_
      · rw [tapeC_fn _ _ _ _ (by omega), tapeN_pos _ _ _ (by omega) (by omega)]
        simp [step]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [tapeC_write' (n := w.length) (S := S) (j := j) (i := i) _ _ _ 0 _ _ false false
          (by omega) (by omega)
          (by simp [pos_ne0])
          (by rw [eq_comm, decide_eq_false_iff_not]; omega)
          (fun q h1 h2 => ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
          (fun _ _ _ => Iff.rfl), cF_succ]
        simp [tpi]
    exact ((hT.trans hF).tail ⟨hnext, rfl⟩).trans (ih (i + 1) (by omega))

/-- **A `copy` instruction is a `Via` path between milestones.** -/
theorem copy_via (hP : P I = .copy s0 δ kk) (hj : j + 1 < nb w.length S) :
    Via (Nx P I0 acc0 dflt accI w S) (Mid w S)
      (mkc w S (.ms I) 0 (pos w.length j 0) (tapeC w.length S F 0 0))
      (mkc w S (.ms (kk (sc2 δ s0 (F j) (F (j + 1)) (w.length + 2)))) 0 (pos w.length j 0)
        (tapeC w.length S (cF δ s0 F j (w.length + 2)) 0 0)) := by
  have hfirst : Nx P I0 acc0 dflt accI w S
      (mkc w S (.ms I) 0 (pos w.length j 0) (tapeC w.length S F 0 0))
      (mkc w S (.cS I (sc2 δ s0 (F j) (F (j + 1)) 0)) 0 (pos w.length j 0)
        (tapeC w.length S (cF δ s0 F j 0) 0 (tpi w.length j 0))) := by
    rw [cF_zero]
    refine nx (w := w) (by omega) ?_ (move_fn_stay _ _) (move_fn_stay _ _)
      (Function.update_eq_self _ _).symm
    simp only [step, hP]
    rfl
  have hle := pos_le (show j < nb w.length S by omega) (show w.length < w.length + 2 by omega)
  have hbk := bk_loop (P := P) (I0 := I0) (acc0 := acc0) (dflt := dflt) (accI := accI) (w := w)
    (kk (sc2 δ s0 (F j) (F (j + 1)) (w.length + 2)))
    (tapeC w.length S (cF δ s0 F j (w.length + 2)) 0 0) w.length
    (pos w.length j w.length) (by omega) (by unfold pos; omega) (by omega)
  rw [show pos w.length j w.length - w.length = pos w.length j 0 by unfold pos; omega] at hbk
  exact .cons hfirst rfl (via_of_path
    ((copy_run P I0 acc0 dflt accI w S hP hj (w.length + 1) 0 (by omega)).trans hbk)
    (bk_end _ _ _))

end Copy

/-! ### Program steps are `Via` paths -/

/-- The milestone of a program state. -/
def phi (w : List α) (S : ℕ) (d : HS Cw Ins) : Cfg Cw TS Ins w.length S :=
  mkc w S (.ms d.ins) 0 (pos w.length d.j 0) (tapeC w.length S d.F 0 0)

theorem hstep_via {d d' : HS Cw Ins} (h : hstep P w S d = some d') :
    Via (Nx P I0 acc0 dflt accI w S) (Mid w S) (phi w S d) (phi w S d') := by
  obtain ⟨I, j, F⟩ := d
  unfold hstep at h
  simp only at h
  split at h
  · rename_i s0 δ kk hP
    split_ifs at h with hj
    cases h
    exact pass_via hP hj
  · rename_i s0 δ kk hP
    split_ifs at h with hj
    cases h
    exact copy_via hP hj
  · rename_i J hP
    split_ifs at h with hj
    cases h
    exact right_via _ hP hj
  · rename_i J hP
    split_ifs at h with hj
    cases h
    exact left_via _ hP hj.1 hj.2
  · cases h

/-- A milestone at a `stop` instruction is stuck. -/
theorem phi_stuck {d : HS Cw Ins} (h : P d.ins = .stop) (y : Cfg Cw TS Ins w.length S) :
    ¬ Nx P I0 acc0 dflt accI w S (phi w S d) y := by
  rintro ⟨q', di, g, dw, hm, -⟩
  have hm' : step P I0 acc0 (.ms d.ins) (inputAt w (phi (TS := TS) w S d).ihead)
      ((phi (TS := TS) w S d).tape (phi (TS := TS) w S d).whead) = some (q', di, g, dw) := hm
  simp only [step, h] at hm'
  cases hm'

end Run

/-! ## The main theorem -/

section Main

variable (P : Ins → Kind α Cw TS Ins) (I0 : Ins) (acc0 : Bool) (dflt : Cw) (accI : Set Ins)
  (w : List α) (S : ℕ)

/-- The program's step relation. -/
def HR (d d' : HS Cw Ins) : Prop := hstep P w S d = some d'

/-- The initial program state: instruction `I0`, block `0`, all cells `dflt`. -/
def d0 (I0 : Ins) (dflt : Cw) : HS Cw Ins := ⟨I0, 0, fun _ _ => dflt⟩

theorem init_eq :
    (dtm P I0 acc0 dflt accI).toNTM.init w S =
      mkc w S .boot0 0 0 (tapeC w.length S (fun _ _ => dflt) 0 0) := by
  apply Config.ext
  · rfl
  · exact Fin.ext (by simp [mkc, fn, NTM.init])
  · exact Fin.ext (by simp [mkc, fn, NTM.init])
  · funext p
    simp only [mkc, NTM.init]
    simp only [NTM.workInit, tapeC, tapeN, DTM.toNTM, dtm]
    split_ifs <;> first | rfl | omega | simp_all

/-- A forced first step. -/
theorem rtg_forced {C : Type} {R : C → C → Prop} {x y c : C}
    (hu : ∀ z, R x z → z = y) (h : Relation.ReflTransGen R x c) :
    c = x ∨ Relation.ReflTransGen R y c := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z, hz, hzc⟩
  · exact Or.inl rfl
  · exact Or.inr (hu z hz ▸ hzc)

/-- **The compiled machine accepts iff the program reaches an accepting instruction**
(for `n ≥ 1`, at least one block, and if the program only gets stuck at `stop`). -/
theorem accepts_iff (hn : 1 ≤ w.length) (hS : 1 ≤ nb w.length S)
    (hstuck : ∀ d, Relation.ReflTransGen (HR P w S) (d0 I0 dflt) d →
      hstep P w S d = none → P d.ins = .stop) :
    (dtm P I0 acc0 dflt accI).toNTM.AcceptsIn w S ↔
      ∃ d, Relation.ReflTransGen (HR P w S) (d0 I0 dflt) d ∧ d.ins ∈ accI := by
  have hle := pos_le hS (show 0 < w.length + 2 by omega)
  have hp0 : pos w.length 0 0 = 1 := by simp [pos]
  set T0 := tapeC w.length S (fun _ _ => dflt : ℕ → ℕ → Cw) 0 0
  -- the boot steps
  have hb1 : Nx P I0 acc0 dflt accI w S (mkc w S .boot0 0 0 T0) (mkc w S .boot1 1 1 T0) :=
    nx (w := w) (by omega) (by simp [step]) (mvR rfl) (mvR rfl) (Function.update_eq_self _ _).symm
  have hphi : phi (TS := TS) w S (d0 I0 dflt) = mkc w S (.ms I0) 0 1 T0 := by
    simp only [phi, d0, hp0]
    rfl
  have hb2 : Nx P I0 acc0 dflt accI w S (mkc w S .boot1 1 1 T0) (phi w S (d0 I0 dflt)) := by
    have hz : (zN w 1).isRend = false := zN_rend_f w (by omega) (by omega)
    rw [hphi]
    refine nx (w := w) (g := T0 (fn (S + 1) 1)) (di := .left) (dw := .stay) (by omega) ?_
      (mvL (by omega) rfl) (move_fn_stay _ _) (Function.update_eq_self _ _).symm
    simp [step, hz]
  have hdet : ∀ x y z, Nx P I0 acc0 dflt accI w S x y → Nx P I0 acc0 dflt accI w S x z →
      y = z := fun _ _ _ h1 h2 => DTM.next_unique _ h1 h2
  constructor
  · rintro ⟨c, hc, hacc⟩
    rw [init_eq] at hc
    rcases rtg_forced (fun z hz => hdet _ _ _ hz hb1) hc with rfl | hc
    · simp [DTM.toNTM, dtm, mkc] at hacc
    rcases rtg_forced (fun z hz => hdet _ _ _ hz hb2) hc with rfl | hc
    · simp [DTM.toNTM, dtm, mkc] at hacc
    -- the program states reachable from `d0`
    let D := {d : HS Cw Ins // Relation.ReflTransGen (HR P w S) (d0 I0 dflt) d}
    have key := sound (S := Nx P I0 acc0 dflt accI w S) (P := Mid w S)
      (T := fun (a b : D) => HR P w S a.val b.val) (φ := fun a => phi w S a.val) hdet
      (fun a b h => hstep_via h)
      (fun a ha => by
        refine ⟨phi w S a.val, Or.inl rfl, fun y => phi_stuck ?_ y⟩
        apply hstuck a.val a.property
        cases hh : hstep P w S a.val with
        | none => rfl
        | some d' => exact absurd hh (ha ⟨d', a.property.tail hh⟩))
      (d₀ := ⟨d0 I0 dflt, .refl⟩) hc (by
        rcases hacc with h | ⟨I, -, h⟩ <;> simp [Mid, h, isMid])
    obtain ⟨d, -, rfl⟩ := key
    refine ⟨d.val, d.property, ?_⟩
    rcases hacc with h | ⟨I, hI, h⟩
    · simp [phi, mkc] at h
    · simp only [phi, mkc, Q.ms.injEq] at h
      rwa [h]
  · rintro ⟨d, hd, hI⟩
    have hc := complete (S := Nx P I0 acc0 dflt accI w S) (P := Mid w S) (T := HR P w S)
      (φ := phi w S) (fun _ _ h => hstep_via h) hd
    refine ⟨phi w S d, ?_, Or.inr ⟨d.ins, hI, rfl⟩⟩
    rw [init_eq]
    exact .head hb1 (.head hb2 hc)

/-- **The empty word:** the machine accepts it iff `acc0`. -/
theorem accepts_nil (hw : w = []) :
    (dtm P I0 acc0 dflt accI).toNTM.AcceptsIn w S ↔ acc0 = true := by
  subst hw
  set T0 := tapeC ([] : List α).length S (fun _ _ => dflt : ℕ → ℕ → Cw) 0 0
  set qz : Q Cw TS Ins := if acc0 then .zacc else .zrej
  have hb1 : Nx P I0 acc0 dflt accI [] S (mkc [] S .boot0 0 0 T0) (mkc [] S .boot1 1 1 T0) :=
    nx (w := []) (by simp) (by simp [step]) (mvR rfl) (mvR rfl)
      (Function.update_eq_self _ _).symm
  have hb2 : Nx P I0 acc0 dflt accI [] S (mkc [] S .boot1 1 1 T0) (mkc [] S qz 1 1 T0) := by
    have hz : (zN ([] : List α) 1).isRend = true := (zN_isRend _ (by simp)).2 (by simp)
    exact nx (w := []) (g := T0 (fn (S + 1) 1)) (di := .stay) (dw := .stay) (by simp)
      (by simp [step, hz, qz]) (move_fn_stay _ _) (move_fn_stay _ _)
      (Function.update_eq_self _ _).symm
  have hdet : ∀ x y z, Nx P I0 acc0 dflt accI [] S x y → Nx P I0 acc0 dflt accI [] S x z →
      y = z := fun _ _ _ h1 h2 => DTM.next_unique _ h1 h2
  have hz : ∀ y, ¬ Nx P I0 acc0 dflt accI [] S (mkc [] S qz 1 1 T0) y := by
    rintro y ⟨q', di, g, dw, hm, -⟩
    have hm' : step P I0 acc0 qz _ _ = some (q', di, g, dw) := hm
    cases acc0 <;> simp [step, qz] at hm'
  constructor
  · rintro ⟨c, hc, hacc⟩
    rw [init_eq] at hc
    rcases rtg_forced (fun z hz => hdet _ _ _ hz hb1) hc with rfl | hc
    · simp [DTM.toNTM, dtm, mkc] at hacc
    rcases rtg_forced (fun z hz => hdet _ _ _ hz hb2) hc with rfl | hc
    · simp [DTM.toNTM, dtm, mkc] at hacc
    rcases Relation.ReflTransGen.cases_head hc with rfl | ⟨z, hz', -⟩
    · cases acc0 <;> simp_all [DTM.toNTM, dtm, mkc, qz]
    · exact absurd hz' (hz z)
  · intro h
    refine ⟨mkc [] S qz 1 1 T0, ?_, ?_⟩
    · rw [init_eq]; exact .head hb1 (.single hb2)
    · simp [DTM.toNTM, dtm, mkc, qz, h]

end Main

/-! ## Passes in closed form -/

section Closed

variable {α : Type}

variable {TS' Cw' : Type}

theorem sc1_const {δ : TS' → InSym α → Cw' → TS' × Cw'} {s0 : TS'} {z : ℕ → InSym α}
    {b : ℕ → Cw'} (h : ∀ s z x, (δ s z x).1 = s) (k : ℕ) : sc1 δ s0 z b k = s0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sc1, h, ih]

theorem o1_ro {δ : TS' → InSym α → Cw' → TS' × Cw'} {s0 : TS'} {z : ℕ → InSym α}
    {b : ℕ → Cw'} (h : ∀ s z x, (δ s z x).2 = x) (i : ℕ) : o1 δ s0 z b i = b i := h _ _ _

theorem mix_ro {o b : ℕ → Cw'} (h : ∀ i, o i = b i) (k : ℕ) : mix o b k = b := by
  funext i; simp [mix, h]

theorem mix_lt {o b : ℕ → Cw'} {k i : ℕ} (h : i < k) : mix o b k i = o i := by
  simp [mix, h]

end Closed

/-! ## Single steps of a block program -/

section Steps

variable {α : Type}

/-- One step of a pass instruction. -/
theorem hr_pass {Cw' TS' Ins' : Type} {P : Ins' → Kind α Cw' TS' Ins'} {w : List α} {S : ℕ}
    {I : Ins'} {s0 : TS'} {δ : TS' → InSym α → Cw' → TS' × Cw'} {kk : TS' → Ins'} {j : ℕ}
    {F : ℕ → ℕ → Cw'} (hP : P I = .pass s0 δ kk) (hj : j < nb w.length S) :
    HR P w S ⟨I, j, F⟩ ⟨kk (sc1 δ s0 (zN w) (F j) (w.length + 2)), j,
      Function.update F j (mix (o1 δ s0 (zN w) (F j)) (F j) (w.length + 2))⟩ := by
  simp [HR, hstep, hP, hj]

/-- One step of a read-only pass: the blocks do not change. -/
theorem hr_ro {Cw' TS' Ins' : Type} {P : Ins' → Kind α Cw' TS' Ins'} {w : List α} {S : ℕ}
    {I : Ins'} {s0 : TS'} {δ : TS' → InSym α → Cw' → TS' × Cw'} {kk : TS' → Ins'} {j : ℕ}
    {F : ℕ → ℕ → Cw'} (hP : P I = .pass s0 δ kk) (hj : j < nb w.length S)
    (hro : ∀ s z x, (δ s z x).2 = x) :
    HR P w S ⟨I, j, F⟩ ⟨kk (sc1 δ s0 (zN w) (F j) (w.length + 2)), j, F⟩ := by
  have h := hr_pass (F := F) hP hj
  rwa [mix_ro (fun i => o1_ro hro i), Function.update_eq_self] at h

/-- One step of a copy instruction. -/
theorem hr_copy {Cw' TS' Ins' : Type} {P : Ins' → Kind α Cw' TS' Ins'} {w : List α} {S : ℕ}
    {I : Ins'} {s0 : TS'} {δ : TS' → Cw' → Cw' → TS' × Cw' × Cw'} {kk : TS' → Ins'} {j : ℕ}
    {F : ℕ → ℕ → Cw'} (hP : P I = .copy s0 δ kk) (hj : j + 1 < nb w.length S) :
    HR P w S ⟨I, j, F⟩ ⟨kk (sc2 δ s0 (F j) (F (j + 1)) (w.length + 2)), j,
      Function.update (Function.update F j
          (mix (oA δ s0 (F j) (F (j + 1))) (F j) (w.length + 2))) (j + 1)
          (mix (oB δ s0 (F j) (F (j + 1))) (F (j + 1)) (w.length + 2))⟩ := by
  simp [HR, hstep, hP, hj]

theorem hr_right {Cw' TS' Ins' : Type} {P : Ins' → Kind α Cw' TS' Ins'} {w : List α} {S : ℕ}
    {I J : Ins'} {j : ℕ} {F : ℕ → ℕ → Cw'} (hP : P I = .right J) (hj : j + 1 < nb w.length S) :
    HR P w S ⟨I, j, F⟩ ⟨J, j + 1, F⟩ := by
  simp [HR, hstep, hP, hj]

theorem hr_left {Cw' TS' Ins' : Type} {P : Ins' → Kind α Cw' TS' Ins'} {w : List α} {S : ℕ}
    {I J : Ins'} {j : ℕ} {F : ℕ → ℕ → Cw'} (hP : P I = .left J) (hj1 : 1 ≤ j)
    (hj : j < nb w.length S) :
    HR P w S ⟨I, j, F⟩ ⟨J, j - 1, F⟩ := by
  simp [HR, hstep, hP, hj, hj1]

end Steps

end Automata.Space.BlockProg
