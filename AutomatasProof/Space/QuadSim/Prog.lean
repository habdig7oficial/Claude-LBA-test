/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.Diag

/-!
# The simulation half of the space hierarchy, part 3: the simulator

The simulator is a block program (`Space/BlockProg.lean`). Its input is the code `x` of a DLBA
`M`; its blocks ("frames") have the length of `x` plus the two endmarker cells, and line up
with `x`.

## Layout

**Frame `h` is tape cell `h` of `M`**, and the simulated head is the program's current frame.
In a frame, a value `v` (a symbol or a state) is a marker at offset `v` of **every** segment of
the code (a *periodic* track). The tracks of a cell (`Cw`):

* `ini`: the frame has been set up; `cm`: the column marker, on column `h` in frame `h`;
* `sy`: the symbol of the cell; `st`: the state (head frame only);
* `sr`, `sq`, `bb`: scratch for copying values.

Since the head moves one cell at a time, the frames visited so far are `0, …, m`. A frame is set
up when the head first enters it (`iRead` … `iFin`): its symbol is `M.embed` of the letter of
`x` under its column marker (or an endmarker), read from the `em`, `lm`, `rm` segments.

## One step of `M`

* `chk`: is the state accepting? Then `M` accepts: stop in `rej`.
* `look`: find the move for the state and the symbol. In each `ent` segment the state and the
  symbol are matched cell by cell; if they match, the marks of the new state and symbol (later
  in the same segment) are copied to `sq` and `sr`. No move: `M` halts without accepting; stop
  in `acc`.
* `bc`: **copy a value to every segment.** Shift `sr` and `bb` (which starts on the first cell
  of every segment) one cell to the right until `sr` reaches the last cell of its segment. If
  `sr` started at the complementary offset `P - 1 - v`, then `bb` is now at offset `v`.
* `mid`: the new symbol is in `bb`; start copying the new state.
* `mv d`: move the state to the next frame (`cpR`, `cpL`), or keep it (`fin`).
-/

namespace Automata.Space.QuadSim

open Automata.LBA (Dir)
open Automata.Space.BlockProg

variable {α : Type}

/-! ## Reading letters -/

open Classical in
/-- Read a code letter from the input tape. -/
noncomputable def dl (ι : Lt → α) : InSym α → Option Lt
  | .sym a => if h : ∃ b, ι b = a then some h.choose else none
  | _ => none

theorem dl_sym {ι : Lt → α} (hι : Function.Injective ι) (b : Lt) : dl ι (.sym (ι b)) = some b := by
  have h : ∃ b', ι b' = ι b := ⟨b, rfl⟩
  simp only [dl, h, ↓reduceDIte]
  exact congrArg some (hι h.choose_spec)

@[simp] theorem dl_lend (ι : Lt → α) : dl ι (.lend : InSym α) = none := rfl

@[simp] theorem dl_rend (ι : Lt → α) : dl ι (.rend : InSym α) = none := rfl

/-! ## Cells, transducer states, instructions -/

set_option synthInstance.maxSize 2048 in
/-- A work cell of the simulator. -/
structure Cw where
  ini : Bool
  cm : Bool
  sy : Bool
  st : Bool
  sr : Bool
  sq : Bool
  bb : Bool
  deriving DecidableEq, Fintype

/-- The empty cell. -/
def Cw.z : Cw := ⟨false, false, false, false, false, false, false⟩

set_option synthInstance.maxSize 2048 in
/-- Transducer states: flags, registers, the previous cell, a direction, a letter, a counter. -/
structure TS where
  f1 : Bool
  f2 : Bool
  a : Bool
  g : Bool
  p1 : Bool
  p2 : Bool
  p3 : Bool
  d : Dir
  lt : Option Lt
  cnt : Fin (Fintype.card Lt + 1)
  deriving Fintype

/-- The initial transducer state. -/
def ts0 : TS := ⟨false, false, false, false, false, false, false, .stay, none, 0⟩

/-- Where a frame takes its symbol from. -/
inductive Src where
  | lm
  | rm
  | em (b : Lt)
  deriving DecidableEq, Fintype

/-- What follows a copy loop. -/
inductive Ret where
  | iFin (k : Bool)
  | fin
  | mid (d : Dir)
  | mvR
  | mvL
  deriving DecidableEq, Fintype

/-- The instructions. -/
inductive SI where
  | boot
  | iRead (k : Bool)
  | iSrc (k : Bool) (s : Src)
  | bc (r : Ret)
  | iFin (k : Bool)
  | stS
  | fin
  | chk
  | look
  | mid (d : Dir)
  | mvR
  | cpR
  | rgt (fr : Bool)
  | mvL
  | lft
  | cpL
  | sel
  | drop
  | acc
  | rej
  deriving DecidableEq, Fintype

/-- The instruction after a copy loop. -/
def Ret.ins : Ret → SI
  | .iFin k => .iFin k
  | .fin => .fin
  | .mid d => .mid d
  | .mvR => .mvR
  | .mvL => .mvL

/-- After `mid d`, the copy loop returns to the move. -/
def mvRet : Dir → Ret
  | .stay => .fin
  | .right => .mvR
  | .left => .mvL

/-! ## The passes -/

section Passes

variable (ι : Lt → α)

/-- `boot`: set up frame `0`: column marker on `⊢`. -/
def bootD (s : TS) (z : InSym α) (x : Cw) : TS × Cw :=
  (s, { x with ini := true, cm := z.isLend })

/-- `iRead`: read the letter under the column marker. -/
noncomputable def readD (s : TS) (z : InSym α) (x : Cw) : TS × Cw :=
  ({ s with
      f1 := s.f1 || (x.cm && z.isLend)
      f2 := s.f2 || (x.cm && z.isRend)
      lt := if x.cm then dl ι z else s.lt }, x)

/-- The source after `iRead`. -/
def readK (k : Bool) (s : TS) : SI :=
  if s.f1 then .iSrc k .lm else if s.f2 then .iSrc k .rm else
    match s.lt with
    | some b => .iSrc k (.em b)
    | none => .rej

/-- Count `em` segments: the counter including this cell. -/
def cntAt (s : TS) (b : Lt) : Fin (Fintype.card Lt + 1) :=
  if b.k = .em ∧ b.fst = true then
    (if h : (s.cnt : ℕ) + 1 < Fintype.card Lt + 1 then ⟨s.cnt + 1, h⟩ else s.cnt)
  else s.cnt

/-- Is the letter the mark of the source segment? -/
noncomputable def srcMk (src : Src) (s : TS) (b : Lt) : Bool :=
  match src with
  | .lm => decide (b.k = .lm) && b.m1
  | .rm => decide (b.k = .rm) && b.m1
  | .em b0 => decide (b.k = .em) && b.m1 && decide ((cntAt s b : ℕ) = allLt.idxOf b0 + 1)

/-- `iSrc`: mark the source in `sr`, and the first cells of all segments in `bb`. -/
noncomputable def srcD (src : Src) (s : TS) (z : InSym α) (x : Cw) : TS × Cw :=
  match dl ι z with
  | some b => ({ s with cnt := cntAt s b }, { x with sr := srcMk src s b, bb := b.fst })
  | none => (s, { x with sr := false, bb := false })

/-- `bc`: shift `sr` and `bb` one cell right; flag: `sr` arrives on a last cell. -/
noncomputable def bcD (s : TS) (z : InSym α) (x : Cw) : TS × Cw :=
  ({ s with
      p1 := x.sr
      p2 := x.bb
      f1 := s.f1 || (s.p1 && match dl ι z with | some b => b.lst | none => false) },
    { x with sr := s.p1, bb := s.p2 })

/-- `iFin`: the copied value is the symbol. -/
def iFinD (s : TS) (_ : InSym α) (x : Cw) : TS × Cw :=
  (s, { x with sy := x.bb, sr := false, bb := false })

/-- `stS`: start copying the start state. -/
noncomputable def stSD (s : TS) (z : InSym α) (x : Cw) : TS × Cw :=
  match dl ι z with
  | some b => (s, { x with sr := decide (b.k = .st) && b.m1, bb := b.fst })
  | none => (s, { x with sr := false, bb := false })

/-- `fin`: the copied value is the state. -/
def finD (s : TS) (_ : InSym α) (x : Cw) : TS × Cw :=
  (s, { x with st := x.bb, sr := false, sq := false, bb := false })

/-- `chk`: is the state accepting? -/
noncomputable def chkD (s : TS) (z : InSym α) (x : Cw) : TS × Cw :=
  ({ s with
      f1 := s.f1 || (x.st && match dl ι z with
        | some b => decide (b.k = .ac) && b.m1
        | none => false) }, x)

/-- `look`: find the move. In an `ent` segment, `a` and `g` say whether the state and the
symbol matched so far; the copied values lie after the matched ones, so `sq`, `sr` get the new
state and symbol of the matching move. On the last cell the match is recorded. -/
noncomputable def lookD (s : TS) (z : InSym α) (x : Cw) : TS × Cw :=
  match dl ι z with
  | some b =>
    if b.k = .ent then
      let a := if b.fst then x.st && b.m1 else s.a || (x.st && b.m1)
      let g := if b.fst then x.sy && b.m2 else s.g || (x.sy && b.m2)
      ({ s with
          a := a
          g := g
          f1 := s.f1 || (b.lst && s.a && s.g)
          d := if b.lst && s.a && s.g then b.dir else s.d },
        { x with sr := s.a && s.g && b.m4, sq := s.a && s.g && b.m3, bb := b.fst })
    else (s, { x with sr := false, sq := false, bb := b.fst })
  | none => (s, { x with sr := false, sq := false, bb := false })

/-- `mid`: the new symbol is copied; start copying the new state. -/
noncomputable def midD (s : TS) (z : InSym α) (x : Cw) : TS × Cw :=
  (s, { x with
    sy := x.bb
    sr := x.sq
    sq := false
    bb := match dl ι z with | some b => b.fst | none => false })

/-- `mvR`: is this the last frame (column marker on `⊣`)? -/
def mvRD (s : TS) (z : InSym α) (x : Cw) : TS × Cw :=
  ({ s with f1 := s.f1 || (x.cm && z.isRend) }, x)

/-- `mvL`: is this the first frame (column marker on `⊢`)? -/
def mvLD (s : TS) (z : InSym α) (x : Cw) : TS × Cw :=
  ({ s with f1 := s.f1 || (x.cm && z.isLend) }, x)

/-- `cpR`: hand the state to the next frame; set up its column marker if it is fresh. -/
def cpRD (s : TS) (x y : Cw) : TS × Cw × Cw :=
  ({ s with
      p3 := x.cm
      f1 := s.f1 || !y.ini },
    { x with st := false, sr := false, bb := false },
    { y with
      st := x.bb
      ini := true
      cm := if y.ini then y.cm else s.p3 })

/-- `cpL` (from the frame below): hand the state down. -/
def cpLD (s : TS) (x y : Cw) : TS × Cw × Cw :=
  (s, { x with st := y.bb }, { y with st := false, sr := false, bb := false })

/-- `sel`: keep the state mark of the first `ent` segment that still has one, clear the others.
Then `look` sees exactly one candidate move. -/
noncomputable def keepD (s : TS) (z : InSym α) (x : Cw) : TS × Cw :=
  match dl ι z with
  | some b =>
    if b.k = .ent ∧ x.st = true then
      (if s.f1 then (s, { x with st := false }) else ({ s with f1 := true }, x))
    else (s, x)
  | none => (s, x)

/-- `drop`: clear the first state mark in the `ent` segments (drop the first candidate move);
report whether there was one. -/
noncomputable def dropD (s : TS) (z : InSym α) (x : Cw) : TS × Cw :=
  match dl ι z with
  | some b =>
    if b.k = .ent ∧ x.st = true ∧ s.f1 = false then ({ s with f1 := true }, { x with st := false })
    else (s, x)
  | none => (s, x)

/-- **The simulator.** With `nd = false` it is the deterministic simulator of the diagonal:
`chk` rejects at an accepting state, and `look` accepts when no move exists. With `nd = true` it
is the nondeterministic simulator: `chk` accepts at an accepting state, and otherwise `sel`
keeps one candidate move, after any number of `drop`s (the branching, `chN`); `look` rejects
when the kept move does not apply. -/
noncomputable def prog (nd : Bool) : SI → Kind α Cw TS SI
  | .boot => .pass ts0 bootD fun _ => .iRead true
  | .iRead k => .pass ts0 (readD ι) (readK k)
  | .iSrc k src => .pass ts0 (srcD ι src) fun _ => .bc (.iFin k)
  | .bc r => .pass ts0 (bcD ι) fun s => if s.f1 then r.ins else .bc r
  | .iFin k => .pass ts0 iFinD fun _ => if k then .stS else .chk
  | .stS => .pass ts0 (stSD ι) fun _ => .bc .fin
  | .fin => .pass ts0 finD fun _ => .chk
  | .chk => .pass ts0 (chkD ι) fun s =>
      if s.f1 then (if nd then .acc else .rej) else (if nd then .sel else .look)
  | .look => .pass ts0 (lookD ι) fun s =>
      if s.f1 then .bc (.mid s.d) else (if nd then .rej else .acc)
  | .mid d => .pass ts0 (midD ι) fun _ => .bc (mvRet d)
  | .mvR => .pass ts0 mvRD fun s => if s.f1 then .fin else .cpR
  | .cpR => .copy ts0 cpRD fun s => .rgt s.f1
  | .rgt fr => .right (if fr then .iRead false else .chk)
  | .mvL => .pass ts0 mvLD fun s => if s.f1 then .fin else .lft
  | .lft => .left .cpL
  | .cpL => .copy ts0 cpLD fun _ => .chk
  | .sel => .pass ts0 (keepD ι) fun _ => .look
  | .drop => .pass ts0 (dropD ι) fun s => if s.f1 then .sel else .rej
  | .acc => .stop
  | .rej => .stop

/-- **The simulator as a deterministic machine.** -/
noncomputable def sim : DTM α (W Cw) (Q Cw TS SI) :=
  dtm (prog ι false) .boot false Cw.z {.acc}

/-- **The branching of the nondeterministic simulator**: at `sel`, it may `drop` instead. -/
def chN : SI → Option SI
  | .sel => some .drop
  | _ => none

end Passes

end Automata.Space.QuadSim
