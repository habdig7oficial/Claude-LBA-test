/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Universal.Layout

/-!
# The universal LBA, part 2: the machine

`U` is a **pass program** (`Space.PassRun`): every pass sweeps the whole tape once, left to
right, with a finite-state transducer. Its work cells (`Cell`) have these tracks:

* `ST`, `SY`, `H`: the configuration of `M` being simulated. In every block, `ST` marks the
  offset `eS q` of the state `q` in the cfg segment (the state is **copied into every
  block**), `SY` marks the offset `eG g` of the block's symbol `g`, and `H` marks every cell
  of the head's block;
* `nST`, `nSY`: the guessed new state and new symbol;
* `X1, …, X4`: four scratch tracks for the offset comparisons.

One step of `M` takes these passes:

1. **guess** (`gStep`, control `main` with choice `some d`): guess `nST`, `nSY` and one
   table entry (marked by a guess on its first cell); check a few one-cell conditions; copy
   into `Xk` the markers that must sit at equal offsets:
   `X1`: the state and the entry's `q`; `X2`: the symbol and the entry's `g`;
   `X3`: `nSY` and the entry's `g'`; `X4`: every `nST` and the entry's `q'`;
2. **shift** (`lStep`, control `loop d`), repeated: move every `Xk` one cell to the right;
   markers reaching the last cell of their segment fall off. The pass fails if some track has
   markers on a last cell and elsewhere (offsets differ), or if, when a track's markers arrive,
   some required marker is missing. When all tracks are empty, go on;
3. **commit** (`cStep`, control `commit d`): `ST := nST`, `SY := nSY` in the head block,
   move `H` one block in direction `d` (moving left, the new `H` is guessed and checked).

A separate pass (control `main`, choice `none`) accepts when `ST` marks an accepting state.
-/

namespace Automata.Universal

open Automata.LBA Automata.Space Automata.Space.PassRun
open Automata.LBA.DetCompl (Tag tagOf)

/-- A work cell of the universal machine. -/
structure Cell where
  /-- the state of `M` (every cfg segment) -/
  ST : Bool
  /-- the symbol of `M`'s cell (cfg segment) -/
  SY : Bool
  /-- the head's block -/
  H : Bool
  /-- the guessed new state -/
  nST : Bool
  /-- the guessed new symbol -/
  nSY : Bool
  /-- scratch: state check -/
  X1 : Bool
  /-- scratch: symbol check -/
  X2 : Bool
  /-- scratch: new symbol check -/
  X3 : Bool
  /-- scratch: new state check -/
  X4 : Bool
  deriving DecidableEq

/-- The blank cell. -/
def Cell.blank : Cell := ⟨false, false, false, false, false, false, false, false, false⟩

/-- Control states. -/
inductive Ctl
  | init
  | main
  | loop (d : Dir)
  | commit (d : Dir)
  | acc
  deriving DecidableEq, Fintype

/-- Fold state of the guess pass. -/
structure GS where
  /-- all checks passed so far -/
  ok : Bool
  /-- the current segment is the selected entry -/
  sel : Bool
  deriving DecidableEq

/-- Fold state of the shift pass, for one scratch track. -/
structure Grp where
  /-- a marker on a last cell was seen -/
  aL : Bool
  /-- a marker on another cell was seen -/
  aN : Bool
  /-- the previous cell's marker -/
  p : Bool
  deriving DecidableEq

/-- Fold state of the shift pass. -/
structure LS where
  /-- track `X1` -/
  g1 : Grp
  /-- track `X2` -/
  g2 : Grp
  /-- track `X3` -/
  g3 : Grp
  /-- track `X4` -/
  g4 : Grp
  /-- every last cell of a cfg segment has `X4` -/
  all4 : Bool
  /-- the last cell of the head's cfg segment has `X3` -/
  hd3 : Bool
  /-- the last cell of some entry has `X1` -/
  en1 : Bool
  /-- the previous cell was a last cell -/
  pLast : Bool
  deriving DecidableEq

/-- Fold state of the commit pass. -/
structure CS where
  /-- all checks passed so far -/
  ok : Bool
  /-- `H` of the previous cell -/
  pH : Bool
  /-- `H` of the previous block (moving right) -/
  cH : Bool
  /-- the guessed new `H` of the previous cell (moving left) -/
  pNH : Bool
  /-- the previous cell is in the first block -/
  pTL : Bool
  deriving DecidableEq

instance : Finite Cell :=
  Finite.of_injective (fun c : Cell => (c.ST, c.SY, c.H, c.nST, c.nSY, c.X1, c.X2, c.X3, c.X4))
    (by rintro ⟨⟩ ⟨⟩ h; simp_all)

instance : Finite GS := Finite.of_injective (fun c : GS => (c.ok, c.sel)) (by
  rintro ⟨⟩ ⟨⟩ h; simp_all)

instance : Finite Grp := Finite.of_injective (fun c : Grp => (c.aL, c.aN, c.p)) (by
  rintro ⟨⟩ ⟨⟩ h; simp_all)

instance : Finite LS :=
  Finite.of_injective (fun c : LS => (c.g1, c.g2, c.g3, c.g4, c.all4, c.hd3, c.en1, c.pLast))
    (by rintro ⟨⟩ ⟨⟩ h; simp_all)

instance : Finite CS := Finite.of_injective (fun c : CS => (c.ok, c.pH, c.cH, c.pNH, c.pTL)) (by
  rintro ⟨⟩ ⟨⟩ h; simp_all)

/-- The fold state of any pass. -/
abbrev St : Type := GS × LS × CS × Bool

/-! ## The passes -/

/-- The initial fold state. -/
def s0 : St :=
  (⟨true, false⟩, ⟨⟨false, false, false⟩, ⟨false, false, false⟩, ⟨false, false, false⟩,
    ⟨false, false, false⟩, true, false, false, false⟩, ⟨true, false, false, false, false⟩, false)

/-- The initialization pass: write the start configuration. -/
def iOut (x : In) : Cell :=
  ⟨decide (x.kind = .cfg) && x.mQ, decide (x.kind = .cfg) && x.mG, decide (x.tag = .L),
    false, false, false, false, false, false⟩

/-- The selection flag in effect at a cell. -/
def gSel (s : GS) (x : In) (b : Bool) : Bool := if x.first then b else s.sel

/-- The one-cell checks of the guess pass. -/
def gChk (d : Dir) (x : In) (t : Cell) (g : Bool × Bool × Bool) : Bool :=
  (!g.1 || decide (x.kind = .cfg)) && (!g.2.1 || (t.H && decide (x.kind = .cfg))) &&
    (!(x.first && g.2.2) || (decide (x.kind = .ent) && decide (x.dir = d)))

/-- **The guess pass.** -/
def gStep (d : Dir) (s : GS) (x : In) (t : Cell) (g : Bool × Bool × Bool) : GS × Cell :=
  (⟨s.ok && gChk d x t g, gSel s x g.2.2⟩,
    ⟨t.ST, t.SY, t.H, g.1, g.2.1,
      (t.ST && t.H) || (gSel s x g.2.2 && x.mQ),
      (t.SY && t.H) || (gSel s x g.2.2 && x.mG),
      g.2.1 || (gSel s x g.2.2 && x.mG'),
      g.1 || (gSel s x g.2.2 && x.mQ')⟩)

/-- One scratch track in the shift pass. -/
def grp (r : Grp) (last b : Bool) : Grp := ⟨r.aL || (b && last), r.aN || (b && !last), b⟩

/-- **The shift pass.** -/
def lStep (s : LS) (x : In) (t : Cell) : LS × Cell :=
  (⟨grp s.g1 x.last t.X1, grp s.g2 x.last t.X2, grp s.g3 x.last t.X3, grp s.g4 x.last t.X4,
      s.all4 && (!(decide (x.kind = .cfg) && x.last) || t.X4),
      s.hd3 || (t.H && decide (x.kind = .cfg) && x.last && t.X3),
      s.en1 || (decide (x.kind = .ent) && x.last && t.X1), x.last⟩,
    ⟨t.ST, t.SY, t.H, t.nST, t.nSY, s.g1.p && !s.pLast, s.g2.p && !s.pLast,
      s.g3.p && !s.pLast, s.g4.p && !s.pLast⟩)

/-- The end of a shift pass: fail, shift again, or commit. -/
def lFin (d : Dir) (s : LS) : Option Ctl :=
  if (s.g1.aL && s.g1.aN) || (s.g2.aL && s.g2.aN) || (s.g3.aL && s.g3.aN) ||
      (s.g4.aL && s.g4.aN) || (s.g4.aL && !s.all4) || (s.g3.aL && !s.hd3) ||
      (s.g1.aL && !s.en1) then none
  else if s.g1.aN || s.g2.aN || s.g3.aN || s.g4.aN then some (.loop d)
  else some (.commit d)

/-- The first cell of a block. -/
def bStart (x : In) : Bool := decide (x.kind = .cfg) && x.first

/-- The new head mark. -/
def newH (d : Dir) (s : CS) (x : In) (t : Cell) (b : Bool) : Bool :=
  match d with
  | .stay => t.H
  | .right => (if bStart x then s.pH else s.cH) || (decide (x.tag = .R) && t.H)
  | .left => b

/-- The check of a guessed new head mark (moving left). -/
def cChk (s : CS) (x : In) (t : Cell) (b : Bool) : Bool :=
  if bStart x then (decide (x.tag = .L) || (s.pNH == (t.H || (s.pTL && s.pH)))) else b == s.pNH

/-- **The commit pass.** -/
def cStep (d : Dir) (s : CS) (x : In) (t : Cell) (b : Bool) : CS × Cell :=
  (⟨s.ok && (decide (d ≠ .left) || cChk s x t b), t.H, if bStart x then s.pH else s.cH, b,
      decide (x.tag = .L)⟩,
    ⟨t.nST, if t.H then t.nSY else t.SY, newH d s x t b, false, false, false, false, false,
      false⟩)

/-- The end of the commit pass. -/
def cFin (d : Dir) (s : CS) : Option Ctl :=
  if s.ok && (decide (d ≠ .left) || !s.pNH) then some .main else none

/-- **The universal machine.** -/
def UP : Prog In Cell Ctl (Option Dir) St (Bool × Bool × Bool) where
  init _ _ := s0
  f c ch s xin t g :=
    match c, ch with
    | .init, _ => (s, iOut (rd xin))
    | .main, none => ((s.1, s.2.1, s.2.2.1, s.2.2.2 || (t.ST && (rd xin).acc)), t)
    | .main, some d => (((gStep d s.1 (rd xin) t g).1, s.2), (gStep d s.1 (rd xin) t g).2)
    | .loop _, _ => ((s.1, (lStep s.2.1 (rd xin) t).1, s.2.2), (lStep s.2.1 (rd xin) t).2)
    | .commit d, _ => ((s.1, s.2.1, (cStep d s.2.2.1 (rd xin) t g.1).1, s.2.2.2),
        (cStep d s.2.2.1 (rd xin) t g.1).2)
    | .acc, _ => (s, t)
  fin c ch s :=
    match c, ch with
    | .init, _ => some .main
    | .main, none => if s.2.2.2 then some .acc else none
    | .main, some d => if s.1.ok then some (.loop d) else none
    | .loop d, _ => lFin d s.2.1
    | .commit d, _ => cFin d s.2.2.1
    | .acc, _ => none
  start := .init
  accept := {.acc}
  blank := Cell.blank
  wl := Cell.blank
  wr := Cell.blank

/-- **The universal language.** -/
def ULang : Set (List In) := UP.toPM.Accepts

/-- The universal language is context-sensitive. -/
theorem ulang_csl : ULang ∈ CSL In := PM.accepts_mem_csl _

end Automata.Universal
