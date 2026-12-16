/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.BlockProg
import AutomatasProof.LBA.Universal.Layout

/-!
# The simulation half of the space hierarchy, part 1: codes of machines

To prove `DSPACE(n) ⊊ DSPACE(n²)` we need a deterministic machine with quadratic space that
runs a DLBA `M` given by a word, its **code** (and, for the nondeterministic hierarchy, a
nondeterministic machine with quadratic space that runs an NLBA). Codes are defined for NLBAs;
a DLBA is coded as `M.toNLBA`. This file fixes the code. It is chosen so that
the simulator (a block program, `Space/BlockProg.lean`) can read it easily.

## Segments

A code is a sequence of **segments**, all of the same length `P = |σ| + |Γ| + 2`. A state `q`
is the offset `eS q ∈ [1, |σ|]` of a segment, a tape symbol `g` the offset `eG g ∈ [1, |Γ|]`.
Values that the simulator must *copy* are written at the complementary offset
`P - 1 - v`, because the simulator copies a value by shifting a marker to the end of its
segment. The segments are:

* `st`: the start state, at `cS M.start`;
* `ac`: the accepting states, at `eS q`;
* `lm`, `rm`: the endmarker symbols, at `cG M.lmark`, `cG M.rmark`;
* `em`, one for each code letter `b` (in the order of `allLt`): `M.embed b`, at `cG`;
* for each move `(q, g) ↦ (q', g', d)` of `M`: an `ent` segment with `q`, `g`, `q'`, `g'` on
  tracks 1 to 4 (at `eS q`, `eG g`, `cS q'`, `cG g'`), whose letters carry the direction `d`.

The segment length is `P = 2 (|σ| + |Γ|) + 2`, so that the copied values `cS q'`, `cG g'` lie
after `eS q` and `eG g`: a left-to-right pass knows whether `q` and `g` match before it reaches
`q'` and `g'`.

Each letter also says whether it is the first or the last of its segment.

The code is a word over a small alphabet `Lt`. To use it over another alphabet `α` we only
need an injection `ι : Lt → α`.
-/

namespace Automata.Space.QuadSim

open Automata.LBA

/-! ## Letters -/

/-- Segment kinds. -/
inductive SK where
  | st
  | ac
  | lm
  | rm
  | em
  | ent
  deriving DecidableEq, Fintype

set_option synthInstance.maxSize 2048 in
/-- **The letters of codes.** -/
structure Lt where
  /-- first cell of its segment -/
  fst : Bool
  /-- last cell of its segment -/
  lst : Bool
  /-- the kind of segment -/
  k : SK
  /-- mark on track 1 -/
  m1 : Bool
  /-- mark on track 2 -/
  m2 : Bool
  /-- mark on track 3 -/
  m3 : Bool
  /-- mark on track 4 -/
  m4 : Bool
  /-- the direction (of an `ent` segment) -/
  dir : Dir
  deriving DecidableEq, Fintype

/-- Every letter, once. -/
noncomputable def allLt : List Lt := (Finset.univ : Finset Lt).toList

theorem mem_allLt (b : Lt) : b ∈ allLt := Finset.mem_toList.2 (Finset.mem_univ b)

theorem nodup_allLt : allLt.Nodup := Finset.nodup_toList _

theorem allLt_length : allLt.length = Fintype.card Lt := Finset.length_toList _

/-- A segment: its kind, its four tracks of marks (by offset), its direction. -/
structure Seg where
  k : SK
  m1 : ℕ → Bool
  m2 : ℕ → Bool
  m3 : ℕ → Bool
  m4 : ℕ → Bool
  dir : Dir

/-- The letter at offset `o` of a segment of length `P`. -/
def ltAt (P : ℕ) (s : Seg) (o : ℕ) : Lt :=
  ⟨decide (o = 0), decide (o + 1 = P), s.k, s.m1 o, s.m2 o, s.m3 o, s.m4 o, s.dir⟩

/-- A list of segments, written out. -/
def word (P : ℕ) (l : List Seg) : List Lt := l.flatMap fun s => (List.range P).map (ltAt P s)

theorem word_length (P : ℕ) (l : List Seg) : (word P l).length = l.length * P := by
  induction l with
  | nil => simp [word]
  | cons s l ih =>
    simp only [word, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range] at ih ⊢
    rw [ih, List.length_cons, Nat.succ_mul]
    omega

/-- **The letter at position `i`** of a written-out list of segments. -/
theorem word_get (P : ℕ) (hP : 0 < P) (l : List Seg) (i : ℕ) :
    (word P l)[i]? = (l[i / P]?).map fun s => ltAt P s (i % P) := by
  induction l generalizing i with
  | nil => simp [word]
  | cons s l ih =>
    have hw : word P (s :: l) = (List.range P).map (ltAt P s) ++ word P l := by
      simp [word]
    rw [hw]
    by_cases hi : i < P
    · rw [List.getElem?_append_left (by simpa using hi)]
      rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      simp [hi]
    · rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_range,
        ih (i - P)]
      have h1 : i / P = (i - P) / P + 1 := by
        rw [Nat.div_eq_sub_div hP (by omega)]
      have h2 : i % P = (i - P) % P := by
        rw [Nat.mod_eq_sub_mod (by omega)]
      rw [h1, h2]
      simp

/-! ## The code of an NLBA -/

section Code

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ]

variable (Γ σ) in
/-- The segment length. -/
def PP : ℕ := 2 * (Fintype.card σ + Fintype.card Γ) + 2

/-- The offset of a state. -/
noncomputable def eS (q : σ) : ℕ := (Fintype.equivFin σ q : ℕ) + 1

/-- The offset of a symbol. -/
noncomputable def eG (g : Γ) : ℕ := (Fintype.equivFin Γ g : ℕ) + 1

variable (Γ) in
/-- The complementary offset of a state (for values to be copied). -/
noncomputable def cS (q : σ) : ℕ := PP Γ σ - 1 - eS q

variable (σ) in
/-- The complementary offset of a symbol. -/
noncomputable def cG (g : Γ) : ℕ := PP Γ σ - 1 - eG g

theorem eS_pos (q : σ) : 1 ≤ eS q := by unfold eS; omega

theorem eG_pos (g : Γ) : 1 ≤ eG g := by unfold eG; omega

theorem eS_le (q : σ) : eS q ≤ Fintype.card σ := by
  have := (Fintype.equivFin σ q).isLt; unfold eS; omega

theorem eG_le (g : Γ) : eG g ≤ Fintype.card Γ := by
  have := (Fintype.equivFin Γ g).isLt; unfold eG; omega

theorem eS_inj {q q' : σ} (h : eS q = eS q') : q = q' := by
  unfold eS at h
  exact (Fintype.equivFin σ).injective (Fin.ext (by omega))

theorem eG_inj {g g' : Γ} (h : eG g = eG g') : g = g' := by
  unfold eG at h
  exact (Fintype.equivFin Γ).injective (Fin.ext (by omega))

variable (Γ) in
theorem eS_lt (q : σ) : eS q + 1 < PP Γ σ := by
  have := eS_le q; unfold PP; omega

variable (σ) in
theorem eG_lt (g : Γ) : eG g + 1 < PP Γ σ := by
  have := eG_le g; unfold PP; omega

variable (Γ) in
theorem cS_lt (q : σ) : cS Γ q + 1 < PP Γ σ := by
  have := eS_pos q; have := eS_lt Γ q; unfold cS; omega

variable (σ) in
theorem cG_lt (g : Γ) : cG σ g + 1 < PP Γ σ := by
  have := eG_pos g; have := eG_lt σ g; unfold cG; omega

variable (Γ) in
theorem cS_comp (q : σ) : PP Γ σ - 1 - cS Γ q = eS q := by
  have := eS_lt Γ q; unfold cS; omega

variable (σ) in
theorem cG_comp (g : Γ) : PP Γ σ - 1 - cG σ g = eG g := by
  have := eG_lt σ g; unfold cG; omega

variable (Γ) in
theorem cS_inj {q q' : σ} (h : cS Γ q = cS Γ q') : q = q' := by
  apply eS_inj; rw [← cS_comp Γ q, ← cS_comp Γ q', h]

variable (σ) in
theorem cG_inj {g g' : Γ} (h : cG σ g = cG σ g') : g = g' := by
  apply eG_inj; rw [← cG_comp σ g, ← cG_comp σ g', h]

variable (Γ σ) in
theorem two_le_PP : 2 ≤ PP Γ σ := by unfold PP; omega

/-- A move `(q, g) ↦ (q', g', d)`. -/
abbrev Mv (Γ σ : Type) : Type := σ × Γ × σ × Γ × Dir

variable (ι : Lt → α) (M : NLBA α Γ σ)

open Classical in
/-- **The moves of `M`, as a list.** -/
noncomputable def ents : List (Mv Γ σ) :=
  (Finset.univ.filter fun e : Mv Γ σ => e.2.2 ∈ M.step e.1 e.2.1).toList

theorem mem_ents (e : Mv Γ σ) : e ∈ ents M ↔ e.2.2 ∈ M.step e.1 e.2.1 := by
  classical
  simp [ents]

/-- The segment of a single mark on track 1. -/
def seg1 (k : SK) (v : ℕ) : Seg :=
  ⟨k, fun o => decide (o = v), fun _ => false, fun _ => false, fun _ => false, .stay⟩

open Classical in
/-- The header: start state, accepting states, endmarkers, letters. -/
noncomputable def hdr : List Seg :=
  [seg1 .st (cS Γ M.start),
    ⟨.ac, fun o => decide (∃ q ∈ M.accept, o = eS q), fun _ => false, fun _ => false,
      fun _ => false, .stay⟩,
    seg1 .lm (cG σ M.lmark), seg1 .rm (cG σ M.rmark)] ++
  allLt.map fun b => seg1 .em (cG σ (M.embed (ι b)))

/-- The segment of a move. -/
noncomputable def entSeg (e : Mv Γ σ) : Seg :=
  ⟨.ent, fun o => decide (o = eS e.1), fun o => decide (o = eG e.2.1),
    fun o => decide (o = cS Γ e.2.2.1), fun o => decide (o = cG σ e.2.2.2.1), e.2.2.2.2⟩

/-- **All segments of the code.** -/
noncomputable def segs : List Seg := hdr ι M ++ (ents M).map entSeg

/-- **The code of `M`**, over `Lt`. -/
noncomputable def codeL : List Lt := word (PP Γ σ) (segs ι M)

/-- **The code of `M`**, over `α`. -/
noncomputable def code : List α := (codeL ι M).map ι

theorem hdr_length : (hdr ι M).length = 4 + Fintype.card Lt := by
  simp [hdr, allLt_length]; omega

theorem segs_length : (segs ι M).length = 4 + Fintype.card Lt + (ents M).length := by
  rw [segs, List.length_append, hdr_length, List.length_map]

theorem code_length :
    (code ι M).length = (4 + Fintype.card Lt + (ents M).length) * PP Γ σ := by
  rw [code, List.length_map, codeL, word_length, segs_length]

theorem code_pos : 1 ≤ (code ι M).length := by
  rw [code_length]
  have := two_le_PP Γ σ
  nlinarith

end Code

end Automata.Space.QuadSim
