/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.Cp
import AutomatasProof.Space.QuadSim.Run

/-!
# The simulation half of the space hierarchy, part 10: one move

Frame `i` (block `i`) stands for cell `i` of the tape of `M`: it knows its column (`cm`), its
symbol (`sy`, periodic at the symbol's offset) and, in the head frame only, the state (`st`).

* `core`: from `look`, a move `(q, g) ↦ (q', g', d)` writes the new symbol and puts the new state
  in `bb`; the head frame keeps its column.
-/

namespace Automata.Space.QuadSim

open Automata.LBA (Dir DLBA NLBA)
open Automata.Space.BlockProg

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] {ι : Lt → α} {M : NLBA α Γ σ}
  {D : DLBA α Γ σ} {nd : Bool}

/-- A cell of an initialized frame with column `i`. -/
def cel (i c : ℕ) (sy st sr sq bb : Bool) : Cw := ⟨true, decide (c = i), sy, st, sr, sq, bb⟩

variable (ι M) in
/-- The state track: periodic at the state, in the head frame only. -/
noncomputable def stP (oq : Option σ) (c : ℕ) : Bool :=
  match oq with
  | some q => per ι M (eS q) c
  | none => false

variable (ι M) in
/-- **The frame of tape cell `i`**, holding `g`, and the state if the head is there. -/
noncomputable def fc (i : ℕ) (g : Γ) (oq : Option σ) (c : ℕ) : Cw :=
  cel i c (per ι M (eG g) c) (stP ι M oq c) false false false

section Core

variable (hι : Function.Injective ι)
include hι

/-- **A move, up to the shift of the head.** From `look` in the head frame `h` (whose state
track `X` may be masked), when `look` finds the move `(q', g', d)` in segment `eB + i0`, the
simulator writes the new symbol, and puts the new state in `bb`. -/
theorem core_gen (S : ℕ) (h : ℕ) (hh : h < nb (code ι M).length S) (F : ℕ → ℕ → Cw)
    (X : ℕ → Bool) (g : Γ) {q' : σ} {g' : Γ} {d : Dir}
    (hF : ∀ c < (code ι M).length + 2,
      F h c = cel h c (per ι M (eG g) c) (X c) false false false)
    (hlk : ∃ i0, eB + i0 < nS ι M ∧
      (sc1 (lookD ι) ts0 (zN (code ι M)) (F h) ((code ι M).length + 2)).f1 = true ∧
      (sc1 (lookD ι) ts0 (zN (code ι M)) (F h) ((code ι M).length + 2)).d = d ∧
      ∀ c < (code ι M).length + 2,
        mix (o1 (lookD ι) ts0 (zN (code ι M)) (F h)) (F h) ((code ι M).length + 2) c =
          { F h c with
            sr := decide (c = 1 + (eB + i0) * PP Γ σ + cG σ g')
            sq := decide (c = 1 + (eB + i0) * PP Γ σ + cS Γ q')
            bb := per ι M 0 c }) :
    ∃ F4 : ℕ → ℕ → Cw, ∃ sr4 : ℕ → Bool,
      Relation.ReflTransGen (SX ι nd M S) ⟨.look, h, F⟩ ⟨(mvRet d).ins, h, F4⟩ ∧
      (∀ j, j ≠ h → F4 j = F j) ∧
      ∀ c < (code ι M).length + 2,
        F4 h c = cel h c (per ι M (eG g') c) (X c) (sr4 c) false (per ι M (eS q') c) := by
  have hP := two_le_PP Γ σ
  obtain ⟨i0, hnS, hf1, hd, hout⟩ := hlk
  -- look
  have h1 := hr_pass (P := prog ι nd) (w := code ι M) (S := S) (I := .look) (j := h) (F := F)
    rfl hh
  rw [hf1, hd] at h1
  simp only [↓reduceIte] at h1
  set F1 := Function.update F h (mix (o1 (lookD ι) ts0 (zN (code ι M)) (F h)) (F h)
    ((code ι M).length + 2)) with hF1
  have hF1h : ∀ c < (code ι M).length + 2, F1 h c =
      cel h c (per ι M (eG g) c) (X c)
        (decide (c = 1 + (eB + i0) * PP Γ σ + cG σ g'))
        (decide (c = 1 + (eB + i0) * PP Γ σ + cS Γ q')) (per ι M 0 c) := by
    intro c hc
    rw [hF1, Function.update_self, hout c hc, hF c hc]; rfl
  -- the first copy loop: the new symbol
  have hcG := cG_lt σ g'
  have hcGc := cG_comp σ g'
  obtain ⟨F2, h2, hot2, hF2⟩ := bc_loop hι S (.mid d) h hh hnS (PP Γ σ - 2 - cG σ g')
    (cG σ g') 0 F1 (by omega) (by omega) (fun c hc => by rw [hF1h c hc]; rfl)
    (fun c hc => by rw [hF1h c hc]; rfl)
  -- mid
  have h3 := hr_pass (P := prog ι nd) (w := code ι M) (S := S) (I := .mid d) (j := h) (F := F2)
    rfl hh
  set F3 := Function.update F2 h (mix (o1 (midD ι) ts0 (zN (code ι M)) (F2 h)) (F2 h)
    ((code ι M).length + 2)) with hF3
  have hF3h : ∀ c < (code ι M).length + 2, F3 h c =
      cel h c (per ι M (eG g') c) (X c)
        (decide (c = 1 + (eB + i0) * PP Γ σ + cS Γ q')) false (per ι M 0 c) := by
    intro c hc
    rw [hF3, Function.update_self, mid_eff hι _ c hc, hF2 c hc, hF1h c hc,
      show 0 + (PP Γ σ - 2 - cG σ g') + 1 = eG g' by omega]
    rfl
  -- the second copy loop: the new state
  have hcS := cS_lt Γ q'
  have hcSc := cS_comp Γ q'
  obtain ⟨F4, h4, hot4, hF4⟩ := bc_loop hι S (mvRet d) h hh hnS (PP Γ σ - 2 - cS Γ q')
    (cS Γ q') 0 F3 (by omega) (by omega) (fun c hc => by rw [hF3h c hc]; rfl)
    (fun c hc => by rw [hF3h c hc]; rfl)
  refine ⟨F4, fun c => decide (c = 1 + (eB + i0) * PP Γ σ +
      (cS Γ q' + (PP Γ σ - 2 - cS Γ q') + 1)),
    .head (ix h1) (h2.trans (.head (ix h3) h4)), fun j hj => ?_, fun c hc => ?_⟩
  · rw [hot4 j hj, hF3, Function.update_of_ne hj, hot2 j hj, hF1, Function.update_of_ne hj]
  · rw [hF4 c hc, hF3h c hc, show 0 + (PP Γ σ - 2 - cS Γ q') + 1 = eS q' by omega]
    rfl

/-- **A move of a DLBA, up to the shift of the head.** -/
theorem core (S : ℕ) (h : ℕ) (hh : h < nb (code ι D.toNLBA).length S) (F : ℕ → ℕ → Cw) (q : σ)
    (g : Γ) {q' : σ} {g' : Γ} {d : Dir} (hstep : D.step q g = some (q', g', d))
    (hF : ∀ c < (code ι D.toNLBA).length + 2,
      F h c = cel h c (per ι D.toNLBA (eG g) c) (per ι D.toNLBA (eS q) c) false false false) :
    ∃ F4 : ℕ → ℕ → Cw, ∃ sr4 : ℕ → Bool,
      Relation.ReflTransGen (SX ι nd D.toNLBA S) ⟨.look, h, F⟩ ⟨(mvRet d).ins, h, F4⟩ ∧
      (∀ j, j ≠ h → F4 j = F j) ∧
      ∀ c < (code ι D.toNLBA).length + 2,
        F4 h c = cel h c (per ι D.toNLBA (eG g') c) (per ι D.toNLBA (eS q) c) (sr4 c) false
          (per ι D.toNLBA (eS q') c) :=
  core_gen hι S h hh F _ g hF (look_some hι (F h) q g hstep
    (fun c hc => by rw [hF c hc]; rfl) (fun c hc => by rw [hF c hc]; rfl))

end Core

/-! ## Setting up a frame -/

theorem srcSeg_lt (src : Src) : srcSeg src < nS ι M := by
  have heB := eB_eq
  rw [nS_eq]
  cases src with
  | em b => have := idx_lt b; simp only [srcSeg]; omega
  | _ => simp only [srcSeg]; omega

section Init

variable (hι : Function.Injective ι)
include hι

/-- `iRead` finds the source of the symbol of column `i` of the initial tape. -/
theorem read_src (b : ℕ → Cw) {i : ℕ} (hi : i < (code ι M).length + 2)
    (hcm : ∀ c < (code ι M).length + 2, (b c).cm = decide (c = i)) (k : Bool) :
    ∃ src, readK k (sc1 (readD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)) = .iSrc k src ∧
      srcG ι M src = M.initTape (code ι M) ⟨i, hi⟩ := by
  obtain ⟨r1, r2, r3⟩ := read_eff (ι := ι) (M := M) b hi hcm
  by_cases h0 : i = 0
  · refine ⟨.lm, ?_, ?_⟩
    · simp only [readK, r1, h0, decide_true, ↓reduceIte]
    · simp [srcG, NLBA.initTape, h0]
  by_cases hn : i = (code ι M).length + 1
  · refine ⟨.rm, ?_, ?_⟩
    · simp only [readK, r1, r2, hn, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte, Nat.add_one_ne_zero]
    · simp [srcG, NLBA.initTape, hn]
  · obtain ⟨b0, hb, hcb⟩ := lc_code (M := M) hι (i := i) (by omega) (by omega)
    refine ⟨.em b0, ?_, ?_⟩
    · simp only [readK, r1, r2, r3, h0, hn, hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [srcG, NLBA.initTape, h0, ↓reduceIte,
        show i - 1 < (code ι M).length by omega, ↓reduceDIte]
      rw [← hcb]
      rfl

/-- **Setting up a frame**: from `iRead`, the frame of column `i` gets the symbol of column `i`
of the initial tape. -/
theorem init_seq (S : ℕ) (j : ℕ) (hj : j < nb (code ι M).length S) (k : Bool)
    (F : ℕ → ℕ → Cw) {i : ℕ} (hi : i < (code ι M).length + 2) (X : ℕ → Bool)
    (hF : ∀ c < (code ι M).length + 2, F j c = cel i c false (X c) false false false) :
    ∃ F' : ℕ → ℕ → Cw,
      Relation.ReflTransGen (SX ι nd M S) ⟨.iRead k, j, F⟩ ⟨if k then .stS else .chk, j, F'⟩ ∧
      (∀ j', j' ≠ j → F' j' = F j') ∧
      ∀ c < (code ι M).length + 2, F' j c =
        cel i c (per ι M (eG (M.initTape (code ι M) ⟨i, hi⟩)) c) (X c) false false
          false := by
  have hP := two_le_PP Γ σ
  obtain ⟨src, hsrc, hG⟩ := read_src hι (F j) hi (fun c hc => by rw [hF c hc]; rfl) k
  -- iRead
  have h1 := hr_ro (P := prog ι nd) (w := code ι M) (S := S) (I := .iRead k) (j := j) (F := F)
    rfl hj (fun _ _ _ => rfl)
  rw [hsrc] at h1
  -- iSrc
  have h2 := hr_pass (P := prog ι nd) (w := code ι M) (S := S) (I := .iSrc k src) (j := j)
    (F := F) rfl hj
  set F2 := Function.update F j (mix (o1 (srcD ι src) ts0 (zN (code ι M)) (F j)) (F j)
    ((code ι M).length + 2)) with hF2
  have hF2j : ∀ c < (code ι M).length + 2, F2 j c =
      cel i c false (X c) (decide (c = 1 + srcSeg src * PP Γ σ + cG σ (srcG ι M src))) false
        (per ι M 0 c) := by
    intro c hc
    rw [hF2, Function.update_self, src_eff hι src _ c hc, hF c hc]; rfl
  -- the copy loop
  have hcG := cG_lt σ (srcG ι M src)
  have hcGc := cG_comp σ (srcG ι M src)
  obtain ⟨F3, h3, hot3, hF3⟩ := bc_loop hι S (.iFin k) j hj (srcSeg_lt src)
    (PP Γ σ - 2 - cG σ (srcG ι M src)) (cG σ (srcG ι M src)) 0 F2 (by omega) (by omega)
    (fun c hc => by rw [hF2j c hc]; rfl) (fun c hc => by rw [hF2j c hc]; rfl)
  -- iFin
  have h4 := hr_pass (P := prog ι nd) (w := code ι M) (S := S) (I := .iFin k) (j := j) (F := F3)
    rfl hj
  refine ⟨_, .head (ix h1) (.head (ix h2) (h3.trans (.single (ix h4)))), fun j' hj' => ?_,
    fun c hc => ?_⟩
  · rw [Function.update_of_ne hj', hot3 j' hj', hF2, Function.update_of_ne hj']
  · rw [Function.update_self, iFin_eff _ c hc, hF3 c hc, hF2j c hc,
      show 0 + (PP Γ σ - 2 - cG σ (srcG ι M src)) + 1 = eG (srcG ι M src) by omega, hG]
    rfl

end Init

end Automata.Space.QuadSim
