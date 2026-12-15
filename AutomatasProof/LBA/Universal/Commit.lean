/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Universal.Passes

/-!
# The universal LBA, part 5: the commit pass in closed form

The commit pass copies `nST` into `ST`, `nSY` into `SY` in the head's block, and moves the
head mark `H` (which covers the whole block `h`) one block in direction `d`:

* moving **right**, a cell's new mark is the old mark of the previous block, carried
  through the fold (`car_eq`); the last block keeps its mark (the head cannot leave the tape);
* moving **left**, the new mark is guessed, and the pass checks the guess at every block
  boundary. `left_iff` shows that the checks pass exactly for the right guess.

Either way, when the pass succeeds the new mark is on block `move h d` (`commit_H`).
-/

namespace Automata.Universal

open Automata.LBA Automata.Space Automata.Space.PassRun
open Automata.LBA.DetCompl (Tag tagOf)

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] (M : NLBA α Γ σ) (w : List α)
variable (d : Dir) (T : Pos M w → Cell) (g : Pos M w → Bool × Bool × Bool) (ch : Option Dir)

theorem xi_bStart (j : Pos M w) :
    bStart (xi M w j) = decide (sg M w j = 0 ∧ of M w j = 0) := by
  unfold bStart
  rw [xi_first]
  by_cases h : sg M w j = 0
  · have : (xi M w j).kind = .cfg := (xi_cfg M w j).mpr h
    simp [this, h]
  · have : (xi M w j).kind ≠ .cfg := fun h' => h ((xi_cfg M w j).mp h')
    simp [this, h]

theorem tag_L (j : Pos M w) : tagOf (bk M w j) = .L ↔ (bk M w j : ℕ) = 0 := BlockSim.tagOf_L

theorem tag_R (j : Pos M w) : tagOf (bk M w j) = .R ↔ (bk M w j : ℕ) = w.length + 1 :=
  BlockSim.tagOf_R

/-- Not the first cell of a block: same block as the previous cell. -/
theorem bk_pv (j : Pos M w) (hp : 0 < (j : ℕ)) (hb : ¬ (sg M w j = 0 ∧ of M w j = 0)) :
    bk M w (pv M w j hp) = bk M w j := by
  by_cases h0 : of M w j = 0
  · exact (pv_seg M w j hp h0 (fun h => hb ⟨h, h0⟩)).1
  · exact (pv_in M w j hp h0).1

/-! ## Moving right: the carried mark -/

theorem car_eq (h : Fin (w.length + 2)) (hH : ∀ j, (T j).H = decide (bk M w j = h)) :
    ∀ (i : ℕ) (hi : i < (enc M w).length + 2),
      (if bStart (xi M w ⟨i, hi⟩) then (UP.stAt (enc M w) (.commit d) ch T g i).2.2.1.pH
        else (UP.stAt (enc M w) (.commit d) ch T g i).2.2.1.cH) =
      decide ((bk M w ⟨i, hi⟩ : ℕ) = h + 1) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have h0 := coords_zero M w ⟨0, hi⟩ rfl
    have hb : bStart (xi M w ⟨0, hi⟩) = true := by
      rw [xi_bStart]; exact decide_eq_true ⟨h0.2.1, h0.2.2⟩
    simp only [hb, ↓reduceIte, h0.1]
    change false = _
    symm
    apply decide_eq_false
    simp
  | succ i ih =>
    intro hi
    have hi' : i < (enc M w).length + 2 := by omega
    have hp : 0 < ((⟨i + 1, hi⟩ : Pos M w) : ℕ) := by simp
    have e : pv M w ⟨i + 1, hi⟩ hp = ⟨i, hi'⟩ := Fin.ext (by simp [pv])
    rw [Prog.stAt_succ hi']
    by_cases hb : sg M w ⟨i + 1, hi⟩ = 0 ∧ of M w ⟨i + 1, hi⟩ = 0
    · rw [xi_bStart]
      simp only [decide_eq_true hb, ↓reduceIte]
      change (T ⟨i, hi'⟩).H = _
      rw [hH]
      have := (pv_blk M w ⟨i + 1, hi⟩ hp hb.2 hb.1).1
      rw [e] at this
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Fin.ext_iff]
      omega
    · have hb' : decide (sg M w ⟨i + 1, hi⟩ = 0 ∧ of M w ⟨i + 1, hi⟩ = 0) = false := by
        simpa using hb
      rw [xi_bStart]
      simp only [hb', Bool.false_eq_true, ↓reduceIte]
      change (if bStart (xi M w ⟨i, hi'⟩) then _ else _) = _
      rw [ih hi', ← e, bk_pv M w _ hp hb]

/-! ## The new head mark -/

theorem newH_right (h : Fin (w.length + 2)) (hH : ∀ j, (T j).H = decide (bk M w j = h))
    (j : Pos M w) :
    newH .right (UP.stAt (enc M w) (.commit .right) ch T g j).2.2.1 (xi M w j) (T j) (g j).1 =
      decide (bk M w j = move h .right) := by
  simp only [newH]
  have hc := car_eq M w .right T g ch h hH j j.isLt
  simp only [Fin.eta] at hc
  rw [hc, hH, xi_tag]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, tag_R, Fin.ext_iff]
  have := h.isLt
  have := (bk M w j).isLt
  rw [BlockSim.move_right_val]
  split_ifs with hh <;> omega

/-! ## Moving left: checking the guessed mark -/

/-- The check at cell `j`, given the previous cell's guess `pn`, mark `ph` and block tag. -/
theorem cChk_eq (ok cH pn ph ptl : Bool) (x : In) (t : Cell) (b : Bool) :
    cChk ⟨ok, ph, cH, pn, ptl⟩ x t b =
      if bStart x then (decide (x.tag = .L) || (pn == (t.H || (ptl && ph)))) else (b == pn) :=
  rfl

/-- The first cell of block `b`. -/
noncomputable def bs (b : Fin (w.length + 2)) : Pos M w :=
  at3 M w b 0 0 (by have := two_le_WW M; omega) (by have := (two_le_LL : 2 ≤ LL Γ σ); omega)

/-- A guess that passes the checks inside blocks is constant on each block. -/
theorem const_blk (nh : Pos M w → Bool)
    (hin : ∀ (j : Pos M w) (hp : 0 < (j : ℕ)), ¬ (sg M w j = 0 ∧ of M w j = 0) →
      nh j = nh (pv M w j hp)) :
    ∀ j, nh j = nh (bs M w (bk M w j)) := by
  have key : ∀ k (j : Pos M w), (j : ℕ) % BB M = k → nh j = nh (bs M w (bk M w j)) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      congr 1
      have hc := at3_coords M w (bk M w j) 0 0 (by have := two_le_WW M; omega)
        (by have := (two_le_LL : 2 ≤ LL Γ σ); omega)
      apply pos_ext M w hc.1.symm
      · rw [hc.2.1]; simp [sg, hj]
      · rw [hc.2.2]; simp only [of]; rw [← Nat.mod_mod_of_dvd _ (LL_dvd M), hj]; rfl
    | succ k ih =>
      intro j hj
      have hp : 0 < (j : ℕ) := by
        rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
        · rw [h] at hj; simp at hj
        · exact h
      have hb : ¬ (sg M w j = 0 ∧ of M w j = 0) := by
        rintro ⟨h1, h2⟩
        have := coord M w j
        rw [h1, h2, zero_mul, add_zero, add_zero] at this
        rw [this, Nat.mul_mod_left] at hj
        omega
      rw [hin j hp hb, ih (pv M w j hp), bk_pv M w j hp hb]
      have hB := four_le_BB M
      simp only [pv]
      have h1 := Nat.div_add_mod' (j : ℕ) (BB M)
      have h2 := Nat.div_add_mod' ((j : ℕ) - 1) (BB M)
      have h3 : ((j : ℕ) - 1) / BB M = (j : ℕ) / BB M := by
        have := bk_pv M w j hp hb
        simp only [bk, pv, Fin.ext_iff] at this
        exact this
      rw [h3] at h2
      omega
  exact fun j => key _ j rfl

/-- The last cell of block `b`, as the cell before the first cell of block `b + 1`. -/
theorem pv_bs (b : Fin (w.length + 2)) (hb : (b : ℕ) + 1 < w.length + 2)
    (hp : 0 < ((bs M w ⟨b + 1, hb⟩ : Pos M w) : ℕ)) :
    bk M w (pv M w (bs M w ⟨b + 1, hb⟩) hp) = b := by
  have hc : bk M w (bs M w ⟨b + 1, hb⟩) = ⟨b + 1, hb⟩ ∧ sg M w (bs M w ⟨b + 1, hb⟩) = 0 ∧
      of M w (bs M w ⟨b + 1, hb⟩) = 0 := at3_coords M w ⟨(b : ℕ) + 1, hb⟩ 0 0 _ _
  have := (pv_blk M w (bs M w ⟨b + 1, hb⟩) hp hc.2.2 hc.2.1).1
  rw [hc.1] at this
  exact Fin.ext (by simp only at this; omega)

/-- The last cell of the tape is in the last block. -/
theorem bk_last : (bk M w ⟨(enc M w).length + 1, by omega⟩ : ℕ) = w.length + 1 := by
  simp only [bk]
  have := enc_len M w
  have hB := four_le_BB M
  have e : (w.length + 2) * BB M = (w.length + 1) * BB M + BB M := Nat.succ_mul _ _
  apply Nat.div_eq_of_lt_le
  · omega
  · change _ < (w.length + 2) * BB M
    omega

/-- **The checks of the commit pass, moving left, pass exactly for the right guess.** -/
theorem left_iff (h : Fin (w.length + 2)) (hH : ∀ j, (T j).H = decide (bk M w j = h))
    (nh : Pos M w → Bool) :
    ((∀ j : Pos M w, cChk (if hj : (j : ℕ) = 0 then ⟨true, false, false, false, false⟩ else
        ⟨true, (T (pv M w j (by omega))).H, false, nh (pv M w j (by omega)),
          decide ((xi M w (pv M w j (by omega))).tag = .L)⟩) (xi M w j) (T j) (nh j) = true) ∧
      nh ⟨(enc M w).length + 1, by omega⟩ = false) ↔
      ∀ j, nh j = decide (bk M w j = move h .left) := by
  have hmv : ∀ b : Fin (w.length + 2), (b = move h .left) ↔ (b : ℕ) = h - 1 := by
    intro b; simp only [move, Fin.ext_iff]
  have hLL := (two_le_LL : 2 ≤ LL Γ σ)
  have hW := two_le_WW M
  constructor
  · rintro ⟨hc, hlast⟩
    -- inside a block, the guess does not change
    have hin : ∀ (j : Pos M w) (hp : 0 < (j : ℕ)), ¬ (sg M w j = 0 ∧ of M w j = 0) →
        nh j = nh (pv M w j hp) := by
      intro j hp hb
      have := hc j
      have hj : (j : ℕ) ≠ 0 := by omega
      have hb' : decide (sg M w j = 0 ∧ of M w j = 0) = false := by simpa using hb
      simp only [hj, ↓reduceDIte, cChk_eq, xi_bStart, hb', Bool.false_eq_true,
        ↓reduceIte] at this
      simpa using this
    have hcst := const_blk M w nh hin
    -- the value on block `b`
    have hval : ∀ b : Fin (w.length + 2), nh (bs M w b) = decide ((b : ℕ) = h - 1) := by
      intro b
      by_cases hb : (b : ℕ) + 1 < w.length + 2
      · -- the check at the first cell of block `b + 1`
        have hc1 : bk M w (bs M w ⟨b + 1, hb⟩) = ⟨b + 1, hb⟩ ∧ sg M w (bs M w ⟨b + 1, hb⟩) = 0 ∧
            of M w (bs M w ⟨b + 1, hb⟩) = 0 := at3_coords M w ⟨(b : ℕ) + 1, hb⟩ 0 0 _ _
        have hp : 0 < ((bs M w ⟨b + 1, hb⟩ : Pos M w) : ℕ) := by
          have := coord M w (bs M w ⟨b + 1, hb⟩)
          rw [hc1.1, hc1.2.1, hc1.2.2] at this
          rw [this]
          have := four_le_BB M
          simp only
          nlinarith
        have := hc (bs M w ⟨b + 1, hb⟩)
        have hpb := pv_bs M w b hb hp
        have hj : ((bs M w ⟨b + 1, hb⟩ : Pos M w) : ℕ) ≠ 0 := by omega
        simp only [hj, ↓reduceDIte, cChk_eq, xi_bStart, hc1.2.1, hc1.2.2, and_self, decide_true,
          ↓reduceIte, xi_tag, hc1.1, hH, hpb] at this
        have hnL : ¬ tagOf (⟨(b : ℕ) + 1, hb⟩ : Fin (w.length + 2)) = .L := by
          rw [BlockSim.tagOf_L]; simp
        simp only [hnL, decide_false, Bool.false_or, beq_iff_eq] at this
        rw [hcst (pv M w (bs M w ⟨b + 1, hb⟩) hp), hpb] at this
        rw [this]
        have hbL : tagOf b = .L ↔ (b : ℕ) = 0 := BlockSim.tagOf_L
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hbL, Fin.ext_iff]
        omega
      · -- the last block: its last cell is the last cell of the tape
        have hbl : (b : ℕ) = w.length + 1 := by omega
        have hl : bk M w ⟨(enc M w).length + 1, by omega⟩ = b :=
          Fin.ext (by rw [bk_last, hbl])
        rw [← hl, ← hcst, hlast]
        symm
        apply decide_eq_false
        have := h.isLt
        rw [hl]
        omega
    intro j
    rw [hcst j, hval]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact (hmv _).symm)
  · intro hn
    have hcst : ∀ (j : Pos M w) (hp : 0 < (j : ℕ)), ¬ (sg M w j = 0 ∧ of M w j = 0) →
        nh j = nh (pv M w j hp) := by
      intro j hp hb
      rw [hn, hn, bk_pv M w j hp hb]
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : (j : ℕ) = 0
      · have h0 := coords_zero M w j hj
        have hL : tagOf (bk M w j) = .L := (tag_L M w j).mpr (by rw [h0.1]; rfl)
        simp only [hj, ↓reduceDIte, cChk_eq, xi_bStart, xi_tag, h0.2.1, h0.2.2, and_self,
          decide_true, ↓reduceIte, hL, Bool.true_or]
      · by_cases hb : sg M w j = 0 ∧ of M w j = 0
        · have hp : 0 < (j : ℕ) := by omega
          have hpb := (pv_blk M w j hp hb.2 hb.1).1
          simp only [hj, ↓reduceDIte, cChk_eq, xi_bStart, decide_eq_true hb, ↓reduceIte, xi_tag,
            hn, hH, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, tag_L, hmv,
            Fin.ext_iff]
          by_cases h1 : (bk M w j : ℕ) = 0
          · exact Or.inl h1
          · right
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
            omega
        · have hb' : decide (sg M w j = 0 ∧ of M w j = 0) = false := by simpa using hb
          simp only [hj, ↓reduceDIte, cChk_eq, xi_bStart, hb', Bool.false_eq_true, ↓reduceIte,
            beq_iff_eq]
          exact hcst j (by omega) hb
    · rw [hn]
      apply decide_eq_false
      rw [hmv]
      have hl := bk_last M w
      have := h.isLt
      omega

/-! ## The commit pass -/

/-- **When the commit pass succeeds.** -/
theorem commit_res (h : Fin (w.length + 2)) (hH : ∀ j, (T j).H = decide (bk M w j = h))
    (c' : Ctl) :
    UP.result (enc M w) (.commit d) ch T g = some c' ↔
      c' = .main ∧ (d = .left → ∀ j, (g j).1 = decide (bk M w j = move h .left)) := by
  unfold Prog.result
  rw [show UP.fin (.commit d) ch (UP.stAt (enc M w) (.commit d) ch T g ((enc M w).length + 2)) =
    cFin d (UP.stAt (enc M w) (.commit d) ch T g ((enc M w).length + 2)).2.2.1 from rfl]
  have hok := Prog.stAt_and_prev (P := UP) (w := enc M w) (c := .commit d) (ch := ch) (T := T)
    (g := g) (fun s => s.2.2.1.ok) (fun s => (s.2.2.1.pNH, s.2.2.1.pH, s.2.2.1.pTL))
    (fun x t b => (b.1, t.H, decide ((rd x).tag = .L)))
    (fun p x t b => decide (d ≠ .left) || cChk ⟨true, p.2.1, false, p.1, p.2.2⟩ (rd x) t b.1)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) _ le_rfl
  have hlast := Prog.stAt_last (P := UP) (w := enc M w) (c := .commit d) (ch := ch) (T := T)
    (g := g) (fun s => s.2.2.1.pNH) (fun _ _ b => b.1) (fun _ _ _ _ => rfl)
    ((enc M w).length + 1) (by omega)
  unfold cFin
  rw [hok, hlast]
  have hi : (UP.init (Ctl.commit d) ch).2.2.1.ok = true := rfl
  simp only [hi, Bool.true_and]
  by_cases hd : d = .left
  · subst hd
    have key := left_iff M w T h hH (fun j => (g j).1)
    have e : (∀ j : Pos M w, (j : ℕ) < (enc M w).length + 2 →
        (decide (Dir.left ≠ Dir.left) || cChk ⟨true, (Prog.prevVal (T := T) (g := g)
          ((UP.init (Ctl.commit Dir.left) ch).2.2.1.pNH,
            (UP.init (Ctl.commit Dir.left) ch).2.2.1.pH,
            (UP.init (Ctl.commit Dir.left) ch).2.2.1.pTL)
          (fun x t b => (b.1, t.H, decide ((rd x).tag = .L))) j).2.1, false,
          (Prog.prevVal (T := T) (g := g)
          ((UP.init (Ctl.commit Dir.left) ch).2.2.1.pNH,
            (UP.init (Ctl.commit Dir.left) ch).2.2.1.pH,
            (UP.init (Ctl.commit Dir.left) ch).2.2.1.pTL)
          (fun x t b => (b.1, t.H, decide ((rd x).tag = .L))) j).1,
          (Prog.prevVal (T := T) (g := g)
          ((UP.init (Ctl.commit Dir.left) ch).2.2.1.pNH,
            (UP.init (Ctl.commit Dir.left) ch).2.2.1.pH,
            (UP.init (Ctl.commit Dir.left) ch).2.2.1.pTL)
          (fun x t b => (b.1, t.H, decide ((rd x).tag = .L))) j).2.2⟩
          (rd (inputAt (enc M w) j)) (T j) (g j).1) = true) ↔
        ∀ j : Pos M w, cChk (if hj : (j : ℕ) = 0 then ⟨true, false, false, false, false⟩ else
          ⟨true, (T (pv M w j (by omega))).H, false, (g (pv M w j (by omega))).1,
            decide ((xi M w (pv M w j (by omega))).tag = .L)⟩) (xi M w j) (T j) (g j).1 = true := by
      refine ⟨fun H j => ?_, fun H j _ => ?_⟩
      · have := H j j.isLt
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or] at this
        unfold Prog.prevVal at this
        split_ifs at this ⊢ with hj <;> exact this
      · have := H j
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or]
        unfold Prog.prevVal
        split_ifs at this ⊢ with hj <;> exact this
    rw [← key]
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or]
    constructor
    · intro hc
      split_ifs at hc with hc'
      refine ⟨(Option.some.inj hc).symm, fun _ => ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
      exact ⟨e.mp hc'.1, by simpa using hc'.2⟩
    · rintro ⟨rfl, h2⟩
      obtain ⟨h3, h4⟩ := h2 trivial
      split_ifs with hc'
      · rfl
      · exfalso
        apply hc'
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨e.mpr h3, by simpa using h4⟩
  · have : decide (d ≠ .left) = true := decide_eq_true hd
    simp only [this, Bool.true_or, implies_true, decide_true, Bool.and_self, ↓reduceIte,
      Option.some.injEq, hd, false_implies, and_true]
    exact eq_comm

/-- **What the commit pass writes, when it succeeds.** -/
theorem commit_out (h : Fin (w.length + 2)) (hH : ∀ j, (T j).H = decide (bk M w j = h))
    (hres : UP.result (enc M w) (.commit d) ch T g = some .main) (j : Pos M w) :
    UP.out (enc M w) (.commit d) ch T g j =
      ⟨(T j).nST, if (T j).H then (T j).nSY else (T j).SY, decide (bk M w j = move h d),
        false, false, false, false, false, false⟩ := by
  change (cStep d _ (xi M w j) (T j) (g j).1).2 = _
  simp only [cStep, Cell.mk.injEq, true_and, and_true]
  cases d with
  | stay => simp only [newH, hH]; rfl
  | right => exact newH_right M w T g ch h hH j
  | left => exact ((commit_res M w .left T g ch h hH .main).mp hres).2 rfl j

end Automata.Universal
