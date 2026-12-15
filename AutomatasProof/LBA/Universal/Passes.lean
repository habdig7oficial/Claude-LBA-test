/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Universal.Coord

/-!
# The universal LBA, part 4: the guess pass and the shift pass in closed form

* `out_g`, `result_g`: the guess pass writes the guesses and the scratch tracks; the
  selection flag in effect at a cell is the guess made on the first cell of its segment
  (`selE`). The pass succeeds iff every cell passes the one-cell check `gChk`.
* `out_l`, `result_l`: the shift pass moves every scratch track one cell to the right (a
  marker on a last cell falls off), and decides with `lFin` from the "or"s and "and"s of
  the tape (`lsum`).
-/

namespace Automata.Universal

open Automata.LBA Automata.Space Automata.Space.PassRun
open Automata.LBA.DetCompl (Tag tagOf)

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] (M : NLBA α Γ σ) (w : List α)

/-! ## The previous cell -/

/-- The previous cell. -/
def pv (j : Pos M w) (hp : 0 < (j : ℕ)) : Pos M w := ⟨j - 1, by omega⟩

theorem xi_first (j : Pos M w) : (xi M w j).first = decide (of M w j = 0) := by
  rw [xi_eq, info_first]

theorem xi_last (j : Pos M w) : (xi M w j).last = decide (of M w j + 1 = LL Γ σ) := by
  rw [xi_eq, info_last]

theorem xi_tag (j : Pos M w) : (xi M w j).tag = tagOf (bk M w j) := by
  rw [xi_eq, info_tag]

theorem xi_cfg (j : Pos M w) : (xi M w j).kind = .cfg ↔ sg M w j = 0 := by
  rw [xi_eq, info_cfg_iff]

theorem pos_of_of {j : Pos M w} (h0 : of M w j ≠ 0) : 0 < (j : ℕ) := by
  unfold of at h0
  rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
  · rw [h] at h0; simp at h0
  · exact h

/-- Inside a segment. -/
theorem pv_in (j : Pos M w) (hp : 0 < (j : ℕ)) (h0 : of M w j ≠ 0) :
    bk M w (pv M w j hp) = bk M w j ∧ sg M w (pv M w j hp) = sg M w j ∧
      of M w (pv M w j hp) = of M w j - 1 := by
  have hc := coord M w j
  have ho := of_lt M w j
  have e : pv M w j hp = at3 M w (bk M w j) (sg M w j) (of M w j - 1) (sg_lt M w j)
      (by omega) := Fin.ext (by simp only [pv, at3]; omega)
  rw [e]
  exact at3_coords M w _ _ _ _ _

/-- At the first cell of a segment that is not the first of its block. -/
theorem pv_seg (j : Pos M w) (hp : 0 < (j : ℕ)) (h0 : of M w j = 0) (hs : sg M w j ≠ 0) :
    bk M w (pv M w j hp) = bk M w j ∧ sg M w (pv M w j hp) = sg M w j - 1 ∧
      of M w (pv M w j hp) = LL Γ σ - 1 := by
  have hc := coord M w j
  have hL := (two_le_LL : 2 ≤ LL Γ σ)
  have hm : (sg M w j - 1) * LL Γ σ + LL Γ σ = sg M w j * LL Γ σ := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have e : pv M w j hp = at3 M w (bk M w j) (sg M w j - 1) (LL Γ σ - 1)
      (by have := sg_lt M w j; omega) (by omega) := Fin.ext (by simp only [pv, at3]; omega)
  rw [e]
  exact at3_coords M w _ _ _ _ _

/-- At the first cell of a block that is not the first block. -/
theorem pv_blk (j : Pos M w) (hp : 0 < (j : ℕ)) (h0 : of M w j = 0) (hs : sg M w j = 0) :
    (bk M w (pv M w j hp) : ℕ) + 1 = bk M w j ∧ sg M w (pv M w j hp) = WW M - 1 ∧
      of M w (pv M w j hp) = LL Γ σ - 1 := by
  have hc := coord M w j
  have hL := (two_le_LL : 2 ≤ LL Γ σ)
  have hW := two_le_WW M
  rw [h0, hs, zero_mul, add_zero, add_zero] at hc
  have hb : (bk M w j : ℕ) ≠ 0 := by intro h; rw [h, zero_mul] at hc; omega
  have hm : ((bk M w j : ℕ) - 1) * BB M + BB M = bk M w j * BB M := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hm' : (WW M - 1) * LL Γ σ + LL Γ σ = BB M := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]; rfl
  have e : pv M w j hp = at3 M w ⟨bk M w j - 1, by have := (bk M w j).isLt; omega⟩
      (WW M - 1) (LL Γ σ - 1) (by omega) (by omega) :=
    Fin.ext (by simp only [pv, at3]; omega)
  rw [e]
  obtain ⟨h1, h2, h3⟩ := at3_coords M w ⟨bk M w j - 1, by have := (bk M w j).isLt; omega⟩
    (WW M - 1) (LL Γ σ - 1) (by omega) (by omega)
  refine ⟨?_, h2, h3⟩
  rw [h1]; simp only; omega

/-- The cell `0`. -/
theorem coords_zero (j : Pos M w) (hj : (j : ℕ) = 0) :
    bk M w j = 0 ∧ sg M w j = 0 ∧ of M w j = 0 := by
  refine ⟨Fin.ext ?_, ?_, ?_⟩ <;> simp [bk, sg, of, hj]

/-! ## The guess pass -/

variable (d : Dir) (T : Pos M w → Cell) (g : Pos M w → Bool × Bool × Bool)

/-- The first cell of the segment. -/
def sst (j : Pos M w) : Pos M w := ⟨j - of M w j, by omega⟩

/-- The selection flag in effect at a cell. -/
def selE (j : Pos M w) : Bool := (g (sst M w j)).2.2

theorem gsel_all : ∀ (i : ℕ) (hi : i < (enc M w).length + 2),
    gSel (UP.stAt (enc M w) .main (some d) T g i).1 (xi M w ⟨i, hi⟩) (g ⟨i, hi⟩).2.2 =
      selE M w g ⟨i, hi⟩ := by
  intro i
  induction i with
  | zero =>
    intro hi
    have h0 := coords_zero M w ⟨0, hi⟩ rfl
    have : sst M w ⟨0, hi⟩ = ⟨0, hi⟩ := Fin.ext (by simp [sst])
    simp only [gSel, xi_first, h0.2.2, decide_true, ↓reduceIte, selE, this]
  | succ i ih =>
    intro hi
    by_cases h0 : of M w ⟨i + 1, hi⟩ = 0
    · have : sst M w ⟨i + 1, hi⟩ = ⟨i + 1, hi⟩ := Fin.ext (by simp [sst, h0])
      simp only [gSel, xi_first, h0, decide_true, ↓reduceIte, selE, this]
    · have hp : 0 < ((⟨i + 1, hi⟩ : Pos M w) : ℕ) := by simp
      obtain ⟨-, -, h3⟩ := pv_in M w ⟨i + 1, hi⟩ hp h0
      have hs : sst M w ⟨i, by omega⟩ = sst M w ⟨i + 1, hi⟩ := by
        apply Fin.ext
        simp only [sst]
        have : of M w ⟨i, by omega⟩ = of M w ⟨i + 1, hi⟩ - 1 := h3
        rw [this]
        have := of_lt M w ⟨i + 1, hi⟩
        simp only [of] at h0 ⊢
        omega
      have e := ih (by omega)
      simp only [gSel, xi_first, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [Prog.stAt_succ (by omega)]
      change gSel _ _ _ = _
      rw [e, selE, selE, hs]

/-- **The guess pass writes this.** -/
theorem out_g (j : Pos M w) : UP.out (enc M w) .main (some d) T g j =
    ⟨(T j).ST, (T j).SY, (T j).H, (g j).1, (g j).2.1,
      ((T j).ST && (T j).H) || (selE M w g j && (xi M w j).mQ),
      ((T j).SY && (T j).H) || (selE M w g j && (xi M w j).mG),
      (g j).2.1 || (selE M w g j && (xi M w j).mG'),
      (g j).1 || (selE M w g j && (xi M w j).mQ')⟩ := by
  change (gStep d _ (xi M w j) (T j) (g j)).2 = _
  simp only [gStep]
  rw [gsel_all M w d T g j j.isLt]

/-- **The guess pass succeeds iff every cell passes its check.** -/
theorem result_g : UP.result (enc M w) .main (some d) T g =
    if ∀ j, gChk d (xi M w j) (T j) (g j) = true then some (.loop d) else none := by
  have := Prog.stAt_and (P := UP) (w := enc M w) (c := .main) (ch := some d) (T := T) (g := g)
    (fun s => s.1.ok) (fun x t b => gChk d (rd x) t b) (fun _ _ _ _ => rfl) _ le_rfl
  unfold Prog.result
  rw [show UP.fin Ctl.main (some d) (UP.stAt (enc M w) .main (some d) T g
      ((enc M w).length + 2)) = if (UP.stAt (enc M w) .main (some d) T g
      ((enc M w).length + 2)).1.ok then some (.loop d) else none from rfl, this]
  have hi : (UP.init Ctl.main (some d)).1.ok = true := rfl
  simp only [hi, Bool.true_and, decide_eq_true_eq]
  by_cases h : ∀ j : Pos M w, gChk d (xi M w j) (T j) (g j) = true
  · have h' : ∀ j : Pos M w, (j : ℕ) < (enc M w).length + 2 →
        gChk d (rd (inputAt (enc M w) j)) (T j) (g j) = true := fun j _ => h j
    simp only [h, ↓reduceIte, implies_true]
  · have h' : ¬ ∀ j : Pos M w, (j : ℕ) < (enc M w).length + 2 →
        gChk d (rd (inputAt (enc M w) j)) (T j) (g j) = true := fun h' => h fun j => h' j j.isLt
    simp only [h, h', ↓reduceIte]

/-! ## The shift pass -/

/-- The "or"s of a scratch track. -/
noncomputable def grpS (X : Pos M w → Bool) : Grp :=
  ⟨decide (∃ j, X j = true ∧ (xi M w j).last = true),
    decide (∃ j, X j = true ∧ (xi M w j).last = false), false⟩

/-- **What the shift pass decides from.** -/
noncomputable def lsum : LS :=
  ⟨grpS M w fun j => (T j).X1, grpS M w fun j => (T j).X2, grpS M w fun j => (T j).X3,
    grpS M w fun j => (T j).X4,
    decide (∀ j, (xi M w j).kind = .cfg → (xi M w j).last = true → (T j).X4 = true),
    decide (∃ j, (T j).H = true ∧ (xi M w j).kind = .cfg ∧ (xi M w j).last = true ∧
      (T j).X3 = true),
    decide (∃ j, (xi M w j).kind = .ent ∧ (xi M w j).last = true ∧ (T j).X1 = true), false⟩

theorem lFin_congr {s s' : LS} (h1 : s.g1.aL = s'.g1.aL) (h2 : s.g1.aN = s'.g1.aN)
    (h3 : s.g2.aL = s'.g2.aL) (h4 : s.g2.aN = s'.g2.aN) (h5 : s.g3.aL = s'.g3.aL)
    (h6 : s.g3.aN = s'.g3.aN) (h7 : s.g4.aL = s'.g4.aL) (h8 : s.g4.aN = s'.g4.aN)
    (h9 : s.all4 = s'.all4) (h10 : s.hd3 = s'.hd3) (h11 : s.en1 = s'.en1) :
    lFin d s = lFin d s' := by
  unfold lFin
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem ex_full {P : Pos M w → Prop} :
    (∃ j : Pos M w, (j : ℕ) < (enc M w).length + 2 ∧ P j) ↔ ∃ j, P j :=
  ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, j.isLt, h⟩⟩

theorem all_full {P : Pos M w → Prop} :
    (∀ j : Pos M w, (j : ℕ) < (enc M w).length + 2 → P j) ↔ ∀ j, P j :=
  ⟨fun h j => h j j.isLt, fun h j _ => h j⟩

theorem all4_aux (k : Kind) (l x : Bool) :
    ((!(decide (k = .cfg) && l) || x) = true) ↔ (k = .cfg → l = true → x = true) := by
  cases k <;> cases l <;> cases x <;> decide

/-- **The shift pass decides from `lsum`.** -/
theorem result_l (ch : Option Dir) :
    UP.result (enc M w) (.loop d) ch T g = lFin d (lsum M w T) := by
  unfold Prog.result
  rw [show UP.fin (.loop d) ch (UP.stAt (enc M w) (.loop d) ch T g ((enc M w).length + 2)) =
    lFin d (UP.stAt (enc M w) (.loop d) ch T g ((enc M w).length + 2)).2.1 from rfl]
  have hor := fun (π : St → Bool) (F : InSym In → Cell → Bool × Bool × Bool → Bool) hf =>
    Prog.stAt_or (P := UP) (w := enc M w) (c := .loop d) (ch := ch) (T := T) (g := g) π F hf _
      le_rfl
  have hand := fun (π : St → Bool) (F : InSym In → Cell → Bool × Bool × Bool → Bool) hf =>
    Prog.stAt_and (P := UP) (w := enc M w) (c := .loop d) (ch := ch) (T := T) (g := g) π F hf _
      le_rfl
  apply lFin_congr
  · rw [hor (fun s => s.2.1.g1.aL) (fun x t _ => t.X1 && (rd x).last) (fun _ _ _ _ => rfl)]
    simp only [lsum, grpS, Bool.and_eq_true, ex_full]; rfl
  · rw [hor (fun s => s.2.1.g1.aN) (fun x t _ => t.X1 && !(rd x).last) (fun _ _ _ _ => rfl)]
    simp only [lsum, grpS, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      ex_full]; rfl
  · rw [hor (fun s => s.2.1.g2.aL) (fun x t _ => t.X2 && (rd x).last) (fun _ _ _ _ => rfl)]
    simp only [lsum, grpS, Bool.and_eq_true, ex_full]; rfl
  · rw [hor (fun s => s.2.1.g2.aN) (fun x t _ => t.X2 && !(rd x).last) (fun _ _ _ _ => rfl)]
    simp only [lsum, grpS, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      ex_full]; rfl
  · rw [hor (fun s => s.2.1.g3.aL) (fun x t _ => t.X3 && (rd x).last) (fun _ _ _ _ => rfl)]
    simp only [lsum, grpS, Bool.and_eq_true, ex_full]; rfl
  · rw [hor (fun s => s.2.1.g3.aN) (fun x t _ => t.X3 && !(rd x).last) (fun _ _ _ _ => rfl)]
    simp only [lsum, grpS, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      ex_full]; rfl
  · rw [hor (fun s => s.2.1.g4.aL) (fun x t _ => t.X4 && (rd x).last) (fun _ _ _ _ => rfl)]
    simp only [lsum, grpS, Bool.and_eq_true, ex_full]; rfl
  · rw [hor (fun s => s.2.1.g4.aN) (fun x t _ => t.X4 && !(rd x).last) (fun _ _ _ _ => rfl)]
    simp only [lsum, grpS, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      ex_full]; rfl
  · rw [hand (fun s => s.2.1.all4)
      (fun x t _ => !(decide ((rd x).kind = .cfg) && (rd x).last) || t.X4) (fun _ _ _ _ => rfl)]
    rw [show (UP.init (Ctl.loop d) ch).2.1.all4 = true from rfl, Bool.true_and,
      Bool.eq_iff_iff]
    simp only [lsum, decide_eq_true_eq, all_full]
    exact forall_congr' fun j => all4_aux _ _ _
  · rw [hor (fun s => s.2.1.hd3)
      (fun x t _ => t.H && decide ((rd x).kind = .cfg) && (rd x).last && t.X3)
      (fun _ _ _ _ => rfl)]
    rw [show (UP.init (Ctl.loop d) ch).2.1.hd3 = false from rfl, Bool.false_or, Bool.eq_iff_iff]
    simp only [lsum, Bool.and_eq_true, decide_eq_true_eq, ex_full, and_assoc]
  · rw [hor (fun s => s.2.1.en1)
      (fun x t _ => decide ((rd x).kind = .ent) && (rd x).last && t.X1) (fun _ _ _ _ => rfl)]
    rw [show (UP.init (Ctl.loop d) ch).2.1.en1 = false from rfl, Bool.false_or, Bool.eq_iff_iff]
    simp only [lsum, Bool.and_eq_true, decide_eq_true_eq, ex_full, and_assoc]

/-- The shifted track. -/
noncomputable def shf (X : Pos M w → Bool) (j : Pos M w) : Bool :=
  if hp : 0 < (j : ℕ) then X (pv M w j hp) && !(xi M w (pv M w j hp)).last else false

/-- **The shift pass writes this.** -/
theorem out_l (ch : Option Dir) (j : Pos M w) : UP.out (enc M w) (.loop d) ch T g j =
    ⟨(T j).ST, (T j).SY, (T j).H, (T j).nST, (T j).nSY, shf M w (fun i => (T i).X1) j,
      shf M w (fun i => (T i).X2) j, shf M w (fun i => (T i).X3) j,
      shf M w (fun i => (T i).X4) j⟩ := by
  change (lStep _ (xi M w j) (T j)).2 = _
  simp only [lStep, shf]
  by_cases hp : 0 < (j : ℕ)
  · obtain ⟨i, hi⟩ : ∃ i, (j : ℕ) = i + 1 := ⟨j - 1, by omega⟩
    have hi' : i < (enc M w).length + 2 := by omega
    have e : (⟨i, hi'⟩ : Pos M w) = pv M w j hp := Fin.ext (by simp [pv]; omega)
    have hj : j = ⟨i + 1, by omega⟩ := Fin.ext hi
    have hst : UP.stAt (enc M w) (.loop d) ch T g j =
        UP.stAt (enc M w) (.loop d) ch T g (i + 1) := by rw [hi]
    rw [hst, Prog.stAt_succ hi']
    simp only [hp, dite_true, ← e]
    rfl
  · have hj : (j : ℕ) = 0 := by omega
    have hst : UP.stAt (enc M w) (.loop d) ch T g j = s0 := by rw [hj]; rfl
    simp only [hst, hp, dite_false]
    rfl

end Automata.Universal
