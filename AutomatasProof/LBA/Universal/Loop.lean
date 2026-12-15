/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Universal.Commit

/-!
# The universal LBA, part 6: the shift loop compares offsets

After `t` shift passes, a scratch track `X` has become `sh t X`: a marker at offset `o` has
moved to offset `o + t` of the same segment, and has fallen off if `o + t ≥ LL`
(`loop_step`). The pass number `t` sees a marker on a last cell iff some marker had offset
`LL - 1 - t`, and a marker elsewhere iff some marker had a smaller offset. So:

* `eqoff_of_nofail`: if no pass ever sees both, all markers of `X` have the same offset;
* `arr_of_eqoff`: if all markers have offset `o`, the passes see markers on last cells
  exactly at `t = LL - 1 - o`, and elsewhere exactly before.
-/

namespace Automata.Universal

open Automata.LBA Automata.Space Automata.Space.PassRun
open Automata.LBA.DetCompl (Tag tagOf)

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] (M : NLBA α Γ σ) (w : List α)

/-! ## Moving inside a segment -/

theorem of_le (j : Pos M w) : of M w j ≤ (j : ℕ) := Nat.mod_le _ _

/-- `t` cells back, inside the segment. -/
def bw (t : ℕ) (j : Pos M w) (h : t ≤ of M w j) : Pos M w :=
  ⟨j - t, by have := of_le M w j; omega⟩

theorem bw_coords (t : ℕ) (j : Pos M w) (h : t ≤ of M w j) :
    bk M w (bw M w t j h) = bk M w j ∧ sg M w (bw M w t j h) = sg M w j ∧
      of M w (bw M w t j h) = of M w j - t := by
  have hc := coord M w j
  have ho := of_lt M w j
  have e : bw M w t j h = at3 M w (bk M w j) (sg M w j) (of M w j - t) (sg_lt M w j)
      (by omega) := Fin.ext (by simp only [bw, at3]; omega)
  rw [e]
  exact at3_coords M w _ _ _ _ _

/-- `t` cells forward, inside the segment. -/
noncomputable def fw (t : ℕ) (j : Pos M w) (h : of M w j + t < LL Γ σ) : Pos M w :=
  at3 M w (bk M w j) (sg M w j) (of M w j + t) (sg_lt M w j) h

theorem fw_coords (t : ℕ) (j : Pos M w) (h : of M w j + t < LL Γ σ) :
    bk M w (fw M w t j h) = bk M w j ∧ sg M w (fw M w t j h) = sg M w j ∧
      of M w (fw M w t j h) = of M w j + t := at3_coords M w _ _ _ _ _

theorem fw_val (t : ℕ) (j : Pos M w) (h : of M w j + t < LL Γ σ) :
    (fw M w t j h : ℕ) = j + t := by
  have hc := coord M w j
  simp only [fw, at3]
  omega

theorem bw_fw (t : ℕ) (j : Pos M w) (h : of M w j + t < LL Γ σ) :
    bw M w t (fw M w t j h) (by rw [(fw_coords M w t j h).2.2]; omega) = j :=
  Fin.ext (by simp only [bw]; rw [fw_val]; omega)

/-! ## Shifted tracks -/

/-- A scratch track after `t` shifts. -/
noncomputable def sh (t : ℕ) (X : Pos M w → Bool) (j : Pos M w) : Bool :=
  if h : t ≤ of M w j then X (bw M w t j h) else false

/-- The loop tape after `t` shifts of the tape `T0` written by the guess pass. -/
noncomputable def LT (T0 : Pos M w → Cell) (t : ℕ) (j : Pos M w) : Cell :=
  ⟨(T0 j).ST, (T0 j).SY, (T0 j).H, (T0 j).nST, (T0 j).nSY, sh M w t (fun i => (T0 i).X1) j,
    sh M w t (fun i => (T0 i).X2) j, sh M w t (fun i => (T0 i).X3) j,
    sh M w t (fun i => (T0 i).X4) j⟩

theorem LT_zero (T0 : Pos M w → Cell) : LT M w T0 0 = T0 := by
  funext j
  have : ∀ X : Pos M w → Bool, sh M w 0 X j = X j := by
    intro X
    simp only [sh, Nat.zero_le, dite_true]
    congr 1
  simp only [LT, this]

theorem shf_sh (t : ℕ) (X : Pos M w → Bool) : shf M w (sh M w t X) = sh M w (t + 1) X := by
  funext j
  have hL := (two_le_LL : 2 ≤ LL Γ σ)
  unfold shf
  split_ifs with hp
  · by_cases h0 : of M w j = 0
    · -- the previous cell is a last cell: nothing comes in
      have hl : of M w (pv M w j hp) = LL Γ σ - 1 := by
        by_cases hs : sg M w j = 0
        · exact (pv_blk M w j hp h0 hs).2.2
        · exact (pv_seg M w j hp h0 hs).2.2
      have : (xi M w (pv M w j hp)).last = true := by
        rw [xi_last, hl]; simp; omega
      simp only [this, Bool.not_true, Bool.and_false, sh, h0]
      simp
    · obtain ⟨-, -, h3⟩ := pv_in M w j hp h0
      have : (xi M w (pv M w j hp)).last = false := by
        rw [xi_last, h3]; have := of_lt M w j; simp; omega
      simp only [this, Bool.not_false, Bool.and_true, sh, h3]
      by_cases ht : t + 1 ≤ of M w j
      · have h1 : t ≤ of M w j - 1 := by omega
        simp only [h1, ht, ↓reduceDIte]
        congr 1
        apply Fin.ext
        simp only [bw, pv]
        omega
      · have h1 : ¬ t ≤ of M w j - 1 := by omega
        simp only [h1, ht, ↓reduceDIte]
  · have hj : (j : ℕ) = 0 := by omega
    have := (coords_zero M w j hj).2.2
    simp [sh, this]

/-- **One shift pass.** -/
theorem loop_step (d : Dir) (T0 : Pos M w → Cell) (t : ℕ) (ch : Option Dir)
    (g : Pos M w → Bool × Bool × Bool) :
    UP.out (enc M w) (.loop d) ch (LT M w T0 t) g = LT M w T0 (t + 1) := by
  funext j
  rw [out_l]
  simp only [LT, ← shf_sh]

theorem loop_macro (d : Dir) (T0 : Pos M w → Cell) (t : ℕ) (b : Ctl × (Pos M w → Cell)) :
    UP.Macro (enc M w) (.loop d, LT M w T0 t) b ↔
      lFin d (lsum M w (LT M w T0 t)) = some b.1 ∧ b.2 = LT M w T0 (t + 1) := by
  constructor
  · rintro ⟨ch, g, h1, h2⟩
    rw [result_l] at h1
    rw [loop_step] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨none, fun _ => (false, false, false), ?_, ?_⟩
    · rw [result_l]; exact h1
    · rw [loop_step]; exact h2

/-! ## Arrivals -/

/-- Pass `t` sees a marker on a last cell. -/
def aLs (t : ℕ) (X : Pos M w → Bool) : Prop :=
  ∃ j, sh M w t X j = true ∧ of M w j + 1 = LL Γ σ

/-- Pass `t` sees a marker on another cell. -/
def aNs (t : ℕ) (X : Pos M w → Bool) : Prop :=
  ∃ j, sh M w t X j = true ∧ of M w j + 1 < LL Γ σ

theorem sh_true {t : ℕ} {X : Pos M w → Bool} {j : Pos M w} (h : sh M w t X j = true) :
    ∃ hj : t ≤ of M w j, X (bw M w t j hj) = true := by
  unfold sh at h
  split_ifs at h with hj
  exact ⟨hj, h⟩

theorem sh_fw (t : ℕ) (X : Pos M w → Bool) (j : Pos M w) (h : of M w j + t < LL Γ σ) :
    sh M w t X (fw M w t j h) = X j := by
  have hc := fw_coords M w t j h
  unfold sh
  have h1 : t ≤ of M w (fw M w t j h) := by omega
  simp only [h1, ↓reduceDIte]
  congr 1
  exact bw_fw M w t j h

/-- **If no pass sees markers on a last cell and elsewhere, the offsets agree.** -/
theorem eqoff_of_nofail (X : Pos M w → Bool) (H : ∀ t, ¬ (aLs M w t X ∧ aNs M w t X)) :
    ∀ j j', X j = true → X j' = true → of M w j = of M w j' := by
  have key : ∀ j j', X j = true → X j' = true → of M w j < of M w j' → False := by
    intro j j' hj hj' hlt
    have h1 := of_lt M w j'
    apply H (LL Γ σ - 1 - of M w j')
    refine ⟨⟨fw M w (LL Γ σ - 1 - of M w j') j' (by omega), by rw [sh_fw]; exact hj', ?_⟩,
      ⟨fw M w (LL Γ σ - 1 - of M w j') j (by omega), by rw [sh_fw]; exact hj, ?_⟩⟩
    · rw [(fw_coords M w _ _ _).2.2]; omega
    · rw [(fw_coords M w _ _ _).2.2]; omega
  intro j j' hj hj'
  rcases Nat.lt_trichotomy (of M w j) (of M w j') with h | h | h
  · exact (key j j' hj hj' h).elim
  · exact h
  · exact (key j' j hj' hj h).elim

/-- **If all markers have offset `o`, the passes see them as expected.** -/
theorem arr_of_eqoff (X : Pos M w → Bool) (o : ℕ) (H : ∀ j, X j = true → of M w j = o)
    (t : ℕ) :
    (aLs M w t X ↔ (∃ j, X j = true) ∧ o + t + 1 = LL Γ σ) ∧
      (aNs M w t X ↔ (∃ j, X j = true) ∧ o + t + 1 < LL Γ σ) := by
  have back : ∀ j, sh M w t X j = true → (∃ i, X i = true) ∧ of M w j = o + t := by
    intro j h
    obtain ⟨hj, hx⟩ := sh_true M w h
    have := H _ hx
    rw [(bw_coords M w t j hj).2.2] at this
    exact ⟨⟨_, hx⟩, by omega⟩
  have forth : ∀ i, X i = true → o + t < LL Γ σ → ∃ j, sh M w t X j = true ∧
      of M w j = o + t := by
    intro i hi ht
    have ho := H i hi
    refine ⟨fw M w t i (by omega), by rw [sh_fw]; exact hi, ?_⟩
    rw [(fw_coords M w _ _ _).2.2, ho]
  constructor
  · constructor
    · rintro ⟨j, hj, hl⟩
      obtain ⟨hx, ho⟩ := back j hj
      exact ⟨hx, by omega⟩
    · rintro ⟨⟨i, hi⟩, ht⟩
      obtain ⟨j, hj, ho⟩ := forth i hi (by omega)
      exact ⟨j, hj, by omega⟩
  · constructor
    · rintro ⟨j, hj, hl⟩
      obtain ⟨hx, ho⟩ := back j hj
      exact ⟨hx, by omega⟩
    · rintro ⟨⟨i, hi⟩, ht⟩
      obtain ⟨j, hj, ho⟩ := forth i hi (by omega)
      exact ⟨j, hj, by omega⟩

/-- No marker survives `LL` shifts. -/
theorem sh_LL (X : Pos M w → Bool) (t : ℕ) (ht : LL Γ σ ≤ t) (j : Pos M w) :
    sh M w t X j = false := by
  have := of_lt M w j
  unfold sh
  have h1 : ¬ t ≤ of M w j := by omega
  simp only [h1, ↓reduceDIte]

end Automata.Universal
