/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.Look

/-!
# The simulation half of the space hierarchy, part 8: the passes that start a copy

* `src_eff`: `iSrc` marks the symbol of an endmarker or of a letter in its header segment. For a
  letter the pass counts the `em` segments (`cnt_inv`) to find the one of the letter.
* `stS_eff`: `stS` marks the start state.
-/

namespace Automata.Space.QuadSim

open Automata.LBA (Dir DLBA)
open Automata.Space.BlockProg

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] {ι : Lt → α} {M : DLBA α Γ σ}

/-- The header segment of a source. -/
noncomputable def srcSeg : Src → ℕ
  | .lm => 2
  | .rm => 3
  | .em b => 4 + allLt.idxOf b

variable (ι M) in
/-- The tape symbol of a source. -/
def srcG : Src → Γ
  | .lm => M.lmark
  | .rm => M.rmark
  | .em b => M.embed (ι b)

theorem idx_lt (b : Lt) : allLt.idxOf b < Fintype.card Lt := by
  rw [← allLt_length]; exact List.idxOf_lt_length_of_mem (mem_allLt b)

theorem div_col {s o P : ℕ} (ho : o < P) : (s * P + o) / P = s := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ho, zero_add]

section Src

variable (hι : Function.Injective ι)
include hι

/-- **The counter of `em` segments**: before column `c` it has counted the `em` segments that
start before `c - 1`. -/
theorem cnt_inv (src : Src) (b : ℕ → Cw) :
    ∀ c ≤ (code ι M).length + 1, ((sc1 (srcD ι src) ts0 (zN (code ι M)) b c).cnt : ℕ) =
      min ((c - 2) / PP Γ σ - 3) (Fintype.card Lt) := by
  have hP := two_le_PP Γ σ
  have heB := eB_eq
  intro c
  induction c with
  | zero =>
    intro _
    change ((0 : Fin (Fintype.card Lt + 1)) : ℕ) = _
    rw [Fin.val_zero]; simp only [Nat.zero_sub, Nat.zero_div, Nat.zero_min]
  | succ c ih =>
    intro hc
    have ih := ih (by omega)
    rcases col_cases (ι := ι) (M := M) c (by omega) with rfl | h | ⟨s, o, hs, ho, rfl⟩
    · change ((srcD ι src ts0 (zN (code ι M) 0) (b 0)).1.cnt : ℕ) = _
      rw [zN_zero]
      change ((0 : Fin (Fintype.card Lt + 1)) : ℕ) = _
      rw [Fin.val_zero]
      simp only [show (0 : ℕ) + 1 - 2 = 0 from rfl, Nat.zero_div, Nat.zero_min]
    · omega
    · change ((srcD ι src _ (zN (code ι M) (1 + s * PP Γ σ + o)) _).1.cnt : ℕ) = _
      rw [zN_mid ι M hs ho]
      simp only [srcD, dl_sym hι, cntAt, ltAt]
      have h1 : (1 + s * PP Γ σ + o + 1 - 2) / PP Γ σ = s := by
        rw [show 1 + s * PP Γ σ + o + 1 - 2 = s * PP Γ σ + o by omega, div_col ho]
      rw [h1]
      by_cases hem : (sgI ι M s).k = .em ∧ o = 0
      · obtain ⟨hk, rfl⟩ := hem
        have hs4 := (k_em hs).1 hk
        have h0 : (1 + s * PP Γ σ + 0 - 2) / PP Γ σ = s - 1 := by
          rw [show 1 + s * PP Γ σ + 0 - 2 = (s - 1) * PP Γ σ + (PP Γ σ - 1) by
            rw [Nat.sub_mul, Nat.one_mul]
            have : PP Γ σ ≤ s * PP Γ σ := Nat.le_mul_of_pos_left _ (by omega)
            omega, div_col (by omega)]
        rw [h0] at ih
        have hlt : ((sc1 (srcD ι src) ts0 (zN (code ι M)) b (1 + s * PP Γ σ + 0)).cnt : ℕ) + 1 <
            Fintype.card Lt + 1 := by rw [ih]; omega
        simp only [hk, decide_true, and_self, ↓reduceIte, hlt, ↓reduceDIte]
        rw [ih]; omega
      · have hn : ¬ ((sgI ι M s).k = .em ∧ decide (o = 0) = true) := by
          simpa using hem
        simp only [hn, ↓reduceIte]
        rw [ih]
        by_cases ho0 : o = 0
        · subst ho0
          have hk : (sgI ι M s).k ≠ .em := fun h => hem ⟨h, rfl⟩
          have hs' : s < 4 ∨ eB ≤ s := by
            by_contra h; exact hk ((k_em hs).2 (by omega))
          rcases Nat.eq_zero_or_pos s with rfl | hs1
          · simp
          · have h0 : (1 + s * PP Γ σ + 0 - 2) / PP Γ σ = s - 1 := by
              rw [show 1 + s * PP Γ σ + 0 - 2 = (s - 1) * PP Γ σ + (PP Γ σ - 1) by
                rw [Nat.sub_mul, Nat.one_mul]
                have : PP Γ σ ≤ s * PP Γ σ := Nat.le_mul_of_pos_left _ hs1
                omega, div_col (by omega)]
            rw [h0]; omega
        · rw [show 1 + s * PP Γ σ + o - 2 = s * PP Γ σ + (o - 1) by omega, div_col (by omega)]

/-- **`iSrc`**: the mark of the source symbol, in the source segment, and the first cells. -/
theorem src_eff (src : Src) (b : ℕ → Cw) (c : ℕ) (hc : c < (code ι M).length + 2) :
    mix (o1 (srcD ι src) ts0 (zN (code ι M)) b) b ((code ι M).length + 2) c =
      { b c with
        sr := decide (c = 1 + srcSeg src * PP Γ σ + cG σ (srcG ι M src))
        bb := per ι M 0 c } := by
  have hP := two_le_PP Γ σ
  have heB := eB_eq
  have h4 := nS_ge (ι := ι) (M := M)
  have hss : srcSeg src < nS ι M := by
    rw [nS_eq]
    cases src with
    | em b => have := idx_lt b; simp only [srcSeg]; omega
    | _ => simp only [srcSeg]; omega
  have hsrc : srcSeg src < nS ι M := hss
  have hcG : cG σ (srcG ι M src) < PP Γ σ := by have := cG_lt σ (srcG ι M src); omega
  rw [mix_at hc]
  change (srcD ι src _ (zN (code ι M) c) (b c)).2 = _
  have hcl := col_lt (ι := ι) (M := M) hsrc hcG
  rcases col_cases c hc with rfl | rfl | ⟨s, o, hs, ho, rfl⟩
  · rw [zN_zero, per_zero, decide_eq_false (by omega)]; rfl
  · rw [zN_end, per_end, decide_eq_false (by omega)]; rfl
  · rw [zN_mid ι M hs ho, per_mid ι M hs ho]
    simp only [srcD, dl_sym hι]
    have hmk : srcMk src (sc1 (srcD ι src) ts0 (zN (code ι M)) b (1 + s * PP Γ σ + o))
        (ltAt (PP Γ σ) (sgI ι M s) o) =
          decide (1 + s * PP Γ σ + o = 1 + srcSeg src * PP Γ σ + cG σ (srcG ι M src)) := by
      apply Bool.eq_iff_iff.2
      rw [decide_eq_true_eq]
      constructor
      · intro h
        cases src with
        | lm =>
          simp only [srcMk, ltAt, Bool.and_eq_true] at h
          have := (k_lm hs).1 (of_decide_eq_true h.1)
          subst this
          rw [sgI_lm] at h
          simp only [seg1, decide_eq_true_eq] at h
          rw [h.2]; rfl
        | rm =>
          simp only [srcMk, ltAt, Bool.and_eq_true] at h
          have := (k_rm hs).1 (of_decide_eq_true h.1)
          subst this
          rw [sgI_rm] at h
          simp only [seg1, decide_eq_true_eq] at h
          rw [h.2]; rfl
        | em b0 =>
          simp only [srcMk, ltAt, Bool.and_eq_true] at h
          obtain ⟨⟨hk, hm⟩, hcn⟩ := h
          have hs4 := (k_em hs).1 (of_decide_eq_true hk)
          have hcl' := col_lt (ι := ι) (M := M) hs ho
          have hci := cnt_inv (M := M) hι (.em b0) b (1 + s * PP Γ σ + o + 1) (by omega)
          change ((srcD ι _ _ (zN (code ι M) (1 + s * PP Γ σ + o)) _).1.cnt : ℕ) = _ at hci
          rw [zN_mid ι M hs ho] at hci
          simp only [srcD, dl_sym hι] at hci
          rw [show 1 + s * PP Γ σ + o + 1 - 2 = s * PP Γ σ + o by omega, div_col ho] at hci
          simp only [ltAt] at hci
          have hcn := of_decide_eq_true hcn
          rw [hci] at hcn
          have hsi : s = 4 + allLt.idxOf b0 := by have := idx_lt b0; omega
          have hx := sgI_em (ι := ι) (M := M) (s - 4) (by omega)
          rw [show 4 + (s - 4) = s by omega] at hx
          rw [hx] at hm
          simp only [seg1, decide_eq_true_eq] at hm
          have hb : allLt[s - 4]'(by rw [allLt_length]; omega) = b0 := by
            simp only [show s - 4 = allLt.idxOf b0 by omega, List.getElem_idxOf]
          rw [hb] at hm
          simp only [srcSeg, srcG]
          rw [hm, hsi]
      · intro h
        obtain ⟨rfl, rfl⟩ := col_inj ho hcG h
        cases src with
        | lm =>
          simp only [srcMk, ltAt, srcSeg, srcG, sgI_lm, seg1]
          simp
        | rm =>
          simp only [srcMk, ltAt, srcSeg, srcG, sgI_rm, seg1]
          simp
        | em b0 =>
          have hi := idx_lt b0
          have hci := cnt_inv (M := M) hι (.em b0) b
            (1 + srcSeg (.em b0) * PP Γ σ + cG σ (srcG ι M (.em b0)) + 1) (by omega)
          change ((srcD ι _ _ (zN (code ι M) (1 + srcSeg (.em b0) * PP Γ σ +
            cG σ (srcG ι M (.em b0)))) _).1.cnt : ℕ) = _ at hci
          rw [zN_mid ι M hs hcG] at hci
          simp only [srcD, dl_sym hι] at hci
          rw [show 1 + srcSeg (.em b0) * PP Γ σ + cG σ (srcG ι M (.em b0)) + 1 - 2 =
            srcSeg (.em b0) * PP Γ σ + cG σ (srcG ι M (.em b0)) by omega, div_col hcG] at hci
          simp only [srcMk, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simp only [ltAt]; exact (k_em hs).2 (by simp only [srcSeg]; omega)
          · have hx := sgI_em (ι := ι) (M := M) (allLt.idxOf b0) hi
            simp only [srcSeg, ltAt]
            rw [hx]
            simp [seg1, srcG, List.getElem_idxOf]
          · rw [hci]; simp only [srcSeg]; omega
    rw [hmk]
    rfl

/-- **`stS`**: the mark of the start state, and the first cells. -/
theorem stS_eff (b : ℕ → Cw) (c : ℕ) (hc : c < (code ι M).length + 2) :
    mix (o1 (stSD ι) ts0 (zN (code ι M)) b) b ((code ι M).length + 2) c =
      { b c with
        sr := decide (c = 1 + 0 * PP Γ σ + cS Γ M.start)
        bb := per ι M 0 c } := by
  have hP := two_le_PP Γ σ
  have h4 := nS_ge (ι := ι) (M := M)
  have hcS : cS Γ M.start < PP Γ σ := by have := cS_lt Γ M.start; omega
  have hcl := col_lt (ι := ι) (M := M) (s := 0) (by omega) hcS
  rw [mix_at hc]
  change (stSD ι _ (zN (code ι M) c) (b c)).2 = _
  rcases col_cases c hc with rfl | rfl | ⟨s, o, hs, ho, rfl⟩
  · rw [zN_zero, per_zero, decide_eq_false (by omega)]; rfl
  · rw [zN_end, per_end, decide_eq_false (by omega)]; rfl
  · rw [zN_mid ι M hs ho, per_mid ι M hs ho]
    simp only [stSD, dl_sym hι]
    have hmk : (decide ((ltAt (PP Γ σ) (sgI ι M s) o).k = .st) &&
        (ltAt (PP Γ σ) (sgI ι M s) o).m1) =
          decide (1 + s * PP Γ σ + o = 1 + 0 * PP Γ σ + cS Γ M.start) := by
      apply Bool.eq_iff_iff.2
      simp only [Bool.and_eq_true, decide_eq_true_eq, ltAt]
      constructor
      · rintro ⟨hk, hm⟩
        have := (k_st hs).1 (of_decide_eq_true hk)
        subst this
        rw [sgI_st] at hm
        simp only [seg1, decide_eq_true_eq] at hm
        rw [hm]
      · intro h
        obtain ⟨rfl, rfl⟩ := col_inj ho hcS h
        rw [sgI_st]
        simp [seg1]
    rw [hmk]
    rfl

end Src

end Automata.Space.QuadSim
