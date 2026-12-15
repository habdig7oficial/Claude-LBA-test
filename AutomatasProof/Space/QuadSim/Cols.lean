/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.Prog

/-!
# The simulation half of the space hierarchy, part 4: columns of the code

Column `c` of a frame lines up with cell `c` of the input tape `⊢ x ⊣`, where `x` is the code.
Column `1 + s · P + o` (with `o < P`) holds offset `o` of segment `s` (`lc_eq`). This file
works out which segment is which, and the *periodic* tracks: `per v c` marks offset `v` of
every segment.
-/

namespace Automata.Space.QuadSim

open Automata.LBA (Dir DLBA)
open Automata.Space.BlockProg

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] (ι : Lt → α) (M : DLBA α Γ σ)

/-! ## The letter of a column -/

/-- The default segment. -/
def dSeg : Seg := ⟨.st, fun _ => false, fun _ => false, fun _ => false, fun _ => false, .stay⟩

/-- Segment number `s` of the code. -/
noncomputable def sgI (s : ℕ) : Seg := (segs ι M).getD s dSeg

/-- The number of segments. -/
noncomputable def nS : ℕ := (segs ι M).length

theorem code_len : (code ι M).length = nS ι M * PP Γ σ := by
  rw [code, List.length_map, codeL, word_length, nS]

theorem zN_zero : zN (code ι M) 0 = .lend := by
  simp [zN, inputAt]

theorem zN_end : zN (code ι M) ((code ι M).length + 1) = .rend := by
  simp [zN, inputAt]

/-- **The letter at offset `o` of segment `s`.** -/
theorem zN_mid {s o : ℕ} (hs : s < nS ι M) (ho : o < PP Γ σ) :
    zN (code ι M) (1 + s * PP Γ σ + o) = .sym (ι (ltAt (PP Γ σ) (sgI ι M s) o)) := by
  have hP := two_le_PP Γ σ
  have hlen := code_len ι M
  have hlt : s * PP Γ σ + o < (code ι M).length := by
    rw [hlen]
    have : (s + 1) * PP Γ σ ≤ nS ι M * PP Γ σ := Nat.mul_le_mul_right _ hs
    rw [Nat.succ_mul] at this
    omega
  have hget : (codeL ι M)[s * PP Γ σ + o]? = some (ltAt (PP Γ σ) (sgI ι M s) o) := by
    rw [codeL, word_get _ (by omega)]
    have h1 : (s * PP Γ σ + o) / PP Γ σ = s := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ho, zero_add]
    have h2 : (s * PP Γ σ + o) % PP Γ σ = o := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]
    rw [h1, h2]
    have hs' : s < (segs ι M).length := hs
    simp [List.getElem?_eq_getElem hs', sgI, List.getD_eq_getElem?_getD]
  have hx : (code ι M)[s * PP Γ σ + o]? = some (ι (ltAt (PP Γ σ) (sgI ι M s) o)) := by
    rw [code, List.getElem?_map, hget]; rfl
  rw [List.getElem?_eq_some_iff] at hx
  obtain ⟨hb, hx⟩ := hx
  simp only [zN, show 1 + s * PP Γ σ + o < (code ι M).length + 2 by omega, ↓reduceDIte,
    inputAt]
  simp only [show 1 + s * PP Γ σ + o ≠ 0 by omega, ↓reduceIte,
    show 1 + s * PP Γ σ + o - 1 < (code ι M).length by omega, ↓reduceDIte, List.get_eq_getElem]
  congr 1
  rw [← hx]
  congr 1
  omega

/-- The code letter read at a column. -/
noncomputable def lc (c : ℕ) : Option Lt := dl ι (zN (code ι M) c)

theorem lc_mid (hι : Function.Injective ι) {s o : ℕ} (hs : s < nS ι M) (ho : o < PP Γ σ) :
    lc ι M (1 + s * PP Γ σ + o) = some (ltAt (PP Γ σ) (sgI ι M s) o) := by
  rw [lc, zN_mid ι M hs ho, dl_sym hι]

theorem lc_zero : lc ι M 0 = none := by rw [lc, zN_zero]; rfl

theorem lc_end : lc ι M ((code ι M).length + 1) = none := by rw [lc, zN_end]; rfl

/-- Every column of the code is offset `o` of some segment `s`. -/
theorem col_split {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ (code ι M).length) :
    ∃ s o, s < nS ι M ∧ o < PP Γ σ ∧ c = 1 + s * PP Γ σ + o := by
  have hP := two_le_PP Γ σ
  refine ⟨(c - 1) / PP Γ σ, (c - 1) % PP Γ σ, ?_, Nat.mod_lt _ (by omega), ?_⟩
  · rw [code_len] at h2
    exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  · have := Nat.div_add_mod (c - 1) (PP Γ σ)
    rw [Nat.mul_comm] at this
    omega

/-! ## Periodic tracks -/

/-- **The periodic track** marking offset `v` of every segment. -/
noncomputable def per (v c : ℕ) : Bool :=
  decide (1 ≤ c ∧ c ≤ (code ι M).length ∧ (c - 1) % PP Γ σ = v)

theorem per_mid {v s o : ℕ} (hs : s < nS ι M) (ho : o < PP Γ σ) :
    per ι M v (1 + s * PP Γ σ + o) = decide (o = v) := by
  have hP := two_le_PP Γ σ
  have hlt : 1 + s * PP Γ σ + o ≤ (code ι M).length := by
    rw [code_len]
    have : (s + 1) * PP Γ σ ≤ nS ι M * PP Γ σ := Nat.mul_le_mul_right _ hs
    rw [Nat.succ_mul] at this
    omega
  have hm : (1 + s * PP Γ σ + o - 1) % PP Γ σ = o := by
    rw [show 1 + s * PP Γ σ + o - 1 = o + s * PP Γ σ by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt ho]
  simp only [per, hm]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  omega

theorem per_zero (v : ℕ) : per ι M v 0 = false := by simp [per]

theorem per_end (v : ℕ) : per ι M v ((code ι M).length + 1) = false := by simp [per]

/-! ## Which segment is which -/

variable {ι M}

theorem hdr_get (s : ℕ) (hs : s < 4 + Fintype.card Lt) :
    sgI ι M s = (hdr ι M).getD s dSeg := by
  have : s < (hdr ι M).length := by rw [hdr_length]; exact hs
  simp only [sgI, segs, List.getD_eq_getElem?_getD, List.getElem?_append_left this]

theorem sgI_st : sgI ι M 0 = seg1 .st (cS Γ M.start) := by
  rw [hdr_get 0 (by omega)]; rfl

open Classical in
theorem sgI_ac : sgI ι M 1 =
    ⟨.ac, fun o => decide (∃ q ∈ M.accept, o = eS q), fun _ => false, fun _ => false,
      fun _ => false, .stay⟩ := by
  rw [hdr_get 1 (by omega)]; rfl

theorem sgI_lm : sgI ι M 2 = seg1 .lm (cG σ M.lmark) := by
  rw [hdr_get 2 (by omega)]; rfl

theorem sgI_rm : sgI ι M 3 = seg1 .rm (cG σ M.rmark) := by
  rw [hdr_get 3 (by omega)]; rfl

theorem sgI_em (i : ℕ) (hi : i < Fintype.card Lt) :
    sgI ι M (4 + i) =
      seg1 .em (cG σ (M.embed (ι (allLt[i]'(by rw [allLt_length]; exact hi))))) := by
  rw [hdr_get _ (by omega)]
  have hi' : i < allLt.length := by rw [allLt_length]; exact hi
  rw [show 4 + i = i + 1 + 1 + 1 + 1 by omega]
  simp [hdr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

/-- The base of the move segments. -/
noncomputable def eB : ℕ := 4 + Fintype.card Lt

theorem eB_eq : eB = 4 + Fintype.card Lt := rfl

theorem sgI_ent (i : ℕ) (hi : i < (ents M).length) :
    sgI ι M (eB + i) = entSeg (ents M)[i] := by
  have hlen : (hdr ι M).length = eB := by rw [hdr_length, eB_eq]
  simp only [sgI, segs, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left, List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

theorem nS_eq : nS ι M = eB + (ents M).length := by
  rw [nS, segs_length, eB_eq]

/-- **Segment kinds.** -/
theorem sgI_k (s : ℕ) (hs : s < nS ι M) :
    (sgI ι M s).k = if s = 0 then .st else if s = 1 then .ac else if s = 2 then .lm
      else if s = 3 then .rm else if s < eB then .em else .ent := by
  have heB := eB_eq
  rcases Nat.lt_or_ge s 4 with h4 | h4
  · obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    all_goals simp [sgI_st, sgI_ac, sgI_lm, sgI_rm, seg1]
  · rcases Nat.lt_or_ge s eB with h5 | h5
    · obtain ⟨i, rfl⟩ : ∃ i, s = 4 + i := ⟨s - 4, by omega⟩
      rw [sgI_em i (by omega)]
      simp only [seg1, show ¬ (4 + i = 0) by omega, show ¬ (4 + i = 1) by omega,
        show ¬ (4 + i = 2) by omega, show ¬ (4 + i = 3) by omega, h5, ↓reduceIte]
    · rw [nS_eq] at hs
      rw [show s = eB + (s - eB) by omega, sgI_ent (s - eB) (by omega)]
      simp only [show ¬ (eB + (s - eB) = 0) by omega, show ¬ (eB + (s - eB) = 1) by omega,
        show ¬ (eB + (s - eB) = 2) by omega, show ¬ (eB + (s - eB) = 3) by omega,
        show ¬ (eB + (s - eB) < eB) by omega, ↓reduceIte]
      rfl

end Automata.Space.QuadSim
