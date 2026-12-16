/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.Eff

/-!
# The simulation half of the space hierarchy, part 7: the `look` pass

In the head frame the state `q` and the symbol `g` are periodic tracks. In the `ent` segment of
a move `(q₀, g₀, q', g', d)`, the registers `a`, `g` of the pass say whether `q = q₀`, `g = g₀`
as soon as the pass is past offsets `eS q`, `eG g` (`look_inv`). The marks of `q'`, `g'` come
later, so they are copied exactly for the matching move (`look_eff`).
-/

namespace Automata.Space.QuadSim

open Automata.LBA (Dir DLBA NLBA)
open Automata.Space.BlockProg

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] {ι : Lt → α} {M : NLBA α Γ σ}

/-! ## Offsets: matched values come first -/

theorem eS_lt_cS (q q' : σ) : eS q < cS Γ q' := by
  have := eS_le q; have := eS_le q'; have := eS_pos q'; unfold cS PP; omega

theorem eG_lt_cS (g : Γ) (q' : σ) : eG g < cS Γ q' := by
  have := eG_le g; have := eS_le q'; have := eS_pos q'; unfold cS PP; omega

theorem eS_lt_cG (q : σ) (g' : Γ) : eS q < cG σ g' := by
  have := eS_le q; have := eG_le g'; have := eG_pos g'; unfold cG PP; omega

theorem eG_lt_cG (g g' : Γ) : eG g < cG σ g' := by
  have := eG_le g; have := eG_le g'; have := eG_pos g'; unfold cG PP; omega

theorem cS_pos (q : σ) : 1 ≤ cS Γ q := by
  have := eS_lt Γ q; unfold cS; omega

theorem cG_pos (g : Γ) : 1 ≤ cG σ g := by
  have := eG_lt σ g; unfold cG; omega

/-! ## The invariant -/

/-- The move with number `i` matches `q` and `g`. -/
def mtc (M : NLBA α Γ σ) (q : σ) (g : Γ) (i : ℕ) : Prop :=
  ∃ hi : i < (ents M).length, ((ents M)[i]).1 = q ∧ ((ents M)[i]).2.1 = g

/-- The move with number `i` matches `q` and `g`, and its segment is kept by `ks`. -/
def mtk (M : NLBA α Γ σ) (ks : ℕ → Bool) (q : σ) (g : Γ) (i : ℕ) : Prop :=
  mtc M q g i ∧ ks (eB + i) = true

/-- The letter of the `ent` segment of move `i`. -/
theorem ent_seg {s : ℕ} (hs : s < nS ι M) (he : eB ≤ s) :
    sgI ι M s = entSeg ((ents M)[s - eB]'(by rw [nS_eq] at hs; omega)) := by
  have h := sgI_ent (ι := ι) (M := M) (s - eB) (by rw [nS_eq] at hs; omega)
  rwa [Nat.add_sub_cancel' he] at h

section Inv

variable (hι : Function.Injective ι)
include hι

open Classical in
/-- **The invariant of the `look` pass**, before column `c`. The state track is periodic at
`q`, but only in the segments kept by `ks`. -/
theorem look_inv (b : ℕ → Cw) (ks : ℕ → Bool) (q : σ) (g : Γ) (dd : Dir)
    (hst : ∀ c < (code ι M).length + 2,
      (b c).st = (per ι M (eS q) c && ks ((c - 1) / PP Γ σ)))
    (hsy : ∀ c < (code ι M).length + 2, (b c).sy = per ι M (eG g) c)
    (hdd : ∀ i (hi : i < (ents M).length), mtk M ks q g i → ((ents M)[i]).2.2.2.2 = dd) :
    ∀ c ≤ (code ι M).length + 1,
      (sc1 (lookD ι) ts0 (zN (code ι M)) b c).f1 =
        decide (∃ i, eB + i < (c - 1) / PP Γ σ ∧ mtk M ks q g i) ∧
      (sc1 (lookD ι) ts0 (zN (code ι M)) b c).d =
        (if ∃ i, eB + i < (c - 1) / PP Γ σ ∧ mtk M ks q g i then dd else .stay) ∧
      ∀ s o (hs : s < nS ι M) (he : eB ≤ s), o < PP Γ σ → 1 ≤ o → c = 1 + s * PP Γ σ + o →
        (sc1 (lookD ι) ts0 (zN (code ι M)) b c).a =
          decide (eS q < o ∧ ((ents M)[s - eB]'(by rw [nS_eq] at hs; omega)).1 = q ∧
            ks s = true) ∧
        (sc1 (lookD ι) ts0 (zN (code ι M)) b c).g =
          decide (eG g < o ∧ ((ents M)[s - eB]'(by rw [nS_eq] at hs; omega)).2.1 = g) := by
  have hP := two_le_PP Γ σ
  have heB := eB_eq
  intro c
  induction c with
  | zero =>
    intro _
    refine ⟨?_, ?_, fun s o _ _ _ _ h => by omega⟩
    · change false = _; simp
    · change Dir.stay = _; simp
  | succ c ih =>
    intro hc
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
    rcases col_cases (ι := ι) (M := M) c (by omega) with rfl | h | ⟨s, o, hs, ho, rfl⟩
    · -- the left endmarker: nothing happens
      have e : sc1 (lookD ι) ts0 (zN (code ι M)) b 1 = ts0 := by
        change (lookD ι ts0 (zN (code ι M) 0) (b 0)).1 = ts0
        rw [zN_zero]; rfl
      rw [e]
      refine ⟨?_, ?_, fun s o _ _ _ ho1 h => by omega⟩
      · change false = _; simp
      · change Dir.stay = _; simp
    · omega
    · -- offset `o` of segment `s`
      have hz : zN (code ι M) (1 + s * PP Γ σ + o) =
          .sym (ι (ltAt (PP Γ σ) (sgI ι M s) o)) := zN_mid ι M hs ho
      have hD : (1 + s * PP Γ σ + o + 1 - 1) / PP Γ σ = if o + 1 = PP Γ σ then s + 1 else s := by
        rw [show 1 + s * PP Γ σ + o + 1 - 1 = (o + 1) + s * PP Γ σ by omega,
          Nat.add_mul_div_right _ _ (by omega)]
        split_ifs with h
        · rw [h, Nat.div_self (by omega)]; omega
        · rw [Nat.div_eq_of_lt (by omega)]; omega
      have hD0 : (1 + s * PP Γ σ + o - 1) / PP Γ σ = s := by
        rw [show 1 + s * PP Γ σ + o - 1 = o + s * PP Γ σ by omega,
          Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ho, zero_add]
      rw [hD0] at ih1 ih2
      have hcl := col_lt (ι := ι) (M := M) hs ho
      have hstc := hst (1 + s * PP Γ σ + o) (by omega)
      have hsyc := hsy (1 + s * PP Γ σ + o) (by omega)
      rw [per_mid ι M hs ho, hD0] at hstc
      rw [per_mid ι M hs ho] at hsyc
      by_cases hent : eB ≤ s
      · -- an `ent` segment
        have hseg := ent_seg (ι := ι) hs hent
        set e := (ents M)[s - eB]'(by rw [nS_eq] at hs; omega) with he
        have hk : (ltAt (PP Γ σ) (sgI ι M s) o).k = .ent := by
          rw [hseg]; rfl
        have hstep : sc1 (lookD ι) ts0 (zN (code ι M)) b (1 + s * PP Γ σ + o + 1) =
            (lookD ι (sc1 (lookD ι) ts0 (zN (code ι M)) b (1 + s * PP Γ σ + o))
              (zN (code ι M) (1 + s * PP Γ σ + o)) (b (1 + s * PP Γ σ + o))).1 := rfl
        rw [hstep, hz]
        simp only [lookD, dl_sym hι, hk, ↓reduceIte]
        rw [hseg]
        simp only [ltAt, entSeg, hstc, hsyc]
        -- the registers before this cell
        have hreg : o ≠ 0 →
            (sc1 (lookD ι) ts0 (zN (code ι M)) b (1 + s * PP Γ σ + o)).a =
              decide (eS q < o ∧ e.1 = q ∧ ks s = true) ∧
            (sc1 (lookD ι) ts0 (zN (code ι M)) b (1 + s * PP Γ σ + o)).g =
              decide (eG g < o ∧ e.2.1 = g) := fun h0 =>
          ih3 s o hs hent ho (by omega) rfl
        -- the move of this segment
        have hiS : s - eB < (ents M).length := by rw [nS_eq] at hs; omega
        have hcur : mtk M ks q g (s - eB) ↔ (e.1 = q ∧ ks s = true) ∧ e.2.1 = g := by
          rw [mtk, Nat.add_sub_cancel' hent]
          constructor
          · rintro ⟨⟨hi', h1, h2⟩, hk⟩; exact ⟨⟨h1, hk⟩, h2⟩
          · rintro ⟨⟨h1, hk⟩, h2⟩; exact ⟨⟨hiS, h1, h2⟩, hk⟩
        have hsplit : (∃ i, eB + i < s + 1 ∧ mtk M ks q g i) ↔
            (∃ i, eB + i < s ∧ mtk M ks q g i) ∨ mtk M ks q g (s - eB) := by
          constructor
          · rintro ⟨i, hi, hm⟩
            by_cases his : eB + i < s
            · exact Or.inl ⟨i, his, hm⟩
            · right; rwa [show s - eB = i by omega]
          · rintro (⟨i, hi, hm⟩ | hm)
            · exact ⟨i, by omega, hm⟩
            · exact ⟨s - eB, by omega, hm⟩
        refine ⟨?_, ?_, ?_⟩
        · -- the flag
          rw [ih1, hD]
          by_cases hl : o + 1 = PP Γ σ
          · have h0 : o ≠ 0 := by omega
            obtain ⟨ra, rg⟩ := hreg h0
            rw [ra, rg]
            simp only [hl, ↓reduceIte, decide_true, Bool.true_and]
            have hoq : eS q < o := by have := eS_lt Γ q; omega
            have hog : eG g < o := by have := eG_lt σ g; omega
            apply Bool.eq_iff_iff.2
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hoq, hog, true_and]
            rw [hsplit, hcur]
          · simp only [hl, ↓reduceIte, decide_false, Bool.false_and, Bool.or_false]
        · -- the direction
          rw [ih2, hD]
          by_cases hl : o + 1 = PP Γ σ
          · have h0 : o ≠ 0 := by omega
            obtain ⟨ra, rg⟩ := hreg h0
            rw [ra, rg]
            have hoq : eS q < o := by have := eS_lt Γ q; omega
            have hog : eG g < o := by have := eG_lt σ g; omega
            simp only [hl, ↓reduceIte, decide_true, Bool.true_and]
            by_cases hm : mtk M ks q g (s - eB)
            · have hc : (decide (eS q < o ∧ e.1 = q ∧ ks s = true) &&
                  decide (eG g < o ∧ e.2.1 = g)) = true := by
                obtain ⟨⟨h1, hk⟩, h2⟩ := hcur.1 hm
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨hoq, h1, hk⟩, hog, h2⟩
              have hx : ∃ i, eB + i < s + 1 ∧ mtk M ks q g i := hsplit.2 (Or.inr hm)
              simp only [hc, ↓reduceIte, hx]
              exact hdd (s - eB) hiS hm
            · have hc : (decide (eS q < o ∧ e.1 = q ∧ ks s = true) &&
                  decide (eG g < o ∧ e.2.1 = g)) = false := by
                rw [Bool.eq_false_iff]
                intro h
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                exact hm (hcur.2 ⟨⟨h.1.2.1, h.1.2.2⟩, h.2.2⟩)
              have hiff : (∃ i, eB + i < s + 1 ∧ mtk M ks q g i) ↔
                  ∃ i, eB + i < s ∧ mtk M ks q g i := by
                rw [hsplit]; exact or_iff_left hm
              simp only [hc, Bool.false_eq_true, ↓reduceIte, hiff]
          · simp only [hl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · -- the registers after this cell
          intro s' o' hs' he' ho' ho1 hc'
          obtain ⟨rfl, rfl⟩ := col_inj (show o' - 1 < PP Γ σ by omega) ho
            (show 1 + s' * PP Γ σ + (o' - 1) = 1 + s * PP Γ σ + o by omega)
          by_cases h0 : o' - 1 = 0
          · simp only [h0, decide_true, ↓reduceIte]
            have h1 : o' = 1 := by omega
            subst h1
            have := eS_pos q
            have := eG_pos g
            refine ⟨?_, ?_⟩ <;> (apply Bool.eq_iff_iff.2; simp only [Bool.and_eq_true,
              decide_eq_true_eq]; omega)
          · obtain ⟨ra, rg⟩ := hreg h0
            simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, ra, rg]
            refine ⟨?_, ?_⟩
            · apply Bool.eq_iff_iff.2
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              constructor
              · rintro (⟨h1, h2, h3⟩ | ⟨⟨h1, h3⟩, h2⟩)
                · exact ⟨by omega, h2, h3⟩
                · exact ⟨by omega, eS_inj (by rw [← h2, h1]), h3⟩
              · rintro ⟨h1, h2, h3⟩
                by_cases h4 : eS q < o' - 1
                · exact Or.inl ⟨h4, h2, h3⟩
                · right; rw [h2]; exact ⟨⟨by omega, h3⟩, by omega⟩
            · apply Bool.eq_iff_iff.2
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact ⟨by omega, h2⟩
                · exact ⟨by omega, eG_inj (by rw [← h2, h1])⟩
              · rintro ⟨h1, h2⟩
                by_cases h3 : eG g < o' - 1
                · exact Or.inl ⟨h3, h2⟩
                · right; rw [h2]; omega
      · -- a header segment: nothing changes
        have hk : (ltAt (PP Γ σ) (sgI ι M s) o).k ≠ .ent := by
          simp only [ltAt]; exact fun h => hent ((k_ent hs).1 h)
        have hstep : sc1 (lookD ι) ts0 (zN (code ι M)) b (1 + s * PP Γ σ + o + 1) =
            sc1 (lookD ι) ts0 (zN (code ι M)) b (1 + s * PP Γ σ + o) := by
          change (lookD ι _ (zN (code ι M) (1 + s * PP Γ σ + o)) _).1 = _
          rw [hz]
          simp only [lookD, dl_sym hι, hk, ↓reduceIte]
        rw [hstep, hD]
        have hiff : (∃ i, eB + i < (if o + 1 = PP Γ σ then s + 1 else s) ∧ mtk M ks q g i) ↔
            ∃ i, eB + i < s ∧ mtk M ks q g i := by
          split_ifs
          · constructor
            · rintro ⟨i, hi, hm⟩; exact ⟨i, by omega, hm⟩
            · rintro ⟨i, hi, hm⟩; exact ⟨i, by omega, hm⟩
          · exact Iff.rfl
        refine ⟨by rw [ih1]; simp only [hiff], by rw [ih2]; simp only [hiff], ?_⟩
        intro s' o' hs' he' _ _ hc'
        obtain ⟨rfl, -⟩ := col_inj (show o' - 1 < PP Γ σ by omega) ho
          (show 1 + s' * PP Γ σ + (o' - 1) = 1 + s * PP Γ σ + o by omega)
        exact absurd he' hent

end Inv

/-! ## The effect of the pass -/

section Eff

variable (hι : Function.Injective ι)
include hι

open Classical in
/-- **What `look` reports**: whether some move matches, and its direction. -/
theorem look_end (b : ℕ → Cw) (ks : ℕ → Bool) (q : σ) (g : Γ) (dd : Dir)
    (hst : ∀ c < (code ι M).length + 2,
      (b c).st = (per ι M (eS q) c && ks ((c - 1) / PP Γ σ)))
    (hsy : ∀ c < (code ι M).length + 2, (b c).sy = per ι M (eG g) c)
    (hdd : ∀ i (hi : i < (ents M).length), mtk M ks q g i → ((ents M)[i]).2.2.2.2 = dd) :
    (sc1 (lookD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)).f1 =
        decide (∃ i, mtk M ks q g i) ∧
      (sc1 (lookD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)).d =
        (if ∃ i, mtk M ks q g i then dd else .stay) := by
  have hP := two_le_PP Γ σ
  have hlast : sc1 (lookD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2) =
      sc1 (lookD ι) ts0 (zN (code ι M)) b ((code ι M).length + 1) := by
    change (lookD ι _ (zN (code ι M) ((code ι M).length + 1)) _).1 = _
    rw [zN_end]; rfl
  obtain ⟨h1, h2, -⟩ := look_inv hι b ks q g dd hst hsy hdd _ le_rfl
  have hdiv : ((code ι M).length + 1 - 1) / PP Γ σ = nS ι M := by
    rw [Nat.add_sub_cancel, code_len, Nat.mul_div_cancel _ (by omega)]
  have hiff : (∃ i, eB + i < nS ι M ∧ mtk M ks q g i) ↔ ∃ i, mtk M ks q g i := by
    constructor
    · rintro ⟨i, -, h⟩; exact ⟨i, h⟩
    · rintro ⟨i, h⟩; exact ⟨i, by obtain ⟨⟨hi, -⟩, -⟩ := h; rw [nS_eq]; omega, h⟩
  rw [hdiv, hiff] at h1 h2
  rw [hlast]
  exact ⟨h1, h2⟩

/-- No move matches when `M` has none. -/
theorem look_none (b : ℕ → Cw) (q : σ) (g : Γ) (hstep : ∀ x, x ∉ M.step q g)
    (hst : ∀ c < (code ι M).length + 2, (b c).st = per ι M (eS q) c)
    (hsy : ∀ c < (code ι M).length + 2, (b c).sy = per ι M (eG g) c) :
    (sc1 (lookD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)).f1 = false := by
  have hno : ¬ ∃ i, mtc M q g i := by
    rintro ⟨i, hi, h1, h2⟩
    have hm := (mem_ents M _).1 (List.getElem_mem hi)
    rw [h1, h2] at hm
    exact hstep _ hm
  have hno' : ¬ ∃ i, mtk M (fun _ => true) q g i := fun ⟨i, h⟩ => hno ⟨i, h.1⟩
  rw [(look_end hι b (fun _ => true) q g .stay (fun c hc => by rw [hst c hc, Bool.and_true])
    hsy (fun i _ h => absurd ⟨i, h⟩ hno')).1]
  simp [hno']

/-- **No kept move matches**: `look` reports no move. -/
theorem look_zero (b : ℕ → Cw) (ks : ℕ → Bool) (q : σ) (g : Γ)
    (hno : ∀ i, ¬ mtk M ks q g i)
    (hst : ∀ c < (code ι M).length + 2,
      (b c).st = (per ι M (eS q) c && ks ((c - 1) / PP Γ σ)))
    (hsy : ∀ c < (code ι M).length + 2, (b c).sy = per ι M (eG g) c) :
    (sc1 (lookD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)).f1 = false := by
  have hno' : ¬ ∃ i, mtk M ks q g i := fun ⟨i, h⟩ => hno i h
  rw [(look_end hι b ks q g .stay hst hsy (fun i _ h => absurd ⟨i, h⟩ hno')).1]
  simp [hno']

open Classical in
/-- **What `look` does when exactly one kept move matches**, move `i0`, `(q, g) ↦ (q', g', d)`:
it reports the move and marks the new state and symbol (`sq`, `sr`) in the segment of the
move; `bb` is the first cells. -/
theorem look_one (b : ℕ → Cw) (ks : ℕ → Bool) (q : σ) (g : Γ) {q' : σ} {g' : Γ} {d : Dir}
    {i0 : ℕ} (hi0 : i0 < (ents M).length) (he0 : (ents M)[i0] = (q, g, q', g', d))
    (hm : ∀ i, mtk M ks q g i ↔ i = i0)
    (hst : ∀ c < (code ι M).length + 2,
      (b c).st = (per ι M (eS q) c && ks ((c - 1) / PP Γ σ)))
    (hsy : ∀ c < (code ι M).length + 2, (b c).sy = per ι M (eG g) c) :
    eB + i0 < nS ι M ∧
      (sc1 (lookD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)).f1 = true ∧
      (sc1 (lookD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)).d = d ∧
      ∀ c < (code ι M).length + 2,
        mix (o1 (lookD ι) ts0 (zN (code ι M)) b) b ((code ι M).length + 2) c =
          { b c with
            sr := decide (c = 1 + (eB + i0) * PP Γ σ + cG σ g')
            sq := decide (c = 1 + (eB + i0) * PP Γ σ + cS Γ q')
            bb := per ι M 0 c } := by
  have hP := two_le_PP Γ σ
  have heB := eB_eq
  have hdd : ∀ i (hi : i < (ents M).length), mtk M ks q g i → ((ents M)[i]).2.2.2.2 = d := by
    intro i hi h
    obtain rfl := (hm i).1 h
    rw [he0]
  have hex : ∃ i, mtk M ks q g i := ⟨i0, (hm i0).2 rfl⟩
  obtain ⟨h1, h2⟩ := look_end hι b ks q g d hst hsy hdd
  have hnS : eB + i0 < nS ι M := by rw [nS_eq]; omega
  refine ⟨hnS, by rw [h1]; simp [hex], by rw [h2]; simp [hex], ?_⟩
  have hcG : cG σ g' < PP Γ σ := by have := cG_lt σ g'; omega
  have hcS : cS Γ q' < PP Γ σ := by have := cS_lt Γ q'; omega
  have hcl := col_lt (ι := ι) (M := M) hnS hcG
  have hcl' := col_lt (ι := ι) (M := M) hnS hcS
  intro c hc
  rw [mix_at hc]
  change (lookD ι _ (zN (code ι M) c) (b c)).2 = _
  rcases col_cases c hc with rfl | rfl | ⟨s, o, hs, ho, rfl⟩
  · rw [zN_zero, per_zero, decide_eq_false (show ¬ 0 = 1 + (eB + i0) * PP Γ σ + cG σ g' by omega),
      decide_eq_false (show ¬ 0 = 1 + (eB + i0) * PP Γ σ + cS Γ q' by omega)]
    rfl
  · rw [zN_end, per_end, decide_eq_false (show ¬ (code ι M).length + 1 =
        1 + (eB + i0) * PP Γ σ + cG σ g' by omega),
      decide_eq_false (show ¬ (code ι M).length + 1 = 1 + (eB + i0) * PP Γ σ + cS Γ q' by omega)]
    rfl
  · rw [zN_mid ι M hs ho, per_mid ι M hs ho]
    simp only [lookD, dl_sym hι]
    by_cases hent : eB ≤ s
    · have hseg := ent_seg (ι := ι) hs hent
      set e := (ents M)[s - eB]'(by rw [nS_eq] at hs; omega) with he
      have hk : (ltAt (PP Γ σ) (sgI ι M s) o).k = .ent := by
        rw [hseg]; rfl
      simp only [hk, ↓reduceIte]
      rw [hseg]
      simp only [ltAt, entSeg]
      by_cases h0 : o = 0
      · have := cG_pos (σ := σ) e.2.2.2.1
        have := cS_pos (Γ := Γ) e.2.2.1
        have := cG_pos (σ := σ) g'
        have := cS_pos (Γ := Γ) q'
        rw [decide_eq_false (show ¬ o = cG σ e.2.2.2.1 by omega),
          decide_eq_false (show ¬ o = cS Γ e.2.2.1 by omega),
          decide_eq_false (show ¬ 1 + s * PP Γ σ + o = 1 + (eB + i0) * PP Γ σ + cG σ g' from
            fun h => by have := (col_inj ho hcG h).2; omega),
          decide_eq_false (show ¬ 1 + s * PP Γ σ + o = 1 + (eB + i0) * PP Γ σ + cS Γ q' from
            fun h => by have := (col_inj ho hcS h).2; omega)]
        simp only [Bool.and_false]
      · obtain ⟨-, -, hreg⟩ := look_inv hι b ks q g d hst hsy hdd (1 + s * PP Γ σ + o) (by omega)
        obtain ⟨ra, rg⟩ := hreg s o hs hent ho (by omega) rfl
        rw [ra, rg]
        have key : ∀ f : Mv Γ σ → ℕ, (∀ e', eS q < f e' ∧ eG g < f e' ∧ f e' < PP Γ σ) →
            (decide (eS q < o ∧ e.1 = q ∧ ks s = true) && decide (eG g < o ∧ e.2.1 = g) &&
              decide (o = f e)) =
              decide (1 + s * PP Γ σ + o = 1 + (eB + i0) * PP Γ σ + f (q, g, q', g', d)) := by
          intro f hf
          apply Bool.eq_iff_iff.2
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · intro h
            have hsi : s - eB = i0 := (hm (s - eB)).1
              ⟨⟨by have := hs; rw [nS_eq] at this; omega, h.1.1.2.1, h.1.2.2⟩,
                by rw [Nat.add_sub_cancel' hent]; exact h.1.1.2.2⟩
            have hx : e = (q, g, q', g', d) := by simp only [he, hsi, he0]
            have h3 := h.2
            rw [hx] at h3
            rw [← h3, show s = eB + i0 by omega]
          · intro hc'
            obtain ⟨hv1, hv2, hv3⟩ := hf (q, g, q', g', d)
            obtain ⟨hs', ho'⟩ := col_inj ho hv3 hc'
            have hsi : s - eB = i0 := by omega
            have hx : e = (q, g, q', g', d) := by simp only [he, hsi, he0]
            have hk : ks s = true := by
              have := ((hm i0).2 rfl).2
              rwa [show eB + i0 = s by omega] at this
            rw [hx]
            exact ⟨⟨⟨by omega, rfl, hk⟩, ⟨by omega, rfl⟩⟩, ho'⟩
        have k4 := key (fun e => cG σ e.2.2.2.1)
          (fun e' => ⟨eS_lt_cG q _, eG_lt_cG g _, by have := cG_lt σ e'.2.2.2.1; omega⟩)
        have k3 := key (fun e => cS Γ e.2.2.1)
          (fun e' => ⟨eS_lt_cS q _, eG_lt_cS g _, by have := cS_lt Γ e'.2.2.1; omega⟩)
        simp only at k3 k4
        rw [k3, k4]
    · have hk : (ltAt (PP Γ σ) (sgI ι M s) o).k ≠ .ent := by
        simp only [ltAt]; exact fun h => hent ((k_ent hs).1 h)
      simp only [hk, ↓reduceIte]
      rw [decide_eq_false (show ¬ 1 + s * PP Γ σ + o = 1 + (eB + i0) * PP Γ σ + cG σ g' from
            fun h => by have := (col_inj ho hcG h).1; omega),
          decide_eq_false (show ¬ 1 + s * PP Γ σ + o = 1 + (eB + i0) * PP Γ σ + cS Γ q' from
            fun h => by have := (col_inj ho hcS h).1; omega)]
      rfl


omit hι in
theorem ents_nodup : (ents M).Nodup := by
  unfold ents; exact Finset.nodup_toList _

variable {D : DLBA α Γ σ}

omit hι in
/-- **The matching move.** When `D` moves from `(q, g)`, exactly one entry matches. -/
theorem mtc_iff {q q' : σ} {g g' : Γ} {d : Dir} (hstep : D.step q g = some (q', g', d))
    {i0 : ℕ} (hi0 : i0 < (ents D.toNLBA).length)
    (he0 : (ents D.toNLBA)[i0] = (q, g, q', g', d)) (i : ℕ) :
    mtc D.toNLBA q g i ↔ i = i0 := by
  constructor
  · rintro ⟨hi, h1, h2⟩
    have hm : D.step _ _ = some _ := (mem_ents D.toNLBA _).1 (List.getElem_mem hi)
    rw [h1, h2, hstep, Option.some_inj] at hm
    have he : (ents D.toNLBA)[i] = (ents D.toNLBA)[i0] := by
      rw [he0]; exact Prod.ext h1 (Prod.ext h2 hm.symm)
    exact (ents_nodup.getElem_inj_iff).1 he
  · rintro rfl
    exact ⟨hi0, by rw [he0], by rw [he0]⟩

open Classical in
/-- **What `look` does when `D` moves** `(q, g) ↦ (q', g', d)`: it reports the move and marks
the new state and symbol (`sq`, `sr`) in the entry of the move; `bb` is the first cells. -/
theorem look_some (b : ℕ → Cw) (q : σ) (g : Γ) {q' : σ} {g' : Γ} {d : Dir}
    (hstep : D.step q g = some (q', g', d))
    (hst : ∀ c < (code ι D.toNLBA).length + 2, (b c).st = per ι D.toNLBA (eS q) c)
    (hsy : ∀ c < (code ι D.toNLBA).length + 2, (b c).sy = per ι D.toNLBA (eG g) c) :
    ∃ i0, eB + i0 < nS ι D.toNLBA ∧
      (sc1 (lookD ι) ts0 (zN (code ι D.toNLBA)) b ((code ι D.toNLBA).length + 2)).f1 = true ∧
      (sc1 (lookD ι) ts0 (zN (code ι D.toNLBA)) b ((code ι D.toNLBA).length + 2)).d = d ∧
      ∀ c < (code ι D.toNLBA).length + 2,
        mix (o1 (lookD ι) ts0 (zN (code ι D.toNLBA)) b) b ((code ι D.toNLBA).length + 2) c =
          { b c with
            sr := decide (c = 1 + (eB + i0) * PP Γ σ + cG σ g')
            sq := decide (c = 1 + (eB + i0) * PP Γ σ + cS Γ q')
            bb := per ι D.toNLBA 0 c } := by
  obtain ⟨i0, hi0, he0⟩ :=
    List.getElem_of_mem ((mem_ents D.toNLBA (q, g, q', g', d)).2 hstep)
  have hm := mtc_iff hstep hi0 he0
  exact ⟨i0, look_one hι b (fun _ => true) q g hi0 he0
    (fun i => ⟨fun h => (hm i).1 h.1, fun h => ⟨(hm i).2 h, rfl⟩⟩)
    (fun c hc => by rw [hst c hc, Bool.and_true]) hsy⟩

end Eff

end Automata.Space.QuadSim
