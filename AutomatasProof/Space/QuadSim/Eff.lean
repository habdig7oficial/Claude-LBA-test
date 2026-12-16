/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.Cols

/-!
# The simulation half of the space hierarchy, part 5: what each pass does

Each lemma takes a frame `b` whose tracks are known on the columns `c < n + 2` and says what the
pass writes there and what it reports.
-/

namespace Automata.Space.QuadSim

open Automata.LBA (Dir NLBA)
open Automata.Space.BlockProg

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ]

/-! ## Generic facts -/

section Gen

variable {TS' Cw' : Type}

/-- A flag that is an "or" over the cells. -/
theorem sc1_or (δ : TS' → InSym α → Cw' → TS' × Cw') (s0 : TS') (z : ℕ → InSym α)
    (b : ℕ → Cw') (f : TS' → Bool) (p : ℕ → Bool)
    (hf : ∀ k, f (δ (sc1 δ s0 z b k) (z k) (b k)).1 = (f (sc1 δ s0 z b k) || p k)) :
    ∀ k, f (sc1 δ s0 z b k) = (f s0 || decide (∃ c < k, p c = true)) := by
  intro k
  induction k with
  | zero => simp [sc1]
  | succ k ih =>
    rw [sc1, hf, ih]
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((h | ⟨c, hc, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨c, by omega, h⟩
      · exact Or.inr ⟨k, by omega, h⟩
    · rintro (h | ⟨c, hc, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
        · exact Or.inl (Or.inr ⟨c, hc, h⟩)
        · exact Or.inr h

theorem mix_at {o b : ℕ → Cw'} {N c : ℕ} (h : c < N) : mix o b N c = o c := by simp [mix, h]

end Gen

variable {ι : Lt → α} {M : NLBA α Γ σ}

/-! ## Columns -/

/-- Every column is `⊢`, `⊣` or offset `o` of segment `s`. -/
theorem col_cases (c : ℕ) (hc : c < (code ι M).length + 2) :
    c = 0 ∨ c = (code ι M).length + 1 ∨
      ∃ s o, s < nS ι M ∧ o < PP Γ σ ∧ c = 1 + s * PP Γ σ + o := by
  rcases Nat.eq_zero_or_pos c with h | h
  · exact Or.inl h
  · rcases Nat.lt_or_ge c ((code ι M).length + 1) with h' | h'
    · exact Or.inr (Or.inr (col_split ι M h (by omega)))
    · exact Or.inr (Or.inl (by omega))

theorem col_lt {s o : ℕ} (hs : s < nS ι M) (ho : o < PP Γ σ) :
    1 + s * PP Γ σ + o < (code ι M).length + 1 := by
  rw [code_len]
  have : (s + 1) * PP Γ σ ≤ nS ι M * PP Γ σ := Nat.mul_le_mul_right _ hs
  rw [Nat.succ_mul] at this
  omega

theorem col_inj {s o s' o' : ℕ} (ho : o < PP Γ σ) (ho' : o' < PP Γ σ)
    (h : 1 + s * PP Γ σ + o = 1 + s' * PP Γ σ + o') : s = s' ∧ o = o' := by
  have hP := two_le_PP Γ σ
  have h1 : (s * PP Γ σ + o) / PP Γ σ = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ho, zero_add]
  have h2 : (s' * PP Γ σ + o') / PP Γ σ = s' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ho', zero_add]
  have h3 : s * PP Γ σ + o = s' * PP Γ σ + o' := by omega
  have hs : s = s' := by rw [← h1, ← h2, h3]
  subst hs
  exact ⟨rfl, by omega⟩


/-! ## Periodic tracks, shifted -/

/-- Shifting the periodic track at `t` one cell right gives the one at `t + 1`. -/
theorem per_succ {t : ℕ} (ht : t + 1 < PP Γ σ) (c : ℕ) :
    per ι M (t + 1) c = (decide (1 ≤ c) && per ι M t (c - 1)) := by
  have hP := two_le_PP Γ σ
  have hn := code_len ι M
  rcases Nat.lt_or_ge c 2 with h2 | h2
  · rcases Nat.lt_or_ge c 1 with h1 | h1
    · simp [per, show c = 0 by omega]
    · have : c = 1 := by omega
      subst this
      simp only [per, Nat.sub_self, Nat.zero_mod]
      simp
  · simp only [per]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hm : (c - 1) % PP Γ σ = ((c - 1 - 1) % PP Γ σ + 1) % PP Γ σ := by
      rw [show c - 1 = (c - 1 - 1) + 1 by omega, Nat.add_mod (c - 1 - 1) 1,
        Nat.mod_eq_of_lt (show 1 < PP Γ σ by omega)]
      simp
    constructor
    · rintro ⟨-, hc, hv⟩
      refine ⟨by omega, by omega, by omega, ?_⟩
      have hlt := Nat.mod_lt (c - 1 - 1) (show 0 < PP Γ σ by omega)
      rw [hm] at hv
      rcases Nat.lt_or_ge ((c - 1 - 1) % PP Γ σ + 1) (PP Γ σ) with h | h
      · rw [Nat.mod_eq_of_lt h] at hv; omega
      · rw [show (c - 1 - 1) % PP Γ σ + 1 = PP Γ σ by omega, Nat.mod_self] at hv; omega
    · rintro ⟨-, -, hc, hv⟩
      refine ⟨by omega, ?_, ?_⟩
      · -- the cell before the last cell of the code is not on offset `t ≤ P - 2`
        by_contra hgt
        have hc' : c - 1 = (code ι M).length := by omega
        rw [hc', hn] at hv
        have : (nS ι M * PP Γ σ - 1) % PP Γ σ = PP Γ σ - 1 := by
          have h0 : 0 < nS ι M := by
            rcases Nat.eq_zero_or_pos (nS ι M) with h | h
            · rw [hn, h] at hc'; omega
            · exact h
          rw [show nS ι M * PP Γ σ - 1 = (PP Γ σ - 1) + (nS ι M - 1) * PP Γ σ by
            rw [Nat.sub_mul, one_mul]
            have : PP Γ σ ≤ nS ι M * PP Γ σ := Nat.le_mul_of_pos_left _ h0
            omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [hm, hv, Nat.mod_eq_of_lt ht]

/-! ## The copy loop pass `bc` -/

section BC

variable (hι : Function.Injective ι)
include hι

/-- **One pass of the copy loop.** The source `sr` (on one column, not the last of its
segment) and the periodic track `bb` (at `t`) move one cell right. The pass reports whether
`sr` reached the last cell of its segment. -/
theorem bc_eff (b : ℕ → Cw) {s o t : ℕ} (hs : s < nS ι M) (ho : o + 1 < PP Γ σ)
    (ht : t + 1 < PP Γ σ)
    (hsr : ∀ c < (code ι M).length + 2, (b c).sr = decide (c = (1 + s * PP Γ σ + o)))
    (hbb : ∀ c < (code ι M).length + 2, (b c).bb = per ι M t c) :
    (∀ c < (code ι M).length + 2, mix (o1 (bcD ι) ts0 (zN (code ι M)) b) b
      ((code ι M).length + 2) c =
        { b c with sr := decide (c = (1 + s * PP Γ σ + (o + 1))), bb := per ι M (t + 1) c }) ∧
    (sc1 (bcD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)).f1 =
      decide (o + 2 = PP Γ σ) := by
  have hp1 : ∀ c, (sc1 (bcD ι) ts0 (zN (code ι M)) b (c + 1)).p1 = (b c).sr := fun c => rfl
  have hp2 : ∀ c, (sc1 (bcD ι) ts0 (zN (code ι M)) b (c + 1)).p2 = (b c).bb := fun c => rfl
  have hcol := col_lt (ι := ι) (M := M) hs ho
  constructor
  · intro c hc
    rw [mix_at hc]
    simp only [o1, bcD]
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0
      change ({ b 0 with sr := false, bb := false } : Cw) = _
      rw [per_zero, show decide (0 = (1 + s * PP Γ σ + (o + 1))) = false by simp]
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rw [hp1, hp2, hsr c' (by omega), hbb c' (by omega), per_succ ht]
      have e : decide (c' = (1 + s * PP Γ σ + o)) =
          decide (c' + 1 = (1 + s * PP Γ σ + (o + 1))) := by
        simp only [decide_eq_decide]; omega
      rw [e]
      simp
  · have key := sc1_or (bcD ι) ts0 (zN (code ι M)) b TS.f1
      (fun k => (sc1 (bcD ι) ts0 (zN (code ι M)) b k).p1 &&
        match dl ι (zN (code ι M) k) with | some b => b.lst | none => false)
      (fun k => rfl) ((code ι M).length + 2)
    rw [key, show ts0.f1 = false from rfl, Bool.false_or]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨c, hc, h1, h2⟩
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; exact absurd h1 (by change ¬ (false = true); decide)
      · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        rw [hp1, hsr c' (by omega)] at h1
        simp only [decide_eq_true_eq] at h1
        subst h1
        rw [show 1 + s * PP Γ σ + o + 1 = 1 + s * PP Γ σ + (o + 1) by omega,
          zN_mid ι M hs ho, dl_sym hι] at h2
        simp only [ltAt, decide_eq_true_eq] at h2
        omega
    · intro h
      refine ⟨(1 + s * PP Γ σ + o) + 1, by omega, ?_, ?_⟩
      · rw [hp1, hsr _ (by omega)]; simp
      · rw [show 1 + s * PP Γ σ + o + 1 = 1 + s * PP Γ σ + (o + 1) by omega,
          zN_mid ι M hs ho, dl_sym hι]
        simp only [ltAt, decide_eq_true_eq]
        omega

end BC

/-! ## Passes that work cell by cell -/

/-- A pass whose output depends only on the cell and its letter. -/
theorem pt_eff {δ : TS → InSym α → Cw → TS × Cw} {f : InSym α → Cw → Cw}
    (hδ : ∀ s z x, (δ s z x).2 = f z x) (b : ℕ → Cw) {N c : ℕ} (hc : c < N) :
    mix (o1 δ ts0 (zN (code ι M)) b) b N c = f (zN (code ι M) c) (b c) := by
  rw [mix_at hc]; exact hδ _ _ _

/-- A pass that does not change its state. -/
theorem sc1_id {δ : TS → InSym α → Cw → TS × Cw} (hδ : ∀ s z x, (δ s z x).1 = s)
    (b : ℕ → Cw) (k : ℕ) : sc1 δ ts0 (zN (code ι M)) b k = ts0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sc1, hδ, ih]

/-! ## Letters by column -/

section Letters

variable (hι : Function.Injective ι)
include hι

/-- The first cells of the segments are the periodic track at `0`. -/
theorem fst_per (c : ℕ) (hc : c < (code ι M).length + 2) :
    (match lc ι M c with | some b => b.fst | none => false) = per ι M 0 c := by
  rcases col_cases c hc with rfl | rfl | ⟨s, o, hs, ho, rfl⟩
  · rw [lc_zero, per_zero]
  · rw [lc_end, per_end]
  · rw [lc_mid ι M hι hs ho, per_mid ι M hs ho]; rfl

/-- A letter property that holds on one cell of one segment only. -/
theorem single_col {p : Lt → Bool} {s0 o0 : ℕ} (hs0 : s0 < nS ι M) (ho0 : o0 < PP Γ σ)
    (hp : ∀ s o, s < nS ι M → o < PP Γ σ → (p (ltAt (PP Γ σ) (sgI ι M s) o) = true ↔
      s = s0 ∧ o = o0))
    (c : ℕ) (hc : c < (code ι M).length + 2) :
    (match lc ι M c with | some b => p b | none => false) =
      decide (c = 1 + s0 * PP Γ σ + o0) := by
  have hcl := col_lt (ι := ι) (M := M) hs0 ho0
  rcases col_cases c hc with rfl | rfl | ⟨s, o, hs, ho, rfl⟩
  · rw [lc_zero]; simp; omega
  · rw [lc_end]; simp; omega
  · rw [lc_mid ι M hι hs ho]
    apply Bool.eq_iff_iff.2
    rw [hp s o hs ho, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h; exact col_inj ho ho0 h

end Letters

/-! ## Segment kinds, one by one -/

theorem nS_ge : 4 ≤ nS ι M := by
  have heB := eB_eq
  rw [nS_eq]; omega

/-- The kinds of the segments, case by case. -/
theorem k_cases {s : ℕ} (hs : s < nS ι M) :
    (s = 0 ∧ (sgI ι M s).k = .st) ∨ (s = 1 ∧ (sgI ι M s).k = .ac) ∨
    (s = 2 ∧ (sgI ι M s).k = .lm) ∨ (s = 3 ∧ (sgI ι M s).k = .rm) ∨
    (4 ≤ s ∧ s < eB ∧ (sgI ι M s).k = .em) ∨ (eB ≤ s ∧ (sgI ι M s).k = .ent) := by
  have heB := eB_eq
  have h := sgI_k (ι := ι) (M := M) s hs
  by_cases h0 : s = 0
  · subst h0; simp only [↓reduceIte] at h; exact Or.inl ⟨rfl, h⟩
  by_cases h1 : s = 1
  · simp only [h1, ↓reduceIte] at h; simp_all
  by_cases h2 : s = 2
  · simp only [h2, ↓reduceIte] at h; simp_all
  by_cases h3 : s = 3
  · simp only [h3, ↓reduceIte] at h; simp_all
  simp only [h0, h1, h2, h3, ↓reduceIte] at h
  by_cases h4 : s < eB
  · simp only [h4, ↓reduceIte] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h4, h⟩))))
  · simp only [h4, ↓reduceIte] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h⟩))))

theorem k_st {s : ℕ} (hs : s < nS ι M) : (sgI ι M s).k = .st ↔ s = 0 := by
  have heB := eB_eq
  rcases k_cases hs with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h⟩ <;>
    rw [h] <;> simp only [reduceCtorEq, false_iff, true_iff] <;> omega

theorem k_ac {s : ℕ} (hs : s < nS ι M) : (sgI ι M s).k = .ac ↔ s = 1 := by
  have heB := eB_eq
  rcases k_cases hs with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h⟩ <;>
    rw [h] <;> simp only [reduceCtorEq, false_iff, true_iff] <;> omega

theorem k_lm {s : ℕ} (hs : s < nS ι M) : (sgI ι M s).k = .lm ↔ s = 2 := by
  have heB := eB_eq
  rcases k_cases hs with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h⟩ <;>
    rw [h] <;> simp only [reduceCtorEq, false_iff, true_iff] <;> omega

theorem k_rm {s : ℕ} (hs : s < nS ι M) : (sgI ι M s).k = .rm ↔ s = 3 := by
  have heB := eB_eq
  rcases k_cases hs with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h⟩ <;>
    rw [h] <;> simp only [reduceCtorEq, false_iff, true_iff] <;> omega

theorem k_em {s : ℕ} (hs : s < nS ι M) : (sgI ι M s).k = .em ↔ 4 ≤ s ∧ s < eB := by
  have heB := eB_eq
  rcases k_cases hs with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h⟩ <;>
    rw [h] <;> simp only [reduceCtorEq, false_iff, true_iff] <;> omega

theorem k_ent {s : ℕ} (hs : s < nS ι M) : (sgI ι M s).k = .ent ↔ eB ≤ s := by
  have heB := eB_eq
  rcases k_cases hs with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h⟩ <;>
    rw [h] <;> simp only [reduceCtorEq, false_iff, true_iff] <;> omega

/-! ## Passes that only report -/

section Report

variable (hι : Function.Injective ι)
include hι

open Classical in
/-- **`chk`**: the state is accepting. -/
theorem chk_f1 (b : ℕ → Cw) (q : σ)
    (hst : ∀ c < (code ι M).length + 2, (b c).st = per ι M (eS q) c) :
    (sc1 (chkD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)).f1 = decide (q ∈ M.accept) := by
  classical
  rw [sc1_or (chkD ι) ts0 (zN (code ι M)) b TS.f1
    (fun k => (b k).st && match dl ι (zN (code ι M) k) with
      | some b => decide (b.k = .ac) && b.m1
      | none => false) (fun k => rfl), show ts0.f1 = false from rfl, Bool.false_or]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  have hP := two_le_PP Γ σ
  have h4 := nS_ge (ι := ι) (M := M)
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    rw [hst c hc] at h1
    rcases col_cases c hc with rfl | rfl | ⟨s, o, hs, ho, rfl⟩
    · rw [per_zero] at h1; exact absurd h1 (by simp)
    · rw [per_end] at h1; exact absurd h1 (by simp)
    · change (match lc ι M _ with | some b => _ | none => _) = true at h2
      rw [lc_mid ι M hι hs ho] at h2
      rw [per_mid ι M hs ho] at h1
      simp only [ltAt, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      obtain ⟨hk, hm⟩ := h2
      have hs1 := (k_ac hs).1 (of_decide_eq_true hk)
      subst hs1 h1
      rw [sgI_ac] at hm
      simp only [decide_eq_true_eq] at hm
      obtain ⟨q', hq', he⟩ := hm
      rwa [eS_inj he]
  · intro hq
    have ho := eS_lt Γ q
    have hcl := col_lt (ι := ι) (M := M) (s := 1) (o := eS q) (by omega) (by omega)
    refine ⟨1 + 1 * PP Γ σ + eS q, by omega, ?_, ?_⟩
    · rw [hst _ (by omega), per_mid ι M (by omega) (by omega)]
      simp
    · change (match lc ι M _ with | some b => _ | none => _) = true
      rw [lc_mid ι M hι (by omega) (by omega)]
      simp only [ltAt, Bool.and_eq_true]
      refine ⟨decide_eq_true ((k_ac (ι := ι) (M := M) (by omega)).2 rfl), ?_⟩
      rw [sgI_ac]
      simp only [decide_eq_true_eq]
      exact ⟨q, hq, rfl⟩

omit hι in
/-- **`mvR`**: the column marker is on `⊣`. -/
theorem mvR_f1 (b : ℕ → Cw) {i : ℕ} (hi : i < (code ι M).length + 2)
    (hcm : ∀ c < (code ι M).length + 2, (b c).cm = decide (c = i)) :
    (sc1 mvRD ts0 (zN (code ι M)) b ((code ι M).length + 2)).f1 =
      decide (i = (code ι M).length + 1) := by
  rw [sc1_or mvRD ts0 (zN (code ι M)) b TS.f1
    (fun k => (b k).cm && (zN (code ι M) k).isRend) (fun k => rfl),
    show ts0.f1 = false from rfl, Bool.false_or]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    rw [hcm c hc] at h1
    simp only [decide_eq_true_eq] at h1
    subst h1
    exact (zN_isRend _ (by omega)).1 h2
  · rintro rfl
    exact ⟨_, by omega, by rw [hcm _ (by omega)]; simp, (zN_isRend _ le_rfl).2 rfl⟩

omit hι in
/-- **`mvL`**: the column marker is on `⊢`. -/
theorem mvL_f1 (b : ℕ → Cw) {i : ℕ} (hi : i < (code ι M).length + 2)
    (hcm : ∀ c < (code ι M).length + 2, (b c).cm = decide (c = i)) :
    (sc1 mvLD ts0 (zN (code ι M)) b ((code ι M).length + 2)).f1 = decide (i = 0) := by
  rw [sc1_or mvLD ts0 (zN (code ι M)) b TS.f1
    (fun k => (b k).cm && (zN (code ι M) k).isLend) (fun k => rfl),
    show ts0.f1 = false from rfl, Bool.false_or]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    rw [hcm c hc] at h1
    simp only [decide_eq_true_eq] at h1
    subst h1
    exact (zN_isLend _ (by omega)).1 h2
  · rintro rfl
    exact ⟨0, by omega, by rw [hcm _ (by omega)]; simp, (zN_isLend _ (by omega)).2 rfl⟩

omit hι in
/-- **`iRead`**: the letter under the column marker, and whether it is an endmarker. -/
theorem read_eff (b : ℕ → Cw) {i : ℕ} (hi : i < (code ι M).length + 2)
    (hcm : ∀ c < (code ι M).length + 2, (b c).cm = decide (c = i)) :
    (sc1 (readD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)).f1 = decide (i = 0) ∧
    (sc1 (readD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)).f2 =
      decide (i = (code ι M).length + 1) ∧
    (sc1 (readD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)).lt = lc ι M i := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sc1_or (readD ι) ts0 (zN (code ι M)) b TS.f1
      (fun k => (b k).cm && (zN (code ι M) k).isLend) (fun k => rfl),
      show ts0.f1 = false from rfl, Bool.false_or]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨c, hc, h1, h2⟩
      rw [hcm c hc] at h1
      simp only [decide_eq_true_eq] at h1
      subst h1
      exact (zN_isLend _ (by omega)).1 h2
    · rintro rfl
      exact ⟨0, by omega, by rw [hcm _ (by omega)]; simp, (zN_isLend _ (by omega)).2 rfl⟩
  · rw [sc1_or (readD ι) ts0 (zN (code ι M)) b TS.f2
      (fun k => (b k).cm && (zN (code ι M) k).isRend) (fun k => rfl),
      show ts0.f2 = false from rfl, Bool.false_or]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨c, hc, h1, h2⟩
      rw [hcm c hc] at h1
      simp only [decide_eq_true_eq] at h1
      subst h1
      exact (zN_isRend _ (by omega)).1 h2
    · rintro rfl
      exact ⟨_, by omega, by rw [hcm _ (by omega)]; simp, (zN_isRend _ le_rfl).2 rfl⟩
  · have key : ∀ k ≤ (code ι M).length + 2,
        (sc1 (readD ι) ts0 (zN (code ι M)) b k).lt = if i < k then lc ι M i else none := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        change (if (b k).cm then dl ι (zN (code ι M) k) else
          (sc1 (readD ι) ts0 (zN (code ι M)) b k).lt) = _
        rw [hcm k (by omega), ih (by omega)]
        by_cases hik : k = i
        · subst hik; simp [lc]
        · simp only [hik, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h : i < k
          · simp [h, show i < k + 1 by omega]
          · simp [h, show ¬ i < k + 1 by omega]
    rw [key _ le_rfl]; simp only [hi, ↓reduceIte]

end Report

end Automata.Space.QuadSim
