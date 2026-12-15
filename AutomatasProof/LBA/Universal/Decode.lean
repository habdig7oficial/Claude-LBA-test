/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Universal.Loop

/-!
# The universal LBA, part 7: what a successful round of passes means

Starting from `E c`, the guess pass writes `GT c d g`; then shift passes run until one of
them hands over to the commit pass. `decode` shows that this can only happen when the
guesses describe a step of `M`: some table entry `(q, g, q', g', d)` with `q = c.1` and
`g` the symbol under the head, `nST` marking offset `eS q'` in every cfg segment and `nSY`
marking offset `eG g'` in the head's cfg segment.
-/

namespace Automata.Universal

open Automata.LBA Automata.Space Automata.Space.PassRun
open Automata.LBA.DetCompl (Tag tagOf)

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] (M : NLBA α Γ σ) (w : List α)

/-! ## The letters, by segment kind -/

theorem xi_c (j : Pos M w) (h0 : sg M w j = 0) :
    (xi M w j).kind = .cfg ∧ (xi M w j).mQ' = false ∧ (xi M w j).mG' = false := by
  rw [xi_eq, h0, info_cfg]
  exact ⟨rfl, rfl, rfl⟩

theorem xi_e (j : Pos M w) (h0 : sg M w j ≠ 0) (h : sg M w j - 1 < (ents M).length) :
    (xi M w j).kind = .ent ∧
      (xi M w j).mQ = decide (of M w j = eS ((ents M)[sg M w j - 1]).1) ∧
      (xi M w j).mG = decide (of M w j = eG ((ents M)[sg M w j - 1]).2.1) ∧
      (xi M w j).mQ' = decide (of M w j = eS ((ents M)[sg M w j - 1]).2.2.1) ∧
      (xi M w j).mG' = decide (of M w j = eG ((ents M)[sg M w j - 1]).2.2.2.1) ∧
      (xi M w j).dir = ((ents M)[sg M w j - 1]).2.2.2.2 := by
  rw [xi_eq, info_ent _ _ _ h0 h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem xi_ent_iff (j : Pos M w) :
    (xi M w j).kind = .ent ↔ sg M w j ≠ 0 ∧ sg M w j - 1 < (ents M).length := by
  rw [xi_eq, info_ent_iff]

/-! ## The first cell of a segment -/

theorem sst_coords (j : Pos M w) :
    bk M w (sst M w j) = bk M w j ∧ sg M w (sst M w j) = sg M w j ∧ of M w (sst M w j) = 0 := by
  have := bw_coords M w (of M w j) j le_rfl
  rw [Nat.sub_self] at this
  exact this

theorem sst_cong {j j' : Pos M w} (hb : bk M w j = bk M w j') (hs : sg M w j = sg M w j') :
    sst M w j = sst M w j' := by
  obtain ⟨a1, a2, a3⟩ := sst_coords M w j
  obtain ⟨b1, b2, b3⟩ := sst_coords M w j'
  exact pos_ext M w (by rw [a1, b1, hb]) (by rw [a2, b2, hs]) (by rw [a3, b3])

/-! ## The tape after the guess pass -/

variable (c : Config Γ σ w.length) (d : Dir) (g : Pos M w → Bool × Bool × Bool)

/-- **The tape written by the guess pass on `E c`.** -/
noncomputable def GT (j : Pos M w) : Cell :=
  ⟨(E M w c j).ST, (E M w c j).SY, (E M w c j).H, (g j).1, (g j).2.1,
    ((E M w c j).ST && (E M w c j).H) || (selE M w g j && (xi M w j).mQ),
    ((E M w c j).SY && (E M w c j).H) || (selE M w g j && (xi M w j).mG),
    (g j).2.1 || (selE M w g j && (xi M w j).mG'),
    (g j).1 || (selE M w g j && (xi M w j).mQ')⟩

theorem out_GT : UP.out (enc M w) .main (some d) (E M w c) g = GT M w c g := by
  funext j; rw [out_g]; rfl

/-- The one-cell checks of the guess pass all hold. -/
def Gok : Prop := ∀ j, gChk d (xi M w j) (E M w c j) (g j) = true

variable {M w c d g}

theorem gok_nST (hG : Gok M w c d g) {j : Pos M w} (h : (g j).1 = true) : sg M w j = 0 := by
  have := hG j
  simp only [gChk, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  exact (xi_cfg M w j).mp this.1.1

theorem gok_nSY (hG : Gok M w c d g) {j : Pos M w} (h : (g j).2.1 = true) :
    bk M w j = c.2.1 ∧ sg M w j = 0 := by
  have := hG j
  simp only [gChk, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    E] at this
  exact ⟨this.1.2.1, (xi_cfg M w j).mp this.1.2.2⟩

theorem gok_sel (hG : Gok M w c d g) {j : Pos M w} (h : selE M w g j = true) :
    ∃ hs : sg M w j ≠ 0 ∧ sg M w j - 1 < (ents M).length,
      ((ents M)[sg M w j - 1]'hs.2).2.2.2.2 = d := by
  obtain ⟨s1, s2, s3⟩ := sst_coords M w j
  have := hG (sst M w j)
  have hf : (xi M w (sst M w j)).first = true := by rw [xi_first, s3]; rfl
  unfold selE at h
  simp only [gChk, hf, h, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at this
  have he := (xi_ent_iff M w _).mp this.2.1
  rw [s2] at he
  refine ⟨he, ?_⟩
  have := this.2.2
  rw [(xi_e M w _ (by rw [s2]; exact he.1) (by rw [s2]; exact he.2)).2.2.2.2.2] at this
  simp only [s2] at this
  exact this

theorem sel_cfg (hG : Gok M w c d g) {j : Pos M w} (h0 : sg M w j = 0) :
    selE M w g j = false := by
  cases h : selE M w g j
  · rfl
  · exact absurd h0 (gok_sel hG h).1.1

/-! ## Reading the shift passes' decisions -/

theorem lFin_ok {d : Dir} {s : LS} (h : lFin d s ≠ none) :
    ¬ (s.g1.aL = true ∧ s.g1.aN = true) ∧ ¬ (s.g2.aL = true ∧ s.g2.aN = true) ∧
      ¬ (s.g3.aL = true ∧ s.g3.aN = true) ∧ ¬ (s.g4.aL = true ∧ s.g4.aN = true) ∧
      (s.g4.aL = true → s.all4 = true) ∧ (s.g3.aL = true → s.hd3 = true) ∧
      (s.g1.aL = true → s.en1 = true) := by
  unfold lFin at h
  split_ifs at h with h1
  · exact absurd rfl h
  all_goals
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', not_or, not_and,
      Bool.not_eq_true] at h1
    obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h1
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_⟩
    · exact absurd h.2 (by simpa using a1 h.1)
    · exact absurd h.2 (by simpa using a2 h.1)
    · exact absurd h.2 (by simpa using a3 h.1)
    · exact absurd h.2 (by simpa using a4 h.1)
    · simpa using a5 h
    · simpa using a6 h
    · simpa using a7 h

theorem lFin_commit {d : Dir} {s : LS} (h : lFin d s = some (.commit d)) :
    s.g1.aN = false ∧ s.g2.aN = false ∧ s.g3.aN = false ∧ s.g4.aN = false := by
  unfold lFin at h
  split_ifs at h with h1 h2
  · cases h
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h2
    exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

theorem lFin_cases {d : Dir} {s : LS} {c' : Ctl} (h : lFin d s = some c') :
    c' = .loop d ∨ c' = .commit d := by
  unfold lFin at h
  split_ifs at h
  · exact Or.inl (Option.some.inj h).symm
  · exact Or.inr (Option.some.inj h).symm

theorem grpS_aL (X : Pos M w → Bool) :
    (grpS M w X).aL = true ↔ ∃ j, X j = true ∧ of M w j + 1 = LL Γ σ := by
  simp only [grpS, decide_eq_true_eq, xi_last]

theorem grpS_aN (X : Pos M w → Bool) :
    (grpS M w X).aN = true ↔ ∃ j, X j = true ∧ of M w j + 1 < LL Γ σ := by
  simp only [grpS, decide_eq_true_eq, xi_last, decide_eq_false_iff_not]
  exact exists_congr fun j => and_congr_right fun _ => by have := of_lt M w j; omega

/-- A track that shows no marker off the last cells at pass `t` is empty afterwards. -/
theorem late (X : Pos M w → Bool) {t t' : ℕ} (hN : ¬ aNs M w t X) (ht : t < t') :
    ∀ j, sh M w t' X j = false := by
  intro j
  cases h : sh M w t' X j
  · rfl
  · exfalso
    obtain ⟨hj, hx⟩ := sh_true M w h
    have ho := (bw_coords M w t' j hj).2.2
    have hl := of_lt M w j
    apply hN
    refine ⟨fw M w t (bw M w t' j hj) (by omega), by rw [sh_fw]; exact hx, ?_⟩
    rw [(fw_coords M w _ _ _).2.2]
    omega

/-- When the loop hands over at pass `t`, no pass ever failed on a track. -/
theorem nofail_all (X : Pos M w → Bool) (t : ℕ)
    (hok : ∀ t' ≤ t, ¬ (aLs M w t' X ∧ aNs M w t' X)) (hN : ¬ aNs M w t X) :
    ∀ t', ¬ (aLs M w t' X ∧ aNs M w t' X) := by
  intro t'
  by_cases ht : t' ≤ t
  · exact hok t' ht
  · rintro ⟨⟨j, hj, -⟩, -⟩
    rw [late X hN (by omega)] at hj
    exact Bool.false_ne_true hj

/-- A track's markers arrive no later than the hand-over pass. -/
theorem arr_le (X : Pos M w → Bool) (o t : ℕ) (heq : ∀ j, X j = true → of M w j = o)
    (hN : ¬ aNs M w t X) {j : Pos M w} (hj : X j = true) : LL Γ σ - 1 - o ≤ t := by
  have ha := (arr_of_eqoff M w X o heq t).2
  have hl := of_lt M w j
  have ho := heq j hj
  by_contra hc
  exact hN (ha.mpr ⟨⟨j, hj⟩, by omega⟩)

theorem xi_e' (j : Pos M w) (s : ℕ) (hs : sg M w j = s) (h0 : s ≠ 0)
    (h : s - 1 < (ents M).length) :
    (xi M w j).mQ = decide (of M w j = eS ((ents M)[s - 1]).1) ∧
      (xi M w j).mG = decide (of M w j = eG ((ents M)[s - 1]).2.1) ∧
      (xi M w j).mQ' = decide (of M w j = eS ((ents M)[s - 1]).2.2.1) ∧
      (xi M w j).mG' = decide (of M w j = eG ((ents M)[s - 1]).2.2.2.1) := by
  subst hs
  have := xi_e M w j h0 h
  exact ⟨this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩

/-- **Decoding a successful round.** -/
theorem decode (hG : Gok M w c d g) {t : ℕ}
    (hpre : ∀ t' < t, lFin d (lsum M w (LT M w (GT M w c g) t')) = some (.loop d))
    (hlast : lFin d (lsum M w (LT M w (GT M w c g) t)) = some (.commit d)) :
    ∃ e ∈ ents M, e.1 = c.1 ∧ e.2.1 = c.2.2 c.2.1 ∧ e.2.2.2.2 = d ∧
      (∀ j, (g j).1 = decide (sg M w j = 0 ∧ of M w j = eS e.2.2.1)) ∧
      (∀ j, (g j).2.1 = decide (bk M w j = c.2.1 ∧ sg M w j = 0 ∧ of M w j = eG e.2.2.2.1)) := by
  have hW := two_le_WW M
  have hLL := (two_le_LL : 2 ≤ LL Γ σ)
  set T0 := GT M w c g with hT0
  have hok : ∀ t' ≤ t, lFin d (lsum M w (LT M w T0 t')) ≠ none := fun t' ht' => by
    rcases lt_or_eq_of_le ht' with h | h
    · rw [hpre t' h]; simp
    · rw [h, hlast]; simp
  have hN := lFin_commit hlast
  set X1 : Pos M w → Bool := fun j => (T0 j).X1 with hX1
  set X2 : Pos M w → Bool := fun j => (T0 j).X2 with hX2
  set X3 : Pos M w → Bool := fun j => (T0 j).X3 with hX3
  set X4 : Pos M w → Bool := fun j => (T0 j).X4 with hX4
  have nN1 : ¬ aNs M w t X1 := fun h => by
    have := hN.1; change (grpS M w (sh M w t X1)).aN = false at this
    rw [(grpS_aN _).mpr h] at this; exact Bool.noConfusion this
  have nN2 : ¬ aNs M w t X2 := fun h => by
    have := hN.2.1; change (grpS M w (sh M w t X2)).aN = false at this
    rw [(grpS_aN _).mpr h] at this; exact Bool.noConfusion this
  have nN3 : ¬ aNs M w t X3 := fun h => by
    have := hN.2.2.1; change (grpS M w (sh M w t X3)).aN = false at this
    rw [(grpS_aN _).mpr h] at this; exact Bool.noConfusion this
  have nN4 : ¬ aNs M w t X4 := fun h => by
    have := hN.2.2.2; change (grpS M w (sh M w t X4)).aN = false at this
    rw [(grpS_aN _).mpr h] at this; exact Bool.noConfusion this
  have eq1 := eqoff_of_nofail M w X1 (nofail_all X1 t (fun t' ht' ⟨a, b⟩ =>
    (lFin_ok (hok t' ht')).1 ⟨(grpS_aL _).mpr a, (grpS_aN _).mpr b⟩) nN1)
  have eq2 := eqoff_of_nofail M w X2 (nofail_all X2 t (fun t' ht' ⟨a, b⟩ =>
    (lFin_ok (hok t' ht')).2.1 ⟨(grpS_aL _).mpr a, (grpS_aN _).mpr b⟩) nN2)
  have eq3 := eqoff_of_nofail M w X3 (nofail_all X3 t (fun t' ht' ⟨a, b⟩ =>
    (lFin_ok (hok t' ht')).2.2.1 ⟨(grpS_aL _).mpr a, (grpS_aN _).mpr b⟩) nN3)
  have eq4 := eqoff_of_nofail M w X4 (nofail_all X4 t (fun t' ht' ⟨a, b⟩ =>
    (lFin_ok (hok t' ht')).2.2.2.1 ⟨(grpS_aL _).mpr a, (grpS_aN _).mpr b⟩) nN4)
  -- group 1: the state marker of the head's block
  have hq : eS c.1 + 1 < LL Γ σ := eS_lt c.1
  have c1 := at3_coords M w c.2.1 0 (eS c.1) (by omega) (by omega)
  have hp1 : X1 (at3 M w c.2.1 0 (eS c.1) (by omega) (by omega)) = true := by
    simp only [hX1, hT0, GT, E, c1.1, c1.2.1, c1.2.2, and_self, decide_true, Bool.and_self,
      Bool.true_or]
  have heq1 : ∀ j, X1 j = true → of M w j = eS c.1 := fun j hj => (eq1 j _ hj hp1).trans c1.2.2
  have ht1 := arr_le X1 (eS c.1) t heq1 nN1 hp1
  have aL1 := ((arr_of_eqoff M w X1 (eS c.1) heq1 (LL Γ σ - 1 - eS c.1)).1).mpr
    ⟨⟨_, hp1⟩, by omega⟩
  have en1 := (lFin_ok (hok _ ht1)).2.2.2.2.2.2 ((grpS_aL _).mpr aL1)
  simp only [lsum, decide_eq_true_eq] at en1
  obtain ⟨p, hpk, hpl, hpx⟩ := en1
  change sh M w _ X1 p = true at hpx
  obtain ⟨hpt, hm⟩ := sh_true M w hpx
  set m := bw M w _ p hpt with hm_def
  obtain ⟨mb, ms, mo⟩ := bw_coords M w _ p hpt
  rw [← hm_def] at mb ms mo
  have hpe := (xi_ent_iff M w p).mp hpk
  have hm0 : sg M w m ≠ 0 := by rw [ms]; exact hpe.1
  have hmx : X1 m = true := hm
  have hST : (E M w c m).ST = false := by simp [E, hm0]
  simp only [hX1, hT0, GT, hST, Bool.false_and, Bool.false_or, Bool.and_eq_true] at hmx
  obtain ⟨hsel, hmq⟩ := hmx
  obtain ⟨hs, hdir⟩ := gok_sel hG hsel
  set e := (ents M)[sg M w m - 1]'hs.2 with he
  have hem : e ∈ ents M := List.getElem_mem _
  have xm := xi_e' m (sg M w m) rfl hs.1 hs.2
  rw [xm.1] at hmq
  have eq_q : e.1 = c.1 := eS_inj ((of_decide_eq_true hmq).symm.trans (heq1 m (by
    simp only [hX1, hT0, GT, hST, Bool.false_and, Bool.false_or, hsel, xm.1, Bool.true_and]
    exact hmq)))
  -- the other markers of the selected entry
  have hLs : ∀ o, o < LL Γ σ → ∃ j : Pos M w, bk M w j = bk M w m ∧ sg M w j = sg M w m ∧
      of M w j = o ∧ selE M w g j = true := by
    intro o ho
    obtain ⟨a1, a2, a3⟩ := at3_coords M w (bk M w m) (sg M w m) o (sg_lt M w m) ho
    refine ⟨_, a1, a2, a3, ?_⟩
    unfold selE
    rw [sst_cong M w a1 a2]
    exact hsel
  -- group 2: the symbol under the head
  have hg : eG (c.2.2 c.2.1) + 1 < LL Γ σ := eG_lt _
  have c2 := at3_coords M w c.2.1 0 (eG (c.2.2 c.2.1)) (by omega) (by omega)
  have hp2 : X2 (at3 M w c.2.1 0 (eG (c.2.2 c.2.1)) (by omega) (by omega)) = true := by
    simp only [hX2, hT0, GT, E, c2.1, c2.2.1, c2.2.2, and_self, decide_true, Bool.and_self,
      Bool.true_or]
  have eq_g : e.2.1 = c.2.2 c.2.1 := by
    obtain ⟨j, jb, js, jo, jsel⟩ :=
      hLs (eG e.2.1) (by have : eG e.2.1 + 1 < LL Γ σ := eG_lt _; omega)
    have xj := xi_e' j (sg M w m) js hs.1 hs.2
    have hx : X2 j = true := by
      simp only [hX2, hT0, GT, jsel, xj.2.1, jo, ← he, decide_true, Bool.and_true, Bool.or_true]
    have := eq2 j _ hx hp2
    rw [jo, c2.2.2] at this
    exact eG_inj this
  -- group 3: the new symbol
  have hg' : eG e.2.2.2.1 + 1 < LL Γ σ := eG_lt _
  obtain ⟨j3, j3b, j3s, j3o, j3sel⟩ := hLs (eG e.2.2.2.1) (by omega)
  have hp3 : X3 j3 = true := by
    have xj := xi_e' j3 (sg M w m) j3s hs.1 hs.2
    simp only [hX3, hT0, GT, j3sel, xj.2.2.2, j3o, ← he, decide_true, Bool.and_true, Bool.or_true]
  have heq3 : ∀ j, X3 j = true → of M w j = eG e.2.2.2.1 :=
    fun j hj => (eq3 j _ hj hp3).trans j3o
  have ht3 := arr_le X3 _ t heq3 nN3 hp3
  have aL3 := ((arr_of_eqoff M w X3 _ heq3 (LL Γ σ - 1 - eG e.2.2.2.1)).1).mpr
    ⟨⟨_, hp3⟩, by omega⟩
  have hd3 := (lFin_ok (hok _ ht3)).2.2.2.2.2.1 ((grpS_aL _).mpr aL3)
  simp only [lsum, decide_eq_true_eq] at hd3
  obtain ⟨p3, hpH, hpc, -, hpx3⟩ := hd3
  change sh M w _ X3 p3 = true at hpx3
  obtain ⟨hpt3, hn3⟩ := sh_true M w hpx3
  obtain ⟨nb, ns, no⟩ := bw_coords M w _ p3 hpt3
  have hn3s : sg M w (bw M w _ p3 hpt3) = 0 := by rw [ns]; exact (xi_cfg M w p3).mp hpc
  have hn3b : bk M w (bw M w _ p3 hpt3) = c.2.1 := by
    rw [nb]
    simpa [LT, hT0, GT, E] using hpH
  have hn3 : (g (bw M w _ p3 hpt3)).2.1 = true := by
    have := hn3
    simp only [hX3, hT0, GT, sel_cfg hG hn3s, Bool.false_and, Bool.or_false] at this
    exact this
  have hn3o := heq3 (bw M w _ p3 hpt3) (by simp only [hX3, hT0, GT, hn3, Bool.true_or])
  -- group 4: the new state
  have hq' : eS e.2.2.1 + 1 < LL Γ σ := eS_lt _
  obtain ⟨j4, j4b, j4s, j4o, j4sel⟩ := hLs (eS e.2.2.1) (by omega)
  have hp4 : X4 j4 = true := by
    have xj := xi_e' j4 (sg M w m) j4s hs.1 hs.2
    simp only [hX4, hT0, GT, j4sel, xj.2.2.1, j4o, ← he, decide_true, Bool.and_true, Bool.or_true]
  have heq4 : ∀ j, X4 j = true → of M w j = eS e.2.2.1 :=
    fun j hj => (eq4 j _ hj hp4).trans j4o
  have ht4 := arr_le X4 _ t heq4 nN4 hp4
  have aL4 := ((arr_of_eqoff M w X4 _ heq4 (LL Γ σ - 1 - eS e.2.2.1)).1).mpr
    ⟨⟨_, hp4⟩, by omega⟩
  have all4 := (lFin_ok (hok _ ht4)).2.2.2.2.1 ((grpS_aL _).mpr aL4)
  simp only [lsum, decide_eq_true_eq] at all4
  refine ⟨e, hem, eq_q, eq_g, hdir, fun j => ?_, fun j => ?_⟩
  · cases hj : (g j).1
    · symm
      apply decide_eq_false
      rintro ⟨h1, h2⟩
      have hf : of M w j + (LL Γ σ - 1 - eS e.2.2.1) < LL Γ σ := by omega
      have hfc := fw_coords M w _ j hf
      have := all4 (fw M w _ j hf) ((xi_cfg M w _).mpr (by rw [hfc.2.1, h1]))
        (by rw [xi_last, hfc.2.2]; simp; omega)
      change sh M w _ X4 _ = true at this
      rw [sh_fw] at this
      simp only [hX4, hT0, GT, hj, sel_cfg hG h1, Bool.false_and, Bool.or_false] at this
      exact Bool.noConfusion this
    · symm
      apply decide_eq_true
      have h0 := gok_nST hG hj
      refine ⟨h0, heq4 j ?_⟩
      simp only [hX4, hT0, GT, hj, Bool.true_or]
  · cases hj : (g j).2.1
    · symm
      apply decide_eq_false
      rintro ⟨h1, h2, h3⟩
      have : j = bw M w _ p3 hpt3 :=
        pos_ext M w (by rw [h1, hn3b]) (by rw [h2, hn3s]) (by rw [h3, hn3o])
      rw [this, hn3] at hj
      exact Bool.noConfusion hj
    · symm
      apply decide_eq_true
      obtain ⟨h1, h2⟩ := gok_nSY hG hj
      refine ⟨h1, h2, heq3 j ?_⟩
      simp only [hX3, hT0, GT, hj, Bool.true_or]

end Automata.Universal
