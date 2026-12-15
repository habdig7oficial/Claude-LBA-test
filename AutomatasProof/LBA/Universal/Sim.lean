/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Universal.Round

/-!
# The universal LBA, part 9: every step of `M` is a round of `U`

For a step `c ⟶ c'` of `M` that uses table entry `e = ents[ie]`, `U` guesses
* `nST` at offset `eS q'` of every cfg segment,
* `nSY` at offset `eG g'` of the head's cfg segment, and
* the selection of entry segment `ie + 1` of the head's block.

Every scratch track then holds markers at a single offset, so the shift passes never fail.
They loop until the last marker reaches the end of its segment, then hand over to the
commit pass, which writes `E c'` (`round`). This gives completeness, and with
`Round.lean`, **`w ∈ M.accepts ↔ enc M w ∈ ULang`** (`universal`).
-/

namespace Automata.Universal

open Automata.LBA Automata.Space Automata.Space.PassRun
open Automata.LBA.DetCompl (Tag tagOf)

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] (M : NLBA α Γ σ) (w : List α)

/-! ## Two small evaluation lemmas -/

theorem gChk_of {d : Dir} {x : In} {t : Cell} {g : Bool × Bool × Bool}
    (h1 : g.1 = true → x.kind = .cfg) (h2 : g.2.1 = true → t.H = true ∧ x.kind = .cfg)
    (h3 : x.first = true → g.2.2 = true → x.kind = .ent ∧ x.dir = d) :
    gChk d x t g = true := by
  obtain ⟨a, b, s⟩ := g
  simp only at h1 h2 h3
  unfold gChk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases a
    · exact Or.inl rfl
    · exact Or.inr (h1 rfl)
  · cases b
    · exact Or.inl rfl
    · exact Or.inr (h2 rfl)
  · by_cases hf : x.first = true ∧ s = true
    · exact Or.inr (h3 hf.1 hf.2)
    · left
      cases hx : x.first <;> cases s <;> simp_all

theorem lFin_of {d : Dir} {s : LS}
    (h1 : ¬ (s.g1.aL = true ∧ s.g1.aN = true)) (h2 : ¬ (s.g2.aL = true ∧ s.g2.aN = true))
    (h3 : ¬ (s.g3.aL = true ∧ s.g3.aN = true)) (h4 : ¬ (s.g4.aL = true ∧ s.g4.aN = true))
    (h5 : s.g4.aL = true → s.all4 = true) (h6 : s.g3.aL = true → s.hd3 = true)
    (h7 : s.g1.aL = true → s.en1 = true) :
    lFin d s = if (s.g1.aN || s.g2.aN || s.g3.aN || s.g4.aN) = true then some (.loop d)
      else some (.commit d) := by
  unfold lFin
  have hc : ((s.g1.aL && s.g1.aN) || (s.g2.aL && s.g2.aN) || (s.g3.aL && s.g3.aN) ||
      (s.g4.aL && s.g4.aN) || (s.g4.aL && !s.all4) || (s.g3.aL && !s.hd3) ||
      (s.g1.aL && !s.en1)) = false := by
    rw [Bool.eq_false_iff]
    intro hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hx
    rcases hx with ((((((x | x) | x) | x) | ⟨x, y⟩) | ⟨x, y⟩) | ⟨x, y⟩)
    · exact h1 x
    · exact h2 x
    · exact h3 x
    · exact h4 x
    · rw [h5 x] at y; cases y
    · rw [h6 x] at y; cases y
    · rw [h7 x] at y; cases y
  simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem grp_val (X : Pos M w → Bool) (o t : ℕ) (H : ∀ j, X j = true → of M w j = o)
    (hx : ∃ j, X j = true) :
    ((grpS M w (sh M w t X)).aL = true ↔ o + t + 1 = LL Γ σ) ∧
      ((grpS M w (sh M w t X)).aN = true ↔ o + t + 1 < LL Γ σ) := by
  have := arr_of_eqoff M w X o H t
  rw [grpS_aL, grpS_aN]
  exact ⟨this.1.trans (and_iff_right hx), this.2.trans (and_iff_right hx)⟩

/-! ## One round -/

/-- **Every step of `M` is simulated by a round of `U`.** -/
theorem round (c : Config Γ σ w.length) {q' : σ} {g' : Γ} {d : Dir}
    (hst : (q', g', d) ∈ M.step c.1 (c.2.2 c.2.1)) :
    Relation.ReflTransGen (UP.Macro (enc M w)) (.main, E M w c)
      (.main, E M w (q', move c.2.1 d, Function.update c.2.2 c.2.1 g')) := by
  have hLL := (two_le_LL : 2 ≤ LL Γ σ)
  have hW := two_le_WW M
  have he : ((c.1, c.2.2 c.2.1, q', g', d) : Tr Γ σ) ∈ ents M := (mem_ents M _).mpr hst
  obtain ⟨ie, hie, hget⟩ := List.getElem_of_mem he
  have hie' : ie + 1 < WW M := by unfold WW; omega
  -- the guesses
  set g : Pos M w → Bool × Bool × Bool := fun j =>
    (decide (sg M w j = 0 ∧ of M w j = eS q'),
      decide (bk M w j = c.2.1 ∧ sg M w j = 0 ∧ of M w j = eG g'),
      decide (bk M w j = c.2.1 ∧ sg M w j = ie + 1 ∧ of M w j = 0)) with hg_def
  have hsel : ∀ j, selE M w g j = decide (bk M w j = c.2.1 ∧ sg M w j = ie + 1) := by
    intro j
    obtain ⟨a1, a2, a3⟩ := sst_coords M w j
    simp only [selE, hg_def, a1, a2, a3, and_true]
  have xs : ∀ j, sg M w j = ie + 1 → (xi M w j).kind = .ent ∧
      (xi M w j).mQ = decide (of M w j = eS c.1) ∧
      (xi M w j).mG = decide (of M w j = eG (c.2.2 c.2.1)) ∧
      (xi M w j).mQ' = decide (of M w j = eS q') ∧
      (xi M w j).mG' = decide (of M w j = eG g') ∧ (xi M w j).dir = d := by
    intro j hj
    have := xi_e M w j (by omega) (by omega)
    have hi : sg M w j - 1 = ie := by omega
    simp only [hi, hget] at this
    exact this
  have hG : Gok M w c d g := by
    intro j
    apply gChk_of
    · intro hj
      simp only [hg_def, decide_eq_true_eq] at hj
      exact (xi_cfg M w j).mpr hj.1
    · intro hj
      simp only [hg_def, decide_eq_true_eq] at hj
      refine ⟨?_, (xi_cfg M w j).mpr hj.2.1⟩
      simp only [E, hj.1, decide_true]
    · intro _ hj
      simp only [hg_def, decide_eq_true_eq] at hj
      have := xs j hj.2.1
      exact ⟨this.1, this.2.2.2.2.2⟩
  -- the scratch tracks
  set T0 := GT M w c g with hT0
  have hX1 : ∀ j, (T0 j).X1 = true → of M w j = eS c.1 := by
    intro j hj
    simp only [hT0, GT, E, hsel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
    rcases hj with ⟨⟨_, h2⟩, _⟩ | ⟨hs, hm⟩
    · exact h2
    · rw [(xs j hs.2).2.1] at hm; exact of_decide_eq_true hm
  have hX2 : ∀ j, (T0 j).X2 = true → of M w j = eG (c.2.2 c.2.1) := by
    intro j hj
    simp only [hT0, GT, E, hsel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
    rcases hj with ⟨⟨_, h2⟩, h3⟩ | ⟨hs, hm⟩
    · rw [h3] at h2; exact h2
    · rw [(xs j hs.2).2.2.1] at hm; exact of_decide_eq_true hm
  have hX3 : ∀ j, (T0 j).X3 = true → of M w j = eG g' := by
    intro j hj
    simp only [hT0, GT, hsel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
    rcases hj with h | ⟨hs, hm⟩
    · simp only [hg_def, decide_eq_true_eq] at h
      exact h.2.2
    · rw [(xs j hs.2).2.2.2.2.1] at hm; exact of_decide_eq_true hm
  have hX4 : ∀ j, (T0 j).X4 = true → of M w j = eS q' := by
    intro j hj
    simp only [hT0, GT, hsel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
    rcases hj with h | ⟨hs, hm⟩
    · simp only [hg_def, decide_eq_true_eq] at h
      exact h.2
    · rw [(xs j hs.2).2.2.2.1] at hm; exact of_decide_eq_true hm
  -- witnesses
  have l1 := eS_lt (Γ := Γ) c.1
  have l2 := eG_lt (σ := σ) (c.2.2 c.2.1)
  have l3 := eG_lt (σ := σ) g'
  have l4 := eS_lt (Γ := Γ) q'
  have p1 := at3_coords M w c.2.1 0 (eS c.1) (by omega) (by omega)
  have p2 := at3_coords M w c.2.1 0 (eG (c.2.2 c.2.1)) (by omega) (by omega)
  have p3 := at3_coords M w c.2.1 0 (eG g') (by omega) (by omega)
  have p4 := at3_coords M w c.2.1 0 (eS q') (by omega) (by omega)
  have p5 := at3_coords M w c.2.1 (ie + 1) (eS c.1) hie' (by omega)
  have w1 : (T0 (at3 M w c.2.1 0 (eS c.1) (by omega) (by omega))).X1 = true := by
    simp only [hT0, GT, E, p1.1, p1.2.1, p1.2.2, and_self, decide_true, Bool.and_self,
      Bool.true_or]
  have w2 : (T0 (at3 M w c.2.1 0 (eG (c.2.2 c.2.1)) (by omega) (by omega))).X2 = true := by
    simp only [hT0, GT, E, p2.1, p2.2.1, p2.2.2, and_self, decide_true, Bool.and_self,
      Bool.true_or]
  have w3 : (T0 (at3 M w c.2.1 0 (eG g') (by omega) (by omega))).X3 = true := by
    simp only [hT0, GT, hg_def, p3.1, p3.2.1, p3.2.2, and_self, decide_true, Bool.true_or]
  have w4 : (T0 (at3 M w c.2.1 0 (eS q') (by omega) (by omega))).X4 = true := by
    simp only [hT0, GT, hg_def, p4.2.1, p4.2.2, and_self, decide_true, Bool.true_or]
  have w5 : (T0 (at3 M w c.2.1 (ie + 1) (eS c.1) hie' (by omega))).X1 = true := by
    simp only [hT0, GT, hsel, p5.1, p5.2.1, (xs _ p5.2.1).2.1, p5.2.2, and_self, decide_true,
      Bool.and_self, Bool.or_true]
  -- the shift passes
  set τ := max (max (LL Γ σ - 1 - eS c.1) (LL Γ σ - 1 - eG (c.2.2 c.2.1)))
    (max (LL Γ σ - 1 - eG g') (LL Γ σ - 1 - eS q')) with hτ
  have hval : ∀ t, t ≤ τ → lFin d (lsum M w (LT M w T0 t)) =
      if t < τ then some (.loop d) else some (.commit d) := by
    intro t ht
    obtain ⟨a1, n1⟩ := grp_val M w (fun j => (T0 j).X1) _ t hX1 ⟨_, w1⟩
    obtain ⟨a2, n2⟩ := grp_val M w (fun j => (T0 j).X2) _ t hX2 ⟨_, w2⟩
    obtain ⟨a3, n3⟩ := grp_val M w (fun j => (T0 j).X3) _ t hX3 ⟨_, w3⟩
    obtain ⟨a4, n4⟩ := grp_val M w (fun j => (T0 j).X4) _ t hX4 ⟨_, w4⟩
    rw [lFin_of (fun ⟨x, y⟩ => by have := a1.mp x; have := n1.mp y; omega)
      (fun ⟨x, y⟩ => by have := a2.mp x; have := n2.mp y; omega)
      (fun ⟨x, y⟩ => by have := a3.mp x; have := n3.mp y; omega)
      (fun ⟨x, y⟩ => by have := a4.mp x; have := n4.mp y; omega) ?_ ?_ ?_]
    · have key : ((lsum M w (LT M w T0 t)).g1.aN || (lsum M w (LT M w T0 t)).g2.aN ||
          (lsum M w (LT M w T0 t)).g3.aN || (lsum M w (LT M w T0 t)).g4.aN) = true ↔
          t < τ := by
        simp only [Bool.or_eq_true]
        change (((grpS M w (sh M w t fun j => (T0 j).X1)).aN = true ∨
          (grpS M w (sh M w t fun j => (T0 j).X2)).aN = true) ∨
          (grpS M w (sh M w t fun j => (T0 j).X3)).aN = true) ∨
          (grpS M w (sh M w t fun j => (T0 j).X4)).aN = true ↔ _
        rw [n1, n2, n3, n4, hτ, lt_max_iff, lt_max_iff, lt_max_iff]
        omega
      by_cases h : t < τ
      · simp only [key.mpr h, h, ↓reduceIte]
      · have : ((lsum M w (LT M w T0 t)).g1.aN || (lsum M w (LT M w T0 t)).g2.aN ||
          (lsum M w (LT M w T0 t)).g3.aN || (lsum M w (LT M w T0 t)).g4.aN) = false := by
          rw [Bool.eq_false_iff]; exact fun h' => h (key.mp h')
        simp only [this, h, Bool.false_eq_true, ↓reduceIte]
    · -- all new-state marks arrive in every cfg segment
      intro x
      have ht4 := a4.mp x
      simp only [lsum, decide_eq_true_eq]
      intro j hc hl
      rw [xi_cfg] at hc
      rw [xi_last] at hl
      have hl' := of_decide_eq_true hl
      change sh M w t (fun i => (T0 i).X4) j = true
      have hj : t ≤ of M w j := by omega
      unfold sh
      simp only [hj, ↓reduceDIte]
      obtain ⟨-, b2, b3⟩ := bw_coords M w t j hj
      have : (g (bw M w t j hj)).1 = true := by
        simp only [hg_def, b2, b3, decide_eq_true_eq]
        exact ⟨hc, by omega⟩
      change ((g (bw M w t j hj)).1 || _) = true
      rw [this, Bool.true_or]
    · -- the new symbol arrives in the head's cfg segment
      intro x
      have ht3 := a3.mp x
      simp only [lsum, decide_eq_true_eq]
      have hf : of M w (at3 M w c.2.1 0 (eG g') (by omega) (by omega)) + t < LL Γ σ := by
        omega
      have fc := fw_coords M w t _ hf
      refine ⟨fw M w t _ hf, ?_, (xi_cfg M w _).mpr (by rw [fc.2.1, p3.2.1]), ?_, ?_⟩
      · change decide (bk M w _ = c.2.1) = true
        rw [fc.1, p3.1]; exact decide_eq_true rfl
      · rw [xi_last, fc.2.2, p3.2.2]; exact decide_eq_true (by omega)
      · change sh M w t (fun j => (T0 j).X3) _ = true
        rw [sh_fw]; exact w3
    · -- the selected entry's state mark arrives
      intro x
      have ht1 := a1.mp x
      simp only [lsum, decide_eq_true_eq]
      have hf : of M w (at3 M w c.2.1 (ie + 1) (eS c.1) hie' (by omega)) + t < LL Γ σ := by
        omega
      have fc := fw_coords M w t _ hf
      refine ⟨fw M w t _ hf, (xi_ent_iff M w _).mpr ⟨by omega, by omega⟩, ?_, ?_⟩
      · rw [xi_last, fc.2.2, p5.2.2]; exact decide_eq_true (by omega)
      · change sh M w t (fun j => (T0 j).X1) _ = true
        rw [sh_fw]; exact w5
  -- assembling the round
  have hguess : UP.Macro (enc M w) (.main, E M w c) (.loop d, LT M w T0 0) := by
    have hG' : ∀ j, gChk d (xi M w j) (E M w c j) (g j) = true := hG
    refine ⟨some d, g, ?_, ?_⟩
    · rw [result_g]; simp only [hG', implies_true, ↓reduceIte]
    · simp only; rw [LT_zero, out_GT]
  have hloop : ∀ t ≤ τ, Relation.ReflTransGen (UP.Macro (enc M w)) (.loop d, LT M w T0 0)
      (.loop d, LT M w T0 t) := by
    intro t
    induction t with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ t ih =>
      intro ht
      refine (ih (by omega)).tail ((loop_macro M w d T0 t _).mpr ⟨?_, rfl⟩)
      rw [hval t (by omega)]
      simp only [show t < τ by omega, ↓reduceIte]
  have hlast : UP.Macro (enc M w) (.loop d, LT M w T0 τ) (.commit d, LT M w T0 (τ + 1)) := by
    refine (loop_macro M w d T0 τ _).mpr ⟨?_, rfl⟩
    rw [hval τ le_rfl]
    simp only [lt_irrefl, ↓reduceIte]
  have hH : ∀ j, (LT M w T0 (τ + 1) j).H = decide (bk M w j = c.2.1) := fun j => rfl
  set gc : Pos M w → Bool × Bool × Bool :=
    fun j => (decide (bk M w j = move c.2.1 .left), false, false) with hgc
  have hres : UP.result (enc M w) (.commit d) none (LT M w T0 (τ + 1)) gc = some .main :=
    (commit_res M w d _ gc none c.2.1 hH .main).mpr ⟨rfl, fun _ _ => rfl⟩
  have hcommit : UP.Macro (enc M w) (.commit d, LT M w T0 (τ + 1))
      (.main, E M w (q', move c.2.1 d, Function.update c.2.2 c.2.1 g')) := by
    refine ⟨none, gc, hres, ?_⟩
    funext j
    simp only
    rw [commit_out M w d _ gc none c.2.1 hH hres j]
    exact (commit_E M w c q' g' d g (fun _ => rfl) (fun _ => rfl) j).symm
  exact ((Relation.ReflTransGen.single hguess).trans ((hloop τ le_rfl).tail hlast)).tail
    hcommit

/-- **Completeness of `U`.** -/
theorem complete (h : w ∈ M.accepts) : enc M w ∈ ULang := by
  obtain ⟨c, hr, hacc⟩ := h
  apply Prog.accepts_iff.mpr
  refine ⟨.acc, E M w c, ?_, rfl⟩
  have h0 : UP.Macro (enc M w) (UP.start, UP.toPM.initTape (enc M w))
      (.main, E M w (M.init w)) := (macro_init M w _ _).mpr rfl
  have hrun : ∀ c, Relation.ReflTransGen M.Next (M.init w) c →
      Relation.ReflTransGen (UP.Macro (enc M w)) (.main, E M w (M.init w))
      (.main, E M w c) := by
    intro c hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hn ih =>
      obtain ⟨q', g', d, hs, rfl⟩ := hn
      exact ih.trans (round M w _ hs)
  have hfin : UP.Macro (enc M w) (.main, E M w c) (.acc, E M w c) :=
    ⟨none, fun _ => (false, false, false),
      (macro_none M w _ _ _).mpr ⟨rfl, (acc_iff M w c).mpr hacc⟩, rfl⟩
  exact ((Relation.ReflTransGen.single h0).trans (hrun c hr)).tail hfin

/-- **The universal LBA `U` simulates every NLBA `M`.** -/
theorem universal : w ∈ M.accepts ↔ enc M w ∈ ULang :=
  ⟨complete M w, sound M w⟩

end Automata.Universal
