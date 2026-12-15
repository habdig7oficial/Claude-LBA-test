/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Universal.Decode

/-!
# The universal LBA, part 8: `U` simulates `M`

* **Soundness.** An invariant over `U`'s control state and work tape (`Inv`) holds along
  every run. In the `main` state the tape is `E c` for a configuration `c` that `M` can
  reach; a full round guess → shifts → commit leads from `E c` to `E c'` with `c ⟶ c'`
  (`decode` + `commit_out`).
* **Completeness.** Each step `c ⟶ c'` of `M` is matched by a round of `U` (`round`):
  guess the right entry, shift until all markers arrive, then commit.

Together: `w ∈ M.accepts ↔ enc M w ∈ ULang` (`universal`).
-/

namespace Automata.Universal

open Automata.LBA Automata.Space Automata.Space.PassRun
open Automata.LBA.DetCompl (Tag tagOf)

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] (M : NLBA α Γ σ) (w : List α)

/-! ## What the commit pass writes -/

/-- **The commit pass writes the next configuration.** -/
theorem commit_E (c : Config Γ σ w.length) (q' : σ) (g' : Γ) (d : Dir)
    (g : Pos M w → Bool × Bool × Bool)
    (h1 : ∀ j, (g j).1 = decide (sg M w j = 0 ∧ of M w j = eS q'))
    (h2 : ∀ j, (g j).2.1 = decide (bk M w j = c.2.1 ∧ sg M w j = 0 ∧ of M w j = eG g'))
    (j : Pos M w) :
    (⟨(g j).1, if decide (bk M w j = c.2.1) then (g j).2.1 else (E M w c j).SY,
      decide (bk M w j = move c.2.1 d), false, false, false, false, false, false⟩ : Cell) =
      E M w (q', move c.2.1 d, Function.update c.2.2 c.2.1 g') j := by
  simp only [E, Cell.mk.injEq, h1, h2, and_true, true_and]
  by_cases hb : bk M w j = c.2.1
  · simp [hb]
  · simp [hb]

/-! ## Soundness -/

/-- `M` can reach `c` on input `w`. -/
abbrev Rch (c : Config Γ σ w.length) : Prop := Relation.ReflTransGen M.Next (M.init w) c

/-- **The invariant of `U`'s runs.** -/
def Inv : Ctl × (Pos M w → Cell) → Prop
  | (.init, _) => True
  | (.main, T) => ∃ c, Rch M w c ∧ T = E M w c
  | (.loop d, T) => ∃ c g t, Rch M w c ∧ Gok M w c d g ∧ T = LT M w (GT M w c g) t ∧
      ∀ t' < t, lFin d (lsum M w (LT M w (GT M w c g) t')) = some (.loop d)
  | (.commit d, T) => ∃ c g t, Rch M w c ∧ Gok M w c d g ∧
      T = LT M w (GT M w c g) (t + 1) ∧
      (∀ t' < t, lFin d (lsum M w (LT M w (GT M w c g) t')) = some (.loop d)) ∧
      lFin d (lsum M w (LT M w (GT M w c g) t)) = some (.commit d)
  | (.acc, _) => ∃ c, Rch M w c ∧ c.1 ∈ M.accept

/-- **Every pass preserves the invariant.** -/
theorem inv_step {a b : Ctl × (Pos M w → Cell)} (h : UP.Macro (enc M w) a b)
    (ha : Inv M w a) : Inv M w b := by
  obtain ⟨ctl, T⟩ := a
  obtain ⟨c', T'⟩ := b
  cases ctl with
  | init =>
    have := (macro_init M w T (c', T')).mp h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨M.init w, Relation.ReflTransGen.refl, rfl⟩
  | main =>
    obtain ⟨c, hc, rfl⟩ := ha
    obtain ⟨ch, g, h1, h2⟩ := h
    cases ch with
    | none =>
      obtain ⟨rfl, hx⟩ := (macro_none M w _ g c').mp h1
      exact ⟨c, hc, (acc_iff M w c).mp hx⟩
    | some d =>
      rw [result_g] at h1
      split_ifs at h1 with hg
      cases h1
      refine ⟨c, g, 0, hc, hg, ?_, fun t' ht => absurd ht (Nat.not_lt_zero _)⟩
      simp only at h2
      rw [h2, out_GT, LT_zero]
  | loop d =>
    obtain ⟨c, g, t, hc, hG, rfl, hpre⟩ := ha
    obtain ⟨h1, h2⟩ := (loop_macro M w d _ t (c', T')).mp h
    simp only at h1 h2
    subst h2
    rcases lFin_cases h1 with rfl | rfl
    · refine ⟨c, g, t + 1, hc, hG, rfl, fun t' ht' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h | h
      · exact hpre t' h
      · rw [h]; exact h1
    · exact ⟨c, g, t, hc, hG, rfl, hpre, h1⟩
  | commit d =>
    obtain ⟨c, g, t, hc, hG, rfl, hpre, hlast⟩ := ha
    obtain ⟨ch, g', h1, h2⟩ := h
    have hH : ∀ j, (LT M w (GT M w c g) (t + 1) j).H = decide (bk M w j = c.2.1) :=
      fun j => rfl
    have hc' := ((commit_res M w d _ g' ch c.2.1 hH c').mp h1).1
    subst hc'
    obtain ⟨e, he, e1, e2, e4, hq, hg⟩ := decode hG hpre hlast
    refine ⟨(e.2.2.1, move c.2.1 d, Function.update c.2.2 c.2.1 e.2.2.2.1), hc.tail ?_, ?_⟩
    · refine ⟨e.2.2.1, e.2.2.2.1, d, ?_, rfl⟩
      have := (mem_ents M e).mp he
      rw [e1, e2, e4] at this
      exact this
    · simp only at h2
      rw [h2]
      funext j
      rw [commit_out M w d _ g' ch c.2.1 hH h1 j]
      exact commit_E M w c _ _ d g hq hg j
  | acc =>
    obtain ⟨ch, g, h1, -⟩ := h
    change (none : Option Ctl) = some c' at h1
    cases h1

/-- **Soundness of `U`.** -/
theorem sound (h : enc M w ∈ ULang) : w ∈ M.accepts := by
  obtain ⟨c, T, hr, hc⟩ := Prog.accepts_iff.mp h
  have key : ∀ b, Relation.ReflTransGen (UP.Macro (enc M w))
      (UP.start, UP.toPM.initTape (enc M w)) b → Inv M w b := by
    intro b hb
    induction hb with
    | refl => trivial
    | tail _ hs ih => exact inv_step M w hs ih
  have hc' : c = .acc := hc
  subst hc'
  exact key _ hr

end Automata.Universal
