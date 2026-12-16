/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.Step

/-!
# The simulation half of the space hierarchy, part 11: the simulation

`Rep cf m F`: the blocks `F` represent the configuration `cf` of `M` on its own code. The frames
`0, …, m` are set up, and hold the tape; the head frame holds the state; the frames after `m`
are empty, and the tape there is still the initial one.

* `boot_rep`: the simulator sets up the initial configuration.
* `step_rep`: at `chk`, the simulator follows one move of `M`.
-/

namespace Automata.Space.QuadSim

open Automata.LBA (Dir DLBA NLBA move)
open Automata.Space.BlockProg

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] {ι : Lt → α} {M : NLBA α Γ σ}
  {D : DLBA α Γ σ} {nd : Bool}

variable (ι M) in
/-- **The blocks `F` represent the configuration `cf`**, with frames `0, …, m` set up. -/
def Rep (cf : Automata.LBA.Config Γ σ (code ι M).length) (m : ℕ) (F : ℕ → ℕ → Cw) : Prop :=
  (cf.2.1 : ℕ) ≤ m ∧ m < (code ι M).length + 2 ∧
  (∀ i (hi : i < (code ι M).length + 2), i ≤ m → ∀ c < (code ι M).length + 2,
    F i c = fc ι M i (cf.2.2 ⟨i, hi⟩) (if i = (cf.2.1 : ℕ) then some cf.1 else none) c) ∧
  (∀ i (hi : i < (code ι M).length + 2), m < i →
    (∀ c < (code ι M).length + 2, F i c = Cw.z) ∧
    cf.2.2 ⟨i, hi⟩ = M.initTape (code ι M) ⟨i, hi⟩)

omit [Fintype Γ] in
theorem tape_ne {n : ℕ} (t : Fin (n + 2) → Γ) (h : Fin (n + 2)) (g : Γ) {i : ℕ}
    (hi : i < n + 2) (hne : i ≠ (h : ℕ)) : Function.update t h g ⟨i, hi⟩ = t ⟨i, hi⟩ :=
  Function.update_of_ne (fun e => hne (congrArg Fin.val e)) _ _

omit [Fintype Γ] in
theorem tape_eq {n : ℕ} (t : Fin (n + 2) → Γ) (h : Fin (n + 2)) (g : Γ)
    (hi : (h : ℕ) < n + 2) : Function.update t h g ⟨h, hi⟩ = g := by
  rw [Fin.eta]; exact Function.update_self _ _ _

/-- The head frame, in the form of `core`. -/
theorem rep_head {q : σ} {h : Fin ((code ι M).length + 2)} {t : Fin _ → Γ} {m : ℕ}
    {F : ℕ → ℕ → Cw} (hR : Rep ι M (q, h, t) m F) (c : ℕ) (hc : c < (code ι M).length + 2) :
    F h c = cel h c (per ι M (eG (t h)) c) (per ι M (eS q) c) false false false := by
  rw [hR.2.2.1 h h.isLt hR.1 c hc]
  simp only [fc, stP, ↓reduceIte, Fin.eta]

section Sim

variable (hι : Function.Injective ι)
include hι

omit hι in
/-- **A move that ends in the same frame** (stay, or a move that hits an end of the tape). -/
theorem fin_case (S : ℕ) {q q' : σ} {h : Fin ((code ι M).length + 2)} {t : Fin _ → Γ} {g' : Γ}
    {m : ℕ} {F F4 : ℕ → ℕ → Cw} {X sr4 : ℕ → Bool} (hR : Rep ι M (q, h, t) m F)
    (hh : (h : ℕ) < nb (code ι M).length S) (hot : ∀ j, j ≠ (h : ℕ) → F4 j = F j)
    (hF4 : ∀ c < (code ι M).length + 2, F4 h c =
      cel h c (per ι M (eG g') c) (X c) (sr4 c) false (per ι M (eS q') c)) :
    ∃ F5, Relation.ReflTransGen (SX ι nd M S) ⟨.fin, h, F4⟩ ⟨.chk, h, F5⟩ ∧
      Rep ι M (q', h, Function.update t h g') m F5 := by
  have h5 := hr_pass (P := prog ι nd) (w := code ι M) (S := S) (I := .fin) (j := h) (F := F4)
    rfl hh
  refine ⟨_, .single (ix h5), hR.1, hR.2.1, fun i hi him c hc => ?_, fun i hi him => ?_⟩
  · by_cases hih : i = (h : ℕ)
    · subst hih
      rw [Function.update_self, fin_eff _ c hc, hF4 c hc]
      dsimp only
      rw [tape_eq]
      simp only [fc, stP, ↓reduceIte]
      rfl
    · rw [Function.update_of_ne hih, hot i hih, hR.2.2.1 i hi him c hc]
      dsimp only
      rw [tape_ne t h g' hi hih]
      simp only [hih, ↓reduceIte]
  · have hih : i ≠ (h : ℕ) := by have : (h : ℕ) ≤ m := hR.1; omega
    obtain ⟨hz, ht⟩ := hR.2.2.2 i hi him
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [Function.update_of_ne hih, hot i hih, hz c hc]
    · dsimp only
      rw [tape_ne t h g' hi hih]
      exact ht

/-- **The rest of a move.** After `core`, the simulator hands the new state to the frame of the
new head (setting the frame up if it is fresh), or keeps it, and reaches `chk` with the next
configuration. The old state track `X` of the head frame is forgotten. -/
theorem after_core (S : ℕ) (hS : (code ι M).length + 2 ≤ nb (code ι M).length S)
    {q q' : σ} {h : Fin ((code ι M).length + 2)} {t : Fin _ → Γ} {g' : Γ} {d : Dir}
    {m : ℕ} {F F4 : ℕ → ℕ → Cw} {X sr4 : ℕ → Bool} (hR : Rep ι M (q, h, t) m F)
    (hot : ∀ j, j ≠ (h : ℕ) → F4 j = F j)
    (hF4 : ∀ c < (code ι M).length + 2, F4 h c =
      cel h c (per ι M (eG g') c) (X c) (sr4 c) false (per ι M (eS q') c)) :
    ∃ m' F', Relation.ReflTransGen (SX ι nd M S) ⟨(mvRet d).ins, h, F4⟩
        ⟨.chk, (move h d : ℕ), F'⟩ ∧
      Rep ι M (q', move h d, Function.update t h g') m' F' := by
  classical
  have hhN : (h : ℕ) < (code ι M).length + 2 := h.isLt
  have hh : (h : ℕ) < nb (code ι M).length S := by omega
  have hhm : (h : ℕ) ≤ m := hR.1
  have hcm4 : ∀ c < (code ι M).length + 2, (F4 h c).cm = decide (c = h) :=
    fun c hc => by rw [hF4 c hc]; rfl
  cases d with
  | stay =>
    obtain ⟨F5, h3, hR5⟩ := fin_case S hR hh hot hF4
    exact ⟨m, F5, h3, hR5⟩
  | right =>
    have h6 := hr_ro (P := prog ι nd) (w := code ι M) (S := S) (I := .mvR) (j := h) (F := F4)
      rfl hh (fun _ _ _ => rfl)
    rw [mvR_f1 (F4 h) hhN hcm4] at h6
    by_cases hend : (h : ℕ) = (code ι M).length + 1
    · rw [decide_eq_true hend] at h6
      simp only [↓reduceIte] at h6
      obtain ⟨F5, h3, hR5⟩ := fin_case S hR hh hot hF4
      have hmv : move h .right = h := by
        simp only [move, show ¬ ((h : ℕ) + 1 < (code ι M).length + 1 + 1) by omega,
          ↓reduceDIte]
      rw [hmv]
      exact ⟨m, F5, .head (ix h6) h3, hR5⟩
    · rw [decide_eq_false hend] at h6
      simp only [Bool.false_eq_true, ↓reduceIte] at h6
      have hj1 : (h : ℕ) + 1 < nb (code ι M).length S := by omega
      have h7 := hr_copy (P := prog ι nd) (w := code ι M) (S := S) (I := .cpR) (j := h)
        (F := F4) rfl hj1
      obtain ⟨hA, hB, hf⟩ := cpR_eff (M := M) (F4 h) (F4 (h + 1)) h hcm4
      have hF4' : F4 (h + 1) = F (h + 1) := hot _ (by omega)
      have hmv : ((move h .right : Fin _) : ℕ) = h + 1 := by
        simp only [move, show (h : ℕ) + 1 < (code ι M).length + 1 + 1 by omega, ↓reduceDIte]
      set F7 := Function.update (Function.update F4 h
        (mix (oA cpRD ts0 (F4 h) (F4 (h + 1))) (F4 h) ((code ι M).length + 2))) (h + 1)
        (mix (oB cpRD ts0 (F4 h) (F4 (h + 1))) (F4 (h + 1)) ((code ι M).length + 2)) with hF7
      have hF7h : ∀ c < (code ι M).length + 2,
          F7 h c = fc ι M h g' none c := by
        intro c hc
        rw [hF7, Function.update_of_ne (by omega), Function.update_self, hA c hc, hF4 c hc]
        rfl
      have hF7o : ∀ i, i ≠ (h : ℕ) → i ≠ h + 1 → F7 i = F i := by
        intro i h1 h2
        rw [hF7, Function.update_of_ne h2, Function.update_of_ne h1, hot i h1]
      by_cases hfr : (h : ℕ) = m
      · -- a fresh frame
        obtain ⟨hz, ht⟩ := hR.2.2.2 (h + 1) (by omega) (by omega)
        dsimp only at ht
        have hfr1 : decide (∃ c < (code ι M).length + 2, (F4 (h + 1) c).ini = false) = true :=
          decide_eq_true ⟨0, by omega, by rw [hF4', hz 0 (by omega)]; rfl⟩
        rw [hf, hfr1] at h7
        have h8 := hr_right (P := prog ι nd) (w := code ι M) (S := S) (I := .rgt true)
          (J := .iRead false) (j := h) (F := F7) rfl hj1
        have hF7n : ∀ c < (code ι M).length + 2,
            F7 (h + 1) c = cel (h + 1) c false (per ι M (eS q') c) false false false := by
          intro c hc
          rw [hF7, Function.update_self, hB c hc, hF4', hz c hc, hF4 c hc]
          rfl
        obtain ⟨F9, h9, hot9, hF9⟩ := init_seq hι S (h + 1) hj1 false F7
          (i := h + 1) (by omega) _ hF7n
        simp only [Bool.false_eq_true, ↓reduceIte] at h9
        refine ⟨m + 1, F9, .head (ix h6) (.head (ix h7) (.head (ix h8) ?_)), ?_⟩
        · rw [hmv]; exact h9
        refine ⟨by rw [hmv]; omega, by omega, fun i hi him c hc => ?_, fun i hi him => ?_⟩
        · dsimp only
          rw [hmv]
          by_cases hi1 : i = h + 1
          · subst hi1
            rw [hF9 c hc, tape_ne t h g' hi (by omega), ht]
            simp only [↓reduceIte]
            rfl
          · rw [hot9 i hi1]
            by_cases hi0 : i = (h : ℕ)
            · subst hi0
              rw [hF7h c hc, tape_eq]
              simp only [show ¬ ((h : ℕ) = h + 1) by omega, ↓reduceIte]
            · rw [hF7o i hi0 hi1, hR.2.2.1 i hi (by omega) c hc, tape_ne t h g' hi hi0]
              simp only [hi0, hi1, ↓reduceIte]
        · obtain ⟨hz', ht'⟩ := hR.2.2.2 i hi (by omega)
          refine ⟨fun c hc => ?_, ?_⟩
          · rw [hot9 i (by omega), hF7o i (by omega) (by omega), hz' c hc]
          · dsimp only
            rw [tape_ne t h g' hi (by omega)]
            exact ht'
      · -- a frame set up before
        have hini : ∀ c < (code ι M).length + 2, (F4 (h + 1) c).ini = true := by
          intro c hc
          rw [hF4', hR.2.2.1 (h + 1) (by omega) (by omega) c hc]
          rfl
        have hfr0 : decide (∃ c < (code ι M).length + 2, (F4 (h + 1) c).ini = false) = false :=
          decide_eq_false (by
            rintro ⟨c, hc, e⟩
            rw [hini c hc] at e
            exact absurd e (by decide))
        rw [hf, hfr0] at h7
        have h8 := hr_right (P := prog ι nd) (w := code ι M) (S := S) (I := .rgt false)
          (J := .chk) (j := h) (F := F7) rfl hj1
        refine ⟨m, F7, .head (ix h6) (.head (ix h7) (.single ?_)), ?_⟩
        · rw [hmv]; exact ix h8
        refine ⟨by rw [hmv]; omega, hR.2.1, fun i hi him c hc => ?_, fun i hi him => ?_⟩
        · dsimp only
          rw [hmv]
          by_cases hi1 : i = h + 1
          · subst hi1
            rw [hF7, Function.update_self, hB c hc, hini c hc, hF4',
              hR.2.2.1 (h + 1) hi him c hc, tape_ne t h g' hi (by omega)]
            simp only [show ¬ ((h : ℕ) + 1 = h) by omega, ↓reduceIte, hF4 c hc]
            rfl
          · by_cases hi0 : i = (h : ℕ)
            · subst hi0
              rw [hF7h c hc, tape_eq]
              simp only [show ¬ ((h : ℕ) = h + 1) by omega, ↓reduceIte]
            · rw [hF7o i hi0 hi1, hR.2.2.1 i hi him c hc, tape_ne t h g' hi hi0]
              simp only [hi0, hi1, ↓reduceIte]
        · obtain ⟨hz', ht'⟩ := hR.2.2.2 i hi him
          refine ⟨fun c hc => ?_, ?_⟩
          · rw [hF7o i (by omega) (by omega), hz' c hc]
          · dsimp only
            rw [tape_ne t h g' hi (by omega)]
            exact ht'
  | left =>
    have h6 := hr_ro (P := prog ι nd) (w := code ι M) (S := S) (I := .mvL) (j := h) (F := F4)
      rfl hh (fun _ _ _ => rfl)
    rw [mvL_f1 (F4 h) hhN hcm4] at h6
    by_cases h0 : (h : ℕ) = 0
    · rw [decide_eq_true h0] at h6
      simp only [↓reduceIte] at h6
      obtain ⟨F5, h3, hR5⟩ := fin_case S hR hh hot hF4
      have hmv : move h .left = h := by
        apply Fin.ext; simp only [move]; omega
      rw [hmv]
      exact ⟨m, F5, .head (ix h6) h3, hR5⟩
    · rw [decide_eq_false h0] at h6
      simp only [Bool.false_eq_true, ↓reduceIte] at h6
      have h7 := hr_left (P := prog ι nd) (w := code ι M) (S := S) (I := .lft) (J := .cpL)
        (j := h) (F := F4) rfl (by omega) hh
      have h8 := hr_copy (P := prog ι nd) (w := code ι M) (S := S) (I := .cpL) (j := h - 1)
        (F := F4) rfl (by omega)
      rw [show (h : ℕ) - 1 + 1 = h by omega] at h8
      obtain ⟨hA, hB⟩ := cpL_eff (M := M) (F4 (h - 1)) (F4 h)
      have hmv : ((move h .left : Fin _) : ℕ) = h - 1 := rfl
      have hF4' : F4 (h - 1) = F (h - 1) := hot _ (by omega)
      refine ⟨m, _, .head (ix h6) (.head (ix h7) (.single (ix h8))), ?_⟩
      refine ⟨by rw [hmv]; omega, hR.2.1, fun i hi him c hc => ?_, fun i hi him => ?_⟩
      · dsimp only
        rw [hmv]
        by_cases hi1 : i = h - 1
        · subst hi1
          rw [Function.update_of_ne (by omega), Function.update_self, hA c hc, hF4',
            hR.2.2.1 (h - 1) hi him c hc, tape_ne t h g' hi (by omega), hF4 c hc]
          simp only [show ¬ ((h : ℕ) - 1 = h) by omega, ↓reduceIte]
          rfl
        · by_cases hi0 : i = (h : ℕ)
          · subst hi0
            rw [Function.update_self, hB c hc, hF4 c hc, tape_eq]
            simp only [show ¬ ((h : ℕ) = h - 1) by omega, ↓reduceIte]
            rfl
          · rw [Function.update_of_ne hi0, Function.update_of_ne hi1, hot i hi0,
              hR.2.2.1 i hi him c hc, tape_ne t h g' hi hi0]
            simp only [hi0, hi1, ↓reduceIte]
      · obtain ⟨hz', ht'⟩ := hR.2.2.2 i hi him
        refine ⟨fun c hc => ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            hot i (by omega), hz' c hc]
        · dsimp only
          rw [tape_ne t h g' hi (by omega)]
          exact ht'


/-- **One move of `D`.** From `chk` in the head frame, when the state is not accepting, the
simulator reaches `chk` again, in the frame of the new head, representing the next
configuration. -/
theorem step_rep (S : ℕ) (hS : (code ι D.toNLBA).length + 2 ≤ nb (code ι D.toNLBA).length S)
    {cf cf' : Automata.LBA.Config Γ σ (code ι D.toNLBA).length} {m : ℕ} {F : ℕ → ℕ → Cw}
    (hR : Rep ι D.toNLBA cf m F) (hacc : cf.1 ∉ D.toNLBA.accept) (hN : D.toNLBA.Next cf cf') :
    ∃ m' F', Relation.ReflTransGen (SX ι false D.toNLBA S) ⟨.chk, cf.2.1, F⟩
        ⟨.chk, cf'.2.1, F'⟩ ∧ Rep ι D.toNLBA cf' m' F' := by
  classical
  obtain ⟨q, h, t⟩ := cf
  obtain ⟨q', g', d, hm, rfl⟩ := hN
  have hstep : D.step q (t h) = some (q', g', d) := hm
  have hh : (h : ℕ) < nb (code ι D.toNLBA).length S := by have := h.isLt; omega
  have hF := rep_head hR
  -- chk
  have h1 := hr_ro (P := prog ι false) (w := code ι D.toNLBA) (S := S) (I := .chk) (j := h)
    (F := F) rfl hh (fun _ _ _ => rfl)
  rw [chk_f1 hι (F h) q (fun c hc => by rw [hF c hc]; rfl), decide_eq_false hacc] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨F4, sr4, h2, hot, hF4⟩ := core hι S h hh F q (t h) hstep hF
  obtain ⟨m', F', h3, hR'⟩ := after_core hι S hS hR hot hF4
  exact ⟨m', F', .head (ix h1) (h2.trans h3), hR'⟩

/-- **An accepting state**: the simulator rejects. -/
theorem chk_rej (S : ℕ) (hS : (code ι M).length + 2 ≤ nb (code ι M).length S)
    {cf : Automata.LBA.Config Γ σ (code ι M).length} {m : ℕ} {F : ℕ → ℕ → Cw}
    (hR : Rep ι M cf m F) (hacc : cf.1 ∈ M.accept) :
    Relation.ReflTransGen (SX ι false M S) ⟨.chk, cf.2.1, F⟩ ⟨.rej, cf.2.1, F⟩ := by
  classical
  obtain ⟨q, h, t⟩ := cf
  have hh : (h : ℕ) < nb (code ι M).length S := by have := h.isLt; omega
  have hF := rep_head hR
  have h1 := hr_ro (P := prog ι false) (w := code ι M) (S := S) (I := .chk) (j := h) (F := F)
    rfl hh (fun _ _ _ => rfl)
  rw [chk_f1 hι (F h) q (fun c hc => by rw [hF c hc]; rfl), decide_eq_true hacc] at h1
  exact .single (ix h1)

/-- **No move**: the simulator accepts. -/
theorem chk_acc (S : ℕ) (hS : (code ι D.toNLBA).length + 2 ≤ nb (code ι D.toNLBA).length S)
    {cf : Automata.LBA.Config Γ σ (code ι D.toNLBA).length} {m : ℕ} {F : ℕ → ℕ → Cw}
    (hR : Rep ι D.toNLBA cf m F) (hacc : cf.1 ∉ D.toNLBA.accept)
    (hst : D.step cf.1 (cf.2.2 cf.2.1) = none) :
    ∃ F', Relation.ReflTransGen (SX ι false D.toNLBA S) ⟨.chk, cf.2.1, F⟩ ⟨.acc, cf.2.1, F'⟩ := by
  classical
  obtain ⟨q, h, t⟩ := cf
  have hh : (h : ℕ) < nb (code ι D.toNLBA).length S := by have := h.isLt; omega
  have hF := rep_head hR
  have h1 := hr_ro (P := prog ι false) (w := code ι D.toNLBA) (S := S) (I := .chk) (j := h)
    (F := F)
    rfl hh (fun _ _ _ => rfl)
  rw [chk_f1 hι (F h) q (fun c hc => by rw [hF c hc]; rfl), decide_eq_false hacc] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := hr_pass (P := prog ι false) (w := code ι D.toNLBA) (S := S) (I := .look) (j := h)
    (F := F)
    rfl hh
  rw [look_none (M := D.toNLBA) hι (F h) q (t h)
    (fun x hx => by change D.step q (t h) = some x at hx; simp [hst] at hx)
    (fun c hc => by rw [hF c hc]; rfl)
    (fun c hc => by rw [hF c hc]; rfl)] at h2
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  exact ⟨_, .head (ix h1) (.single (ix h2))⟩

/-- **The start**: the simulator sets up the initial configuration in frame `0`. -/
theorem boot_rep (S : ℕ) (hS : (code ι M).length + 2 ≤ nb (code ι M).length S) :
    ∃ F, Relation.ReflTransGen (SX ι nd M S) ⟨.boot, 0, fun _ _ => Cw.z⟩ ⟨.chk, 0, F⟩ ∧
      Rep ι M (M.init (code ι M)) 0 F := by
  have hP := two_le_PP Γ σ
  have h0 : 0 < nb (code ι M).length S := by omega
  set F0 : ℕ → ℕ → Cw := fun _ _ => Cw.z with hF0
  -- boot
  have h1 := hr_pass (P := prog ι nd) (w := code ι M) (S := S) (I := .boot) (j := 0) (F := F0)
    rfl h0
  set F1 := Function.update F0 0 (mix (o1 bootD ts0 (zN (code ι M)) (F0 0)) (F0 0)
    ((code ι M).length + 2)) with hF1
  have hF1z : ∀ c < (code ι M).length + 2, F1 0 c = cel 0 c false false false false false := by
    intro c hc
    rw [hF1, Function.update_self, boot_eff _ c hc]
    rfl
  -- the symbol `⊢`
  obtain ⟨F2, h2, hot2, hF2⟩ := init_seq hι S 0 h0 true F1 (i := 0) (by omega) _ hF1z
  simp only [↓reduceIte] at h2
  -- the start state
  have h3 := hr_pass (P := prog ι nd) (w := code ι M) (S := S) (I := .stS) (j := 0) (F := F2)
    rfl h0
  set F3 := Function.update F2 0 (mix (o1 (stSD ι) ts0 (zN (code ι M)) (F2 0)) (F2 0)
    ((code ι M).length + 2)) with hF3
  have hcS := cS_lt Γ M.start
  have hcSc := cS_comp Γ M.start
  have hF3z : ∀ c < (code ι M).length + 2, F3 0 c =
      cel 0 c (per ι M (eG (M.initTape (code ι M) ⟨0, by omega⟩)) c) false
        (decide (c = 1 + 0 * PP Γ σ + cS Γ M.start)) false (per ι M 0 c) := by
    intro c hc
    rw [hF3, Function.update_self, stS_eff hι _ c hc, hF2 c hc]
    rfl
  have hn4 := nS_ge (ι := ι) (M := M)
  obtain ⟨F4, h4, hot4, hF4⟩ := bc_loop hι S .fin 0 h0 (s := 0) (by omega)
    (PP Γ σ - 2 - cS Γ M.start) (cS Γ M.start) 0 F3 (by omega) (by omega)
    (fun c hc => by rw [hF3z c hc]; rfl) (fun c hc => by rw [hF3z c hc]; rfl)
  have h5 := hr_pass (P := prog ι nd) (w := code ι M) (S := S) (I := .fin) (j := 0) (F := F4)
    rfl h0
  refine ⟨_, .head (ix h1) (h2.trans (.head (ix h3) (h4.trans (.single (ix h5))))), le_rfl,
    by omega,
    fun i hi him c hc => ?_, fun i hi him => ⟨fun c hc => ?_, rfl⟩⟩
  · obtain rfl : i = 0 := by omega
    rw [Function.update_self, fin_eff _ c hc, hF4 c hc, hF3z c hc,
      show 0 + (PP Γ σ - 2 - cS Γ M.start) + 1 = eS M.start by omega]
    rfl
  · rw [Function.update_of_ne (by omega), hot4 i (by omega), hF3, Function.update_of_ne
      (by omega), hot2 i (by omega), hF1, Function.update_of_ne (by omega)]

end Sim

end Automata.Space.QuadSim
