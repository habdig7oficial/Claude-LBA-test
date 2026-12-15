/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.Src

/-!
# The simulation half of the space hierarchy, part 9: cell passes and copies

The passes `boot`, `iFin`, `fin`, `mid` work cell by cell. The copies `cpR`, `cpL` hand the state
to the next or the previous frame; `cpR` also sets up the column marker of a fresh frame and
reports whether the frame was fresh.
-/

namespace Automata.Space.QuadSim

open Automata.LBA (Dir DLBA)
open Automata.Space.BlockProg

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] {ι : Lt → α} {M : DLBA α Γ σ}

/-! ## Cell passes -/

theorem boot_eff (b : ℕ → Cw) (c : ℕ) (hc : c < (code ι M).length + 2) :
    mix (o1 bootD ts0 (zN (code ι M)) b) b ((code ι M).length + 2) c =
      { b c with ini := true, cm := decide (c = 0) } := by
  rw [pt_eff (f := fun z x => { x with ini := true, cm := z.isLend }) (fun _ _ _ => rfl) b hc]
  have h := zN_isLend (code ι M) (a := c) (by omega)
  simp only
  congr 1
  exact Bool.eq_iff_iff.2 (h.trans decide_eq_true_iff.symm)

theorem iFin_eff (b : ℕ → Cw) (c : ℕ) (hc : c < (code ι M).length + 2) :
    mix (o1 iFinD ts0 (zN (code ι M)) b) b ((code ι M).length + 2) c =
      { b c with sy := (b c).bb, sr := false, bb := false } :=
  pt_eff (f := fun _ x => { x with sy := x.bb, sr := false, bb := false }) (fun _ _ _ => rfl) b hc

theorem fin_eff (b : ℕ → Cw) (c : ℕ) (hc : c < (code ι M).length + 2) :
    mix (o1 finD ts0 (zN (code ι M)) b) b ((code ι M).length + 2) c =
      { b c with st := (b c).bb, sr := false, sq := false, bb := false } :=
  pt_eff (f := fun _ x => { x with st := x.bb, sr := false, sq := false, bb := false })
    (fun _ _ _ => rfl) b hc

theorem mid_eff (hι : Function.Injective ι) (b : ℕ → Cw) (c : ℕ)
    (hc : c < (code ι M).length + 2) :
    mix (o1 (midD ι) ts0 (zN (code ι M)) b) b ((code ι M).length + 2) c =
      { b c with sy := (b c).bb, sr := (b c).sq, sq := false, bb := per ι M 0 c } := by
  rw [pt_eff (f := fun z x => { x with
    sy := x.bb
    sr := x.sq
    sq := false
    bb := match dl ι z with | some b => b.fst | none => false }) (fun _ _ _ => rfl) b hc]
  have h := fst_per (ι := ι) (M := M) hι c hc
  simp only [lc] at h
  exact congrArg (fun v => ({ b c with sy := (b c).bb, sr := (b c).sq, sq := false, bb := v } :
    Cw)) h

/-! ## Copies -/

/-- **`cpR`**: the state goes up one frame; a fresh frame gets its column marker. -/
theorem cpR_eff (a b : ℕ → Cw) (h : ℕ)
    (hcm : ∀ c < (code ι M).length + 2, (a c).cm = decide (c = h)) :
    (∀ c < (code ι M).length + 2, mix (oA cpRD ts0 a b) a ((code ι M).length + 2) c =
      { a c with st := false, sr := false, bb := false }) ∧
    (∀ c < (code ι M).length + 2, mix (oB cpRD ts0 a b) b ((code ι M).length + 2) c =
      { b c with
        st := (a c).bb
        ini := true
        cm := if (b c).ini then (b c).cm else decide (c = h + 1) }) ∧
    (sc2 cpRD ts0 a b ((code ι M).length + 2)).f1 =
      decide (∃ c < (code ι M).length + 2, (b c).ini = false) := by
  have hp3 : ∀ c < (code ι M).length + 2, (sc2 cpRD ts0 a b c).p3 = decide (c = h + 1) := by
    intro c hc
    rcases Nat.eq_zero_or_pos c with rfl | h0
    · change false = _; simp
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      change (a c').cm = _
      rw [hcm c' (by omega)]
      simp
  refine ⟨fun c hc => by rw [mix_at hc]; rfl, fun c hc => ?_, ?_⟩
  · rw [mix_at hc]
    change ({ b c with
      st := (a c).bb
      ini := true
      cm := if (b c).ini then (b c).cm else (sc2 cpRD ts0 a b c).p3 } : Cw) = _
    rw [hp3 c hc]
  · have key : ∀ k, (sc2 cpRD ts0 a b k).f1 = decide (∃ c < k, (b c).ini = false) := by
      intro k
      induction k with
      | zero => change false = _; simp
      | succ k ih =>
        change ((sc2 cpRD ts0 a b k).f1 || !(b k).ini) = _
        rw [ih]
        apply Bool.eq_iff_iff.2
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        constructor
        · rintro (⟨c, hc, h⟩ | h)
          · exact ⟨c, by omega, h⟩
          · exact ⟨k, by omega, h⟩
        · rintro ⟨c, hc, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
          · exact Or.inl ⟨c, hc, h⟩
          · exact Or.inr h
    exact key _

/-- **`cpL`** (from the frame below): the state goes down one frame. -/
theorem cpL_eff (a b : ℕ → Cw) :
    (∀ c < (code ι M).length + 2, mix (oA cpLD ts0 a b) a ((code ι M).length + 2) c =
      { a c with st := (b c).bb }) ∧
    (∀ c < (code ι M).length + 2, mix (oB cpLD ts0 a b) b ((code ι M).length + 2) c =
      { b c with st := false, sr := false, bb := false }) :=
  ⟨fun c hc => by rw [mix_at hc]; rfl, fun c hc => by rw [mix_at hc]; rfl⟩

/-! ## The letters of the code -/

theorem zN_code {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ (code ι M).length) :
    zN (code ι M) i = .sym ((code ι M)[i - 1]'(by omega)) := by
  simp only [zN, show i < (code ι M).length + 2 by omega, ↓reduceDIte, inputAt,
    show (i : ℕ) ≠ 0 by omega, show i - 1 < (code ι M).length by omega]
  rfl

theorem code_get {i : ℕ} (h : i < (code ι M).length) :
    (code ι M)[i] = ι ((codeL ι M)[i]'(by rw [code, List.length_map] at h; exact h)) := by
  simp [code]

/-- The letter of a column of the code. -/
theorem lc_code (hι : Function.Injective ι) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ (code ι M).length) :
    ∃ b, lc ι M i = some b ∧ (code ι M)[i - 1]'(by omega) = ι b :=
  ⟨_, by rw [lc, zN_code h1 h2, code_get, dl_sym hι], code_get _⟩

end Automata.Space.QuadSim
