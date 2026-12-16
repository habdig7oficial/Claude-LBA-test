/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.Sim

/-!
# The nondeterministic simulator, part 1: choosing a move

In the head frame the state track is periodic: every segment has one state mark. The
nondeterministic simulator chooses a move of `M` by erasing state marks in the `ent` segments:

* `drop` erases the first remaining mark: after `k` drops, the marks of the moves `0, …, k-1`
  are gone (`dk k`, `drop_eff`); with no mark left, it reports so (`drop_none`);
* `sel` keeps the first remaining mark and erases the others: after `k` drops, only the mark of
  move `k` is left (`kk k`, `keep_eff`).

Then `look` sees exactly one candidate move.
-/

namespace Automata.Space.QuadSim

open Automata.LBA (Dir NLBA)
open Automata.Space.BlockProg

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] {ι : Lt → α} {M : NLBA α Γ σ}

/-! ## The passes, cell by cell -/

variable (ι) in
/-- Is the letter on the input tape a letter of an `ent` segment? -/
noncomputable def isEnt (z : InSym α) : Bool :=
  match dl ι z with
  | some l => decide (l.k = .ent)
  | none => false

theorem dropD_f1 (s : TS) (z : InSym α) (x : Cw) :
    (dropD ι s z x).1.f1 = (s.f1 || (isEnt ι z && x.st)) := by
  unfold dropD isEnt
  rcases dl ι z with _ | l
  · simp
  · by_cases h1 : l.k = .ent <;> by_cases h2 : x.st = true <;> by_cases h3 : s.f1 = true <;>
      simp_all

theorem dropD_out (s : TS) (z : InSym α) (x : Cw) :
    (dropD ι s z x).2 = { x with st := x.st && (!isEnt ι z || s.f1) } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := x
  unfold dropD isEnt
  rcases dl ι z with _ | l
  · simp
  · by_cases h1 : l.k = .ent <;> by_cases h2 : a4 = true <;> by_cases h3 : s.f1 = true <;>
      simp_all

theorem keepD_f1 (s : TS) (z : InSym α) (x : Cw) :
    (keepD ι s z x).1.f1 = (s.f1 || (isEnt ι z && x.st)) := by
  unfold keepD isEnt
  rcases dl ι z with _ | l
  · simp
  · by_cases h1 : l.k = .ent <;> by_cases h2 : x.st = true <;> by_cases h3 : s.f1 = true <;>
      simp_all

theorem keepD_out (s : TS) (z : InSym α) (x : Cw) :
    (keepD ι s z x).2 = { x with st := x.st && (!isEnt ι z || !s.f1) } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := x
  unfold keepD isEnt
  rcases dl ι z with _ | l
  · simp
  · by_cases h1 : l.k = .ent <;> by_cases h2 : a4 = true <;> by_cases h3 : s.f1 = true <;>
      simp_all

variable (ι M) in
/-- A cell of an `ent` segment with a state mark. -/
noncomputable def entMk (b : ℕ → Cw) (c : ℕ) : Bool := isEnt ι (zN (code ι M) c) && (b c).st

theorem drop_sc (b : ℕ → Cw) (k : ℕ) :
    (sc1 (dropD ι) ts0 (zN (code ι M)) b k).f1 = decide (∃ c < k, entMk ι M b c = true) := by
  have h := sc1_or (dropD ι) ts0 (zN (code ι M)) b TS.f1 (entMk ι M b)
    (fun k => dropD_f1 _ _ _) k
  rw [h]
  rfl

theorem keep_sc (b : ℕ → Cw) (k : ℕ) :
    (sc1 (keepD ι) ts0 (zN (code ι M)) b k).f1 = decide (∃ c < k, entMk ι M b c = true) := by
  have h := sc1_or (keepD ι) ts0 (zN (code ι M)) b TS.f1 (entMk ι M b)
    (fun k => keepD_f1 _ _ _) k
  rw [h]
  rfl

/-! ## The masks -/

/-- Segments whose state mark is left after `k` drops: the header and the moves from `k` on. -/
noncomputable def dk (k s : ℕ) : Bool := decide (s < eB) || decide (eB + k ≤ s)

/-- Segments whose state mark `sel` keeps after `k` drops: the header and move `k`. -/
noncomputable def kk (k s : ℕ) : Bool := decide (s < eB) || decide (s = eB + k)

theorem dk_zero (s : ℕ) : dk 0 s = true := by
  simp only [dk, Nat.add_zero, Bool.or_eq_true, decide_eq_true_eq]; omega

theorem seg_div {s o : ℕ} (ho : o < PP Γ σ) : (1 + s * PP Γ σ + o - 1) / PP Γ σ = s := by
  rw [show 1 + s * PP Γ σ + o - 1 = s * PP Γ σ + o by omega, div_col ho]

section Mask

variable (hι : Function.Injective ι)
include hι

/-- The marked `ent` cells after `k` drops: offset `eS q` of the segments of moves `≥ k`. -/
theorem entMk_iff (b : ℕ → Cw) (q : σ) (k : ℕ)
    (hst : ∀ c < (code ι M).length + 2,
      (b c).st = (per ι M (eS q) c && dk k ((c - 1) / PP Γ σ)))
    (c : ℕ) (hc : c < (code ι M).length + 2) :
    entMk ι M b c = true ↔ ∃ s, eB + k ≤ s ∧ s < nS ι M ∧ c = 1 + s * PP Γ σ + eS q := by
  have hq := eS_lt Γ q
  rcases col_cases c hc with rfl | rfl | ⟨s, o, hs, ho, rfl⟩
  · simp only [entMk, zN_zero, isEnt, dl_lend, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨s, -, -, h⟩; omega
  · simp only [entMk, zN_end, isEnt, dl_rend, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨s, -, hs, h⟩
    have := col_lt (ι := ι) (M := M) hs (show eS q < PP Γ σ by omega)
    omega
  · rw [entMk, hst _ hc, per_mid ι M hs ho, seg_div ho, zN_mid ι M hs ho]
    simp only [isEnt, dl_sym hι, ltAt]
    have hk := k_ent (ι := ι) (M := M) hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, hk, dk, Bool.or_eq_true]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨s, by omega, hs, by rw [h2]⟩
    · rintro ⟨s', h1, h2, h3⟩
      obtain ⟨rfl, rfl⟩ := col_inj ho (show eS q < PP Γ σ by omega) h3
      refine ⟨by have := eB_eq; omega, rfl, Or.inr h1⟩

/-- A marked `ent` cell before column `c` exists iff the first one, of move `k`, is before it. -/
theorem entMk_before (b : ℕ → Cw) (q : σ) (k : ℕ)
    (hst : ∀ c < (code ι M).length + 2,
      (b c).st = (per ι M (eS q) c && dk k ((c - 1) / PP Γ σ)))
    (c : ℕ) (hc : c ≤ (code ι M).length + 2) :
    (∃ c' < c, entMk ι M b c' = true) ↔
      eB + k < nS ι M ∧ 1 + (eB + k) * PP Γ σ + eS q < c := by
  have hq := eS_lt Γ q
  constructor
  · rintro ⟨c', hc', h⟩
    obtain ⟨s, h1, h2, rfl⟩ := (entMk_iff hι b q k hst c' (by omega)).1 h
    have : (eB + k) * PP Γ σ ≤ s * PP Γ σ := Nat.mul_le_mul_right _ h1
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, (entMk_iff hι b q k hst _ (by omega)).2 ⟨eB + k, le_rfl, h1, rfl⟩⟩

omit hι in
/-- The column order of the state marks follows the segment order. -/
theorem mk_lt {q : σ} {s s' : ℕ} :
    1 + s * PP Γ σ + eS q < 1 + s' * PP Γ σ + eS q ↔ s < s' := by
  have hP := two_le_PP Γ σ
  constructor
  · intro h
    by_contra h'
    have : s' * PP Γ σ ≤ s * PP Γ σ := Nat.mul_le_mul_right _ (by omega)
    omega
  · intro h
    have : s * PP Γ σ < s' * PP Γ σ := Nat.mul_lt_mul_of_pos_right h (by omega)
    omega

/-! ## The effects -/

/-- **`drop`**, with move `k` left: it erases the mark of move `k`. -/
theorem drop_eff (b : ℕ → Cw) (q : σ) (k : ℕ) (hk : k < (ents M).length)
    (hst : ∀ c < (code ι M).length + 2,
      (b c).st = (per ι M (eS q) c && dk k ((c - 1) / PP Γ σ))) :
    (sc1 (dropD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)).f1 = true ∧
    ∀ c < (code ι M).length + 2,
      mix (o1 (dropD ι) ts0 (zN (code ι M)) b) b ((code ι M).length + 2) c =
        { b c with st := per ι M (eS q) c && dk (k + 1) ((c - 1) / PP Γ σ) } := by
  have hq := eS_lt Γ q
  have hnS : eB + k < nS ι M := by rw [nS_eq]; omega
  have hcl := col_lt (ι := ι) (M := M) hnS (show eS q < PP Γ σ by omega)
  refine ⟨?_, fun c hc => ?_⟩
  · rw [drop_sc, decide_eq_true_iff, entMk_before hι b q k hst _ le_rfl]
    exact ⟨hnS, by omega⟩
  · rw [mix_at hc]
    change (dropD ι _ _ _).2 = _
    rw [dropD_out, drop_sc, hst c hc]
    simp only [entMk_before hι b q k hst c (by omega)]
    refine congrArg (fun v : Bool => ({ b c with st := v } : Cw)) ?_
    rcases col_cases c hc with rfl | rfl | ⟨s, o, hs, ho, rfl⟩
    · simp [per_zero]
    · simp [per_end]
    · rw [per_mid ι M hs ho, seg_div ho, zN_mid ι M hs ho]
      simp only [isEnt, dl_sym hι, ltAt]
      have hk' := k_ent (ι := ι) (M := M) hs
      by_cases ho' : o = eS q
      · subst ho'
        simp only [mk_lt]
        apply Bool.eq_iff_iff.2
        simp only [hk', dk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, true_and]
        omega
      · simp [ho']

/-- **`drop`**, with no move left: it reports so. -/
theorem drop_none (b : ℕ → Cw) (q : σ) (k : ℕ) (hk : (ents M).length ≤ k)
    (hst : ∀ c < (code ι M).length + 2,
      (b c).st = (per ι M (eS q) c && dk k ((c - 1) / PP Γ σ))) :
    (sc1 (dropD ι) ts0 (zN (code ι M)) b ((code ι M).length + 2)).f1 = false := by
  rw [drop_sc, decide_eq_false_iff_not, entMk_before hι b q k hst _ le_rfl, nS_eq]
  omega

/-- **`sel`**: after `k` drops, it keeps the mark of move `k` only. -/
theorem keep_eff (b : ℕ → Cw) (q : σ) (k : ℕ)
    (hst : ∀ c < (code ι M).length + 2,
      (b c).st = (per ι M (eS q) c && dk k ((c - 1) / PP Γ σ))) :
    ∀ c < (code ι M).length + 2,
      mix (o1 (keepD ι) ts0 (zN (code ι M)) b) b ((code ι M).length + 2) c =
        { b c with st := per ι M (eS q) c && kk k ((c - 1) / PP Γ σ) } := by
  have hq := eS_lt Γ q
  intro c hc
  rw [mix_at hc]
  change (keepD ι _ _ _).2 = _
  rw [keepD_out, keep_sc, hst c hc]
  simp only [entMk_before hι b q k hst c (by omega)]
  refine congrArg (fun v : Bool => ({ b c with st := v } : Cw)) ?_
  rcases col_cases c hc with rfl | rfl | ⟨s, o, hs, ho, rfl⟩
  · simp [per_zero]
  · simp [per_end]
  · rw [per_mid ι M hs ho, seg_div ho, zN_mid ι M hs ho]
    simp only [isEnt, dl_sym hι, ltAt]
    have hk' := k_ent (ι := ι) (M := M) hs
    by_cases ho' : o = eS q
    · subst ho'
      simp only [mk_lt]
      apply Bool.eq_iff_iff.2
      simp only [hk', dk, kk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not, true_and, not_and, not_lt]
      omega
    · simp [ho']

end Mask

end Automata.Space.QuadSim
