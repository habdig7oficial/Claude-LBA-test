/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.Sim
import AutomatasProof.Space.QuadSim.Diag
import AutomatasProof.Space.Savitch.Main
import AutomatasProof.Space.ToLBA

/-!
# The simulation half of the space hierarchy, part 12: the theorem

The **quadratic diagonal language** `QDiag ι` is the language of the simulator `sim ι` with
`9n²` work cells. It lies in `DSPACE(n²)` by construction (`qdiag_dspace`, by tape compression).
On the code of a DLBA `M` that halts on it, the simulator runs `M` and answers the opposite of
`M` (`sim_correct`). So `QDiag ι` is not deterministic context-sensitive (`qdiag_not_dcsl`),
and **`DSPACE(n²) ⊄ DSPACE(n)`** (`dspace_sq_not_subset`), for every alphabet into which the
code alphabet `Lt` injects.
-/

namespace Automata.Space.QuadSim

open Automata.LBA (DLBA DCSL NLBA)
open Automata.Space.BlockProg
open Automata.Space.SavitchTM (det_to_end det_stuck_eq)

variable {α : Type}

/-- **The quadratic diagonal language**: what the simulator accepts with `9n²` work cells. -/
noncomputable def QDiag (ι : Lt → α) : Set (List α) := (sim ι).lang (fun n => (8 + 1) * (n * n))

/-- `QDiag ι` is decided in space `n²`. -/
theorem qdiag_dspace (ι : Lt → α) : QDiag ι ∈ DSPACE α (fun n => n * n) :=
  Compress.dspace_compress_gen α 8 (fun n => n * n) ⟨_, _, inferInstance, inferInstance, sim ι, rfl⟩

variable {Γ σ : Type} [Fintype Γ] [Fintype σ] {ι : Lt → α} {M : DLBA α Γ σ}

section Run

variable (hι : Function.Injective ι)
include hι

/-- **The run of the simulator follows the run of `M`**: every configuration that `M` reaches
is represented at some `chk`, unless the simulator has rejected at an accepting state. -/
theorem run_claim (S : ℕ) (hS : (code ι M.toNLBA).length + 2 ≤ nb (code ι M.toNLBA).length S) :
    ∀ c, Relation.ReflTransGen M.toNLBA.Next (M.toNLBA.init (code ι M.toNLBA)) c →
      (∃ m F, Relation.ReflTransGen (SX ι false M.toNLBA S) ⟨.boot, 0, fun _ _ => Cw.z⟩
          ⟨.chk, c.2.1, F⟩ ∧
        Rep ι M.toNLBA c m F) ∨
      ((∃ z : HS Cw SI,
          Relation.ReflTransGen (SX ι false M.toNLBA S) ⟨.boot, 0, fun _ _ => Cw.z⟩ z ∧
          z.ins = .rej) ∧
        ∃ c', Relation.ReflTransGen M.toNLBA.Next (M.toNLBA.init (code ι M.toNLBA)) c' ∧
          c'.1 ∈ M.accept) := by
  intro c hc
  induction hc with
  | refl =>
    obtain ⟨F, h, hR⟩ := boot_rep hι S hS
    exact Or.inl ⟨0, F, h, hR⟩
  | @tail b c' hab hbc ih =>
    rcases ih with ⟨m, F, hrun, hR⟩ | ⟨hz, hacc⟩
    · by_cases ha : b.1 ∈ M.accept
      · exact Or.inr ⟨⟨_, hrun.trans (chk_rej hι S hS hR ha), rfl⟩, _, hab, ha⟩
      · obtain ⟨m', F', h', hR'⟩ := step_rep hι S hS hR ha hbc
        exact Or.inl ⟨m', F', hrun.trans h', hR'⟩
    · exact Or.inr ⟨hz, hacc⟩

/-- **Correctness of the simulator**: on the code of a DLBA that halts on it, the simulator
accepts exactly when the DLBA does not. -/
theorem sim_correct (hH : Halts M (code ι M.toNLBA)) (S : ℕ)
    (hS : (code ι M.toNLBA).length + 2 ≤ nb (code ι M.toNLBA).length S) :
    (sim ι).toNTM.AcceptsIn (code ι M.toNLBA) S ↔ code ι M.toNLBA ∉ M.accepts := by
  classical
  have hn := code_pos ι M.toNLBA
  -- the run reaches a final instruction
  have hend : ∃ z : HS Cw SI,
      Relation.ReflTransGen (SX ι false M.toNLBA S) ⟨.boot, 0, fun _ _ => Cw.z⟩ z ∧
      z.ins = if code ι M.toNLBA ∈ M.accepts then .rej else .acc := by
    by_cases hA : code ι M.toNLBA ∈ M.accepts
    · obtain ⟨c, hc, hca⟩ := id hA
      rcases run_claim hι S hS c hc with ⟨m, F, hrun, hR⟩ | ⟨⟨z, hz, hzi⟩, -⟩
      · exact ⟨_, hrun.trans (chk_rej hι S hS hR hca), by simp only [hA, ↓reduceIte]⟩
      · refine ⟨z, hz, ?_⟩
        simp only [hzi, hA, ↓reduceIte]
    · obtain ⟨ce, hce, hst⟩ := hH
      rcases run_claim hι S hS ce hce with ⟨m, F, hrun, hR⟩ | ⟨-, c', hc', hca'⟩
      · have hna : ce.1 ∉ M.accept := fun h => hA ⟨ce, hce, h⟩
        have hnone : M.step ce.1 (ce.2.2 ce.2.1) = none := by
          rcases hs : M.step ce.1 (ce.2.2 ce.2.1) with _ | ⟨q', g', d⟩
          · rfl
          · exact absurd ⟨q', g', d, hs, rfl⟩ (hst _)
        obtain ⟨F', h'⟩ := chk_acc hι S hS hR hna hnone
        exact ⟨_, hrun.trans h', by simp [hA]⟩
      · exact absurd ⟨c', hc', hca'⟩ hA
  obtain ⟨z, hrun, hzi⟩ := hend
  -- the run is deterministic and ends in `z`
  have hfun : ∀ x y y', SR ι false M.toNLBA S x y → SR ι false M.toNLBA S x y' → y = y' :=
    fun x y y' h h' => Option.some.inj (h.symm.trans h')
  have hstopI : ∀ x : HS Cw SI, (x.ins = .acc ∨ x.ins = .rej) →
      hstep (prog ι false) (code ι M.toNLBA) S x = none := by
    rintro ⟨I, j, F⟩ (h | h) <;> (simp only at h; subst h; simp [hstep, prog])
  have hzI : z.ins = .acc ∨ z.ins = .rej := by
    rw [hzi]; split_ifs <;> simp
  have hzs : ∀ y, ¬ SR ι false M.toNLBA S z y := fun y h => by
    simp [SR, HR, hstopI z hzI] at h
  have hdet := det_to_end hfun (sx_sr hrun) hzs
  have hacc : (sim ι).toNTM.AcceptsIn (code ι M.toNLBA) S ↔
      ∃ d, Relation.ReflTransGen (HR (prog ι false) (code ι M.toNLBA) S) (d0 .boot Cw.z) d ∧
        d.ins ∈ ({.acc} : Set SI) := by
    refine accepts_iff (prog ι false) .boot false Cw.z {.acc} (code ι M.toNLBA) S hn (by omega) ?_
    intro d hd hnone
    have hdz : d = z := det_stuck_eq (hdet d hd) fun y h => by simp [SR, HR, hnone] at h
    rw [hdz]
    rcases hzI with h | h <;> (rw [h]; rfl)
  rw [hacc]
  constructor
  · rintro ⟨d, hd, hdi⟩
    rw [Set.mem_singleton_iff] at hdi
    have hdz : d = z := det_stuck_eq (hdet d hd) fun y h => by
      simp [SR, HR, hstopI d (Or.inl hdi)] at h
    intro hA
    rw [hdz, hzi] at hdi
    simp only [hA, ↓reduceIte] at hdi
    exact absurd hdi (by decide)
  · intro hA
    refine ⟨z, sx_sr hrun, ?_⟩
    rw [hzi]
    simp only [hA, ↓reduceIte]
    rfl

end Run

/-- The space bound: `(n + 2)² ≤ 9n²` for `n ≥ 1`. -/
theorem space_ok {n : ℕ} (hn : 1 ≤ n) : n + 2 ≤ nb n ((8 + 1) * (n * n)) := by
  simp only [nb]
  rw [Nat.le_div_iff_mul_le (by omega)]
  nlinarith

/-- **The quadratic diagonal language is not deterministic context-sensitive.** -/
theorem qdiag_not_dcsl (hι : Function.Injective ι) : QDiag ι ∉ DCSL α :=
  not_dcsl_of_diag ι fun _ _ _ _ M hH =>
    sim_correct hι hH _ (space_ok (code_pos ι M.toNLBA))

/-- **`DSPACE(n²) ⊄ DSPACE(n)`**, for every alphabet into which `Lt` injects. -/
theorem dspace_sq_not_subset (hι : Function.Injective ι) :
    ¬ DSPACE α (fun n => n * n) ⊆ DSPACE α (fun n => n) := by
  intro hs
  exact qdiag_not_dcsl hι (by rw [dcsl_eq_dspace]; exact hs (qdiag_dspace ι))

end Automata.Space.QuadSim
