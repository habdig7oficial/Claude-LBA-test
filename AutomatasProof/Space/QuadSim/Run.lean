/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.Eff

/-!
# The simulation half of the space hierarchy, part 6: loops

* `bc_loop`: the copy loop moves `bb` from offset `t` to offset `t + (P - 1 - o)`, where `o` is
  the offset of the source `sr`.
-/

namespace Automata.Space.QuadSim

open Automata.LBA (Dir NLBA)
open Automata.Space.BlockProg

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] {ι : Lt → α} {M : NLBA α Γ σ}

/-- The step relation of the simulator on the code of `M`. -/
abbrev SR (ι : Lt → α) (nd : Bool) (M : NLBA α Γ σ) (S : ℕ) := HR (prog ι nd) (code ι M) S

/-- **An internal step**: a step not out of `sel`, the only instruction where the
nondeterministic simulator branches. -/
def SX (ι : Lt → α) (nd : Bool) (M : NLBA α Γ σ) (S : ℕ) (a b : HS Cw SI) : Prop :=
  SR ι nd M S a b ∧ a.ins ≠ .sel

variable {nd : Bool}

/-- A step out of an instruction other than `sel` is internal. -/
theorem ix {S : ℕ} {a b : HS Cw SI} (h : SR ι nd M S a b)
    (ha : a.ins ≠ .sel := by simp [Ret.ins, mvRet]) :
    SX ι nd M S a b := ⟨h, ha⟩

/-- Internal runs are runs. -/
theorem sx_sr {S : ℕ} {a b : HS Cw SI} (h : Relation.ReflTransGen (SX ι nd M S) a b) :
    Relation.ReflTransGen (SR ι nd M S) a b :=
  Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ h

section Loop

variable (hι : Function.Injective ι)
include hι

/-- **The copy loop.** With the source on offset `o` of segment `s` and `bb` periodic at `t`,
the loop runs `P - 1 - o` passes and leaves `bb` periodic at `t + (P - 1 - o)`, the source on
the last cell of segment `s`, and the other tracks and frames alone. -/
theorem bc_loop (S : ℕ) (r : Ret) (j : ℕ) (hj : j < nb (code ι M).length S) {s : ℕ}
    (hs : s < nS ι M) :
    ∀ d o t (F : ℕ → ℕ → Cw), o + d + 2 = PP Γ σ → t + d + 2 ≤ PP Γ σ →
      (∀ c < (code ι M).length + 2, (F j c).sr = decide (c = 1 + s * PP Γ σ + o)) →
      (∀ c < (code ι M).length + 2, (F j c).bb = per ι M t c) →
      ∃ F', Relation.ReflTransGen (SX ι nd M S) ⟨.bc r, j, F⟩ ⟨r.ins, j, F'⟩ ∧
        (∀ j', j' ≠ j → F' j' = F j') ∧
        ∀ c < (code ι M).length + 2, F' j c =
          { F j c with sr := decide (c = 1 + s * PP Γ σ + (o + d + 1)),
                       bb := per ι M (t + d + 1) c } := by
  intro d
  induction d with
  | zero =>
    intro o t F ho ht hsr hbb
    obtain ⟨he, hf⟩ := bc_eff hι (F j) hs (by omega) (by omega) hsr hbb
    have h1 := hr_pass (P := prog ι nd) (w := code ι M) (S := S) (I := .bc r) (j := j) (F := F)
      rfl hj
    rw [hf, show decide (o + 2 = PP Γ σ) = true by simp; omega] at h1
    simp only [↓reduceIte] at h1
    refine ⟨_, .single (ix h1), fun j' hj' => Function.update_of_ne hj' _ _, fun c hc => ?_⟩
    rw [Function.update_self, he c hc]
  | succ d ih =>
    intro o t F ho ht hsr hbb
    obtain ⟨he, hf⟩ := bc_eff hι (F j) hs (by omega) (by omega) hsr hbb
    have h1 := hr_pass (P := prog ι nd) (w := code ι M) (S := S) (I := .bc r) (j := j) (F := F)
      rfl hj
    rw [hf, show decide (o + 2 = PP Γ σ) = false by simp; omega] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    set F1 := Function.update F j (mix (o1 (bcD ι) ts0 (zN (code ι M)) (F j)) (F j)
      ((code ι M).length + 2)) with hF1
    have hF1j : ∀ c < (code ι M).length + 2, F1 j c =
        { F j c with sr := decide (c = 1 + s * PP Γ σ + (o + 1)), bb := per ι M (t + 1) c } :=
      fun c hc => by rw [hF1, Function.update_self, he c hc]
    obtain ⟨F', h2, hot, hF'⟩ := ih (o + 1) (t + 1) F1 (by omega) (by omega)
      (fun c hc => by rw [hF1j c hc])
      (fun c hc => by rw [hF1j c hc])
    refine ⟨F', .head (ix h1) h2, fun j' hj' => (hot j' hj').trans (Function.update_of_ne hj' _ _),
      fun c hc => ?_⟩
    rw [hF' c hc, hF1j c hc]
    simp only [show o + 1 + d + 1 = o + (d + 1) + 1 by omega,
      show t + 1 + d + 1 = t + (d + 1) + 1 by omega]

end Loop

end Automata.Space.QuadSim
