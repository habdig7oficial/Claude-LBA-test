/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.Savitch.Prog
import AutomatasProof.Space.Compress

/-!
# Savitch as a machine, part 3: `NSPACE(n) ⊆ DSPACE(n²)`

The block program of `Savitch/Prog.lean`, compiled by `BlockProg.dtm`, is a deterministic
machine. On an input of length `n ≥ 1` it uses `L + 1` frames of `n + 2` cells, where the top
level `L = (n + 2)·K` (with `K = |Cel| + 1`) is large enough that `2^(L-1)` steps cover every
configuration. This is `O(n²)` cells, and linear compression brings the constant down to `1`.

* `sav_accepts` — the machine accepts `w` iff `M` does;
* `nspace_subset_dspace_sq` — **Savitch's theorem**, `NSPACE(n) ⊆ DSPACE(n²)`.
-/

namespace Automata.Space.SavitchTM

open Automata.Space.BlockProg

/-! ## Deterministic runs -/

section Det

variable {X : Type} {r : X → X → Prop}

/-- In a deterministic system, every state reached on the way to a stuck state `z` still
leads to `z`. -/
theorem det_to_end (hfun : ∀ a b c, r a b → r a c → b = c) {x z : X}
    (hz : Relation.ReflTransGen r x z) (hstop : ∀ b, ¬ r z b) :
    ∀ d, Relation.ReflTransGen r x d → Relation.ReflTransGen r d z := by
  intro d hd
  induction hd with
  | refl => exact hz
  | tail _ hbc ih =>
    rcases Relation.ReflTransGen.cases_head ih with h | ⟨c', hc, hcz⟩
    · subst h; exact absurd hbc (hstop _)
    · rwa [hfun _ _ _ hbc hc]

/-- A stuck state that leads to `z` is `z`. -/
theorem det_stuck_eq {d z : X} (hdz : Relation.ReflTransGen r d z) (hd : ∀ b, ¬ r d b) :
    d = z := by
  rcases Relation.ReflTransGen.cases_head hdz with h | ⟨c, hc, _⟩
  · exact h
  · exact absurd hc (hd c)

end Det

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ]

/-! ## The machine -/

/-- The number of level digits per cell. -/
noncomputable def kS (Γ σ : Type) [Fintype Γ] [Fintype σ] : ℕ := Fintype.card (Cel Γ σ) + 1

open Classical in
/-- **The Savitch machine** for `M`. -/
noncomputable def sav (M : NTM α Γ σ) :
    DTM α (W (Cw Γ σ (kS Γ σ))) (Q (Cw Γ σ (kS Γ σ)) (TS Γ σ) SI) :=
  dtm (prog M (kS Γ σ)) .init (decide (M.AcceptsIn [] 0)) (dfltW M (kS Γ σ)) {.acc}

/-- `2^(L-1)` covers all vertices. -/
theorem card_le_pow (n : ℕ) :
    Fintype.card (V Γ σ n) ≤ 2 ^ ((n + 2) * kS Γ σ - 1) := by
  set c := Fintype.card (Cel Γ σ)
  have hV : Fintype.card (V Γ σ n) = c ^ (n + 2) := by simp [c]
  rw [hV]
  calc c ^ (n + 2) ≤ (2 ^ c) ^ (n + 2) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2 ^ (c * (n + 2)) := by rw [← pow_mul]
    _ ≤ 2 ^ ((n + 2) * kS Γ σ - 1) := by
      apply Nat.pow_le_pow_right (by norm_num)
      have h : (n + 2) * kS Γ σ = c * (n + 2) + (n + 2) := by simp only [kS, c]; ring
      omega

open Classical in
/-- Savitch's search finds exactly the accepting runs. -/
theorem search_iff (M : NTM α Γ σ) (w : List α) :
    (∃ t : V Γ σ w.length, (t 0).st ∈ M.accept ∧
      Savitch.savitch (EV M w) ((w.length + 2) * kS Γ σ - 1)
        (toV (enc (M.init w w.length))) t = true) ↔ M.AcceptsIn w w.length := by
  have hW : ∀ t, Savitch.savitch (EV M w) ((w.length + 2) * kS Γ σ - 1)
      (toV (enc (M.init w w.length))) t = true ↔
      Relation.ReflTransGen (EV M w) (toV (enc (M.init w w.length))) t := fun t => by
    rw [Savitch.savitch_iff]
    exact ⟨Savitch.Within.reflTransGen,
      fun h => (Savitch.reflTransGen_iff_within_card.1 h).mono (card_le_pow _)⟩
  simp only [hW, rtg_ev_iff]
  constructor
  · rintro ⟨t, ht, c, rfl, hc⟩
    exact ⟨c, hc, by simpa [toV, enc] using ht⟩
  · rintro ⟨c, hc, ha⟩
    exact ⟨toV (enc c), by simpa [toV, enc] using ha, c, rfl, hc⟩

/-- The space bound the machine needs. -/
theorem nb_big {n S : ℕ} (hS : ((n + 2) * kS Γ σ + 1) * (n + 2) ≤ S) :
    (n + 2) * kS Γ σ < nb n S := by
  simp only [nb]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le (by omega)).2 hS)

open Classical in
/-- **Correctness of the Savitch machine** on nonempty inputs. -/
theorem sav_accepts (M : NTM α Γ σ) (w : List α) (hn : 1 ≤ w.length) (S : ℕ)
    (hS : ((w.length + 2) * kS Γ σ + 1) * (w.length + 2) ≤ S) :
    (sav M).toNTM.AcceptsIn w S ↔ M.AcceptsIn w w.length := by
  set K := kS Γ σ with hK
  set L := (w.length + 2) * K with hL
  have hK1 : 1 ≤ K := by simp [K, kS]
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hnb : L < nb w.length S := nb_big hS
  -- `init`
  set F0 : ℕ → ℕ → Cw Γ σ K := fun _ _ => dfltW M K with hF0
  have h0 := hr_pass (P := prog M K) (w := w) (S := S) (I := .init) (j := 0) (F := F0) rfl
    (by omega)
  obtain ⟨iA, iI, iRP, iL⟩ := init_eff (M := M) (K := K) (w := w) (F0 0)
  set F1 := Function.update F0 0 (mix (o1 (initD M K) ts1 (zN w) (F0 0)) (F0 0)
    (w.length + 2)) with hF1
  have hF1j : F1 0 = mix (o1 (initD M K) ts1 (zN w) (F0 0)) (F0 0) (w.length + 2) :=
    Function.update_self _ _ _
  set a : V Γ σ w.length := toV (enc (M.init w w.length)) with ha
  have hA : vA K w (F1 0) = a := funext fun i => by
    simp only [vA, a, toV]; rw [hF1j]; exact iA i i.isLt
  -- the root loop
  obtain ⟨F', hr⟩ := root M K w S L hL1 hnb a _ F1 rfl hA (by rw [hF1j, iL])
    (fun i hi => by rw [hF1j]; exact iRP i hi)
  rw [hF1j, iI] at hr
  simp only [Nat.zero_le, true_and] at hr
  set P := ∃ t : V Γ σ w.length, (t 0).st ∈ M.accept ∧
    Savitch.savitch (EV M w) (L - 1) a t = true with hP
  set z : HS (Cw Γ σ K) SI := ⟨if P then .acc else .rej, 0, F'⟩ with hz
  have hrun : Relation.ReflTransGen (HR (prog M K) w S) (d0 .init (dfltW M K)) z :=
    .head h0 hr
  -- the run is deterministic and ends in `z`
  have hfun : ∀ x y y', HR (prog M K) w S x y → HR (prog M K) w S x y' → y = y' :=
    fun x y y' h h' => Option.some.inj (h.symm.trans h')
  have hstopI : ∀ (x : HS (Cw Γ σ K) SI), (x.ins = .acc ∨ x.ins = .rej) →
      hstep (prog M K) w S x = none := by
    rintro ⟨I, j, F⟩ (h | h) <;> (simp only at h; subst h; simp [hstep, prog])
  have hzI : z.ins = .acc ∨ z.ins = .rej := by
    by_cases hp : P
    · simp [z, hp]
    · simp [z, hp]
  have hzs : ∀ y, ¬ HR (prog M K) w S z y := fun y h => by
    simp [HR, hstopI z hzI] at h
  have hend := det_to_end hfun hrun hzs
  have hacc : (sav M).toNTM.AcceptsIn w S ↔
      ∃ d, Relation.ReflTransGen (HR (prog M K) w S) (d0 .init (dfltW M K)) d ∧
        d.ins ∈ ({.acc} : Set SI) := by
    refine accepts_iff (prog M K) .init (decide (M.AcceptsIn [] 0)) (dfltW M K) {.acc} w S hn
      (by omega) ?_
    intro d hd hnone
    have hdz : d = z := det_stuck_eq (hend d hd) fun y h => by simp [HR, hnone] at h
    rw [hdz]
    rcases hzI with h | h <;> (rw [h]; rfl)
  rw [hacc, ← search_iff M w]
  change _ ↔ P
  constructor
  · rintro ⟨d, hd, hdi⟩
    rw [Set.mem_singleton_iff] at hdi
    have hdz : d = z := det_stuck_eq (hend d hd) fun y h => by
      simp [HR, hstopI d (Or.inl hdi)] at h
    by_contra hp
    rw [hdz] at hdi
    simp [z, hp] at hdi
  · intro hp
    exact ⟨z, hrun, by simp [z, hp]⟩

/-- The empty input. -/
theorem sav_nil (M : NTM α Γ σ) (S : ℕ) :
    (sav M).toNTM.AcceptsIn [] S ↔ M.AcceptsIn [] 0 := by
  classical
  rw [sav, accepts_nil (prog M (kS Γ σ)) .init _ (dfltW M (kS Γ σ)) {.acc} [] S rfl]
  simp

/-- The space bound: `((n + 2)K + 1)(n + 2) ≤ (9K + 3)·n²` for `n ≥ 1`. -/
theorem space_le (K n : ℕ) (hn : 1 ≤ n) :
    ((n + 2) * K + 1) * (n + 2) ≤ (9 * K + 2 + 1) * (n * n) := by
  calc ((n + 2) * K + 1) * (n + 2) ≤ (n * (3 * K + 1)) * (3 * n) :=
        Nat.mul_le_mul (by nlinarith) (by omega)
    _ = (9 * K + 2 + 1) * (n * n) := by ring

/-- **Savitch's theorem, for machines: `NSPACE(n) ⊆ DSPACE(n²)`.** -/
theorem nspace_subset_dspace_sq (α : Type) :
    NSPACE α (fun n => n) ⊆ DSPACE α (fun n => n * n) := by
  rintro Lg ⟨Γ, σ, hΓ, hσ, M, rfl⟩
  apply Compress.dspace_compress_gen α (9 * kS Γ σ + 2) (fun n => n * n)
  refine ⟨_, _, inferInstance, inferInstance, sav M, ?_⟩
  ext w
  change (sav M).toNTM.AcceptsIn w ((9 * kS Γ σ + 2 + 1) * (w.length * w.length)) ↔
    M.AcceptsIn w w.length
  by_cases hw : w = []
  · subst hw
    exact sav_nil M _
  · have hn : 1 ≤ w.length := List.length_pos_iff.2 hw
    exact sav_accepts M w hn _ (space_le _ _ hn)

end Automata.Space.SavitchTM
