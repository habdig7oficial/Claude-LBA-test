/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Universal.Machine
import AutomatasProof.Space.PassFold

/-!
# The universal LBA, part 3: coordinates, the encoding of configurations, easy passes

A cell `j` of `U`'s tape on `enc M w` lies in block `j / BB`, in segment `(j % BB) / LL`
of that block, at offset `j % LL` of that segment; `xi_eq` says what `U` reads there.

A configuration `c = (q, h, t)` of `M` is written on the work tape as `E c`:
`ST` at offset `eS q` of every cfg segment, `SY` at offset `eG (t i)` of the cfg segment
of block `i`, and `H` on every cell of block `h`.

This file also handles the two simplest passes: the initialization pass writes
`E (M.init w)` (`macro_init`), and the acceptance pass succeeds on `E c` exactly when
`c` is accepting (`macro_acc`).
-/

namespace Automata.Universal

open Automata.LBA Automata.Space Automata.Space.PassRun
open Automata.LBA.DetCompl (Tag tagOf)

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] (M : NLBA α Γ σ) (w : List α)

/-! ## The letters, segment by segment -/

section Info

variable {M}

open Classical in
theorem info_cfg (t : Tag) (o : ℕ) (g0 : Γ) :
    info M t 0 o g0 = ⟨t, .cfg, decide (o = 0), decide (o + 1 = LL Γ σ),
      decide (o = eS M.start), decide (o = eG g0), false, false,
      decide (∃ q ∈ M.accept, o = eS q), .stay⟩ := by
  simp only [info, ↓reduceIte]

theorem info_ent (t : Tag) {s : ℕ} (o : ℕ) (g0 : Γ) (h0 : s ≠ 0)
    (h : s - 1 < (ents M).length) :
    info M t s o g0 = ⟨t, .ent, decide (o = 0), decide (o + 1 = LL Γ σ),
      decide (o = eS ((ents M)[s - 1]).1), decide (o = eG ((ents M)[s - 1]).2.1),
      decide (o = eS ((ents M)[s - 1]).2.2.1), decide (o = eG ((ents M)[s - 1]).2.2.2.1), false,
      ((ents M)[s - 1]).2.2.2.2⟩ := by
  simp only [info, h0, h, ↓reduceIte, dite_true]

theorem info_pad (t : Tag) {s : ℕ} (o : ℕ) (g0 : Γ) (h0 : s ≠ 0)
    (h : ¬ s - 1 < (ents M).length) :
    info M t s o g0 = ⟨t, .pad, decide (o = 0), decide (o + 1 = LL Γ σ), false, false, false,
      false, false, .stay⟩ := by
  simp only [info, h0, h, ↓reduceIte, dite_false]

theorem info_tag (t : Tag) (s o : ℕ) (g0 : Γ) : (info M t s o g0).tag = t := by
  unfold info; split_ifs <;> rfl

theorem info_first (t : Tag) (s o : ℕ) (g0 : Γ) :
    (info M t s o g0).first = decide (o = 0) := by
  unfold info; split_ifs <;> rfl

theorem info_last (t : Tag) (s o : ℕ) (g0 : Γ) :
    (info M t s o g0).last = decide (o + 1 = LL Γ σ) := by
  unfold info; split_ifs <;> rfl

theorem info_cfg_iff (t : Tag) (s o : ℕ) (g0 : Γ) : (info M t s o g0).kind = .cfg ↔ s = 0 := by
  unfold info; split_ifs <;> simp_all

theorem info_ent_iff (t : Tag) (s o : ℕ) (g0 : Γ) :
    (info M t s o g0).kind = .ent ↔ s ≠ 0 ∧ s - 1 < (ents M).length := by
  unfold info; split_ifs <;> simp_all

end Info

/-! ## Coordinates -/

/-- A cell of `U`'s tape. -/
abbrev Pos : Type := Fin ((enc M w).length + 2)

/-- What `U` reads at a cell. -/
noncomputable abbrev xi (j : Pos M w) : In := rd (inputAt (enc M w) j)

theorem pos_lt (j : Pos M w) : (j : ℕ) < (w.length + 2) * BB M := by
  have := enc_len M w; have := j.isLt; omega

theorem bk_lt (j : Pos M w) : (j : ℕ) / BB M < w.length + 2 :=
  Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact pos_lt M w j)

/-- The block of a cell. -/
noncomputable def bk (j : Pos M w) : Fin (w.length + 2) := ⟨j / BB M, bk_lt M w j⟩

/-- The segment of a cell, inside its block. -/
noncomputable def sg (j : Pos M w) : ℕ := (j : ℕ) % BB M / LL Γ σ

/-- The offset of a cell, inside its segment. -/
def of (j : Pos M w) : ℕ := (j : ℕ) % LL Γ σ

theorem LL_dvd : LL Γ σ ∣ BB M := Dvd.intro_left _ rfl

theorem of_lt (j : Pos M w) : of M w j < LL Γ σ :=
  Nat.mod_lt _ (by have := (two_le_LL : 2 ≤ LL Γ σ); omega)

theorem sg_lt (j : Pos M w) : sg M w j < WW M := by
  unfold sg
  have := Nat.mod_lt (j : ℕ) (show 0 < BB M by have := four_le_BB M; omega)
  exact Nat.div_lt_of_lt_mul (by unfold BB at this; rw [mul_comm]; exact this)

/-- **What `U` reads at a cell, in coordinates.** -/
theorem xi_eq (j : Pos M w) :
    xi M w j = info M (tagOf (bk M w j)) (sg M w j) (of M w j) (M.initTape w (bk M w j)) := by
  have hB := four_le_BB M
  have hr : (j : ℕ) % BB M < BB M := Nat.mod_lt _ (by omega)
  have hj : (⟨(j : ℕ) / BB M * BB M + (j : ℕ) % BB M, by rw [Nat.div_add_mod']; exact j.isLt⟩ :
      Pos M w) = j := Fin.ext (Nat.div_add_mod' _ _)
  have := read_enc M w (bk M w j) ((j : ℕ) % BB M) hr
    (by simp only [bk]; rw [Nat.div_add_mod']; exact j.isLt)
  rw [Nat.mod_mod_of_dvd _ (LL_dvd M)] at this
  calc xi M w j = rd (inputAt (enc M w) ⟨(j : ℕ) / BB M * BB M + (j : ℕ) % BB M,
      by rw [Nat.div_add_mod']; exact j.isLt⟩) := by rw [hj]
    _ = _ := this

/-- The global position of offset `o` of segment `s` of block `i`. -/
theorem coord (j : Pos M w) :
    (j : ℕ) = (bk M w j : ℕ) * BB M + sg M w j * LL Γ σ + of M w j := by
  simp only [bk, sg, of]
  have h1 := Nat.div_add_mod' (j : ℕ) (BB M)
  have h2 := Nat.div_add_mod' ((j : ℕ) % BB M) (LL Γ σ)
  rw [Nat.mod_mod_of_dvd _ (LL_dvd M)] at h2
  omega

/-- The cell at given coordinates. -/
noncomputable def at3 (i : Fin (w.length + 2)) (s o : ℕ) (hs : s < WW M) (ho : o < LL Γ σ) :
    Pos M w :=
  ⟨i * BB M + s * LL Γ σ + o, by
    have := enc_len M w
    have : s * LL Γ σ + o < BB M := by
      unfold BB
      have : s * LL Γ σ + LL Γ σ ≤ WW M * LL Γ σ := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hs
      omega
    have : (i : ℕ) * BB M + BB M ≤ (w.length + 2) * BB M := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt
    omega⟩

theorem at3_coords (i : Fin (w.length + 2)) (s o : ℕ) (hs : s < WW M) (ho : o < LL Γ σ) :
    bk M w (at3 M w i s o hs ho) = i ∧ sg M w (at3 M w i s o hs ho) = s ∧
      of M w (at3 M w i s o hs ho) = o := by
  have hso : s * LL Γ σ + o < BB M := by
    unfold BB
    have : s * LL Γ σ + LL Γ σ ≤ WW M * LL Γ σ := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hs
    omega
  obtain ⟨h1, h2⟩ := dm (i : ℕ) (s * LL Γ σ + o) (BB M) hso
  obtain ⟨h3, h4⟩ := dm s o (LL Γ σ) ho
  simp only [bk, sg, of, at3]
  refine ⟨Fin.ext (by simp only; rw [add_assoc, h1]), by rw [add_assoc, h2, h3], ?_⟩
  rw [add_assoc, ← Nat.mod_mod_of_dvd _ (LL_dvd M), h2, h4]

/-- Cells are determined by their coordinates. -/
theorem pos_ext {j j' : Pos M w} (h1 : bk M w j = bk M w j') (h2 : sg M w j = sg M w j')
    (h3 : of M w j = of M w j') : j = j' := by
  apply Fin.ext
  rw [coord M w j, coord M w j', h1, h2, h3]

/-! ## Configurations on the work tape -/

/-- **The work tape holding configuration `c`.** -/
noncomputable def E (c : Config Γ σ w.length) (j : Pos M w) : Cell :=
  ⟨decide (sg M w j = 0 ∧ of M w j = eS c.1),
    decide (sg M w j = 0 ∧ of M w j = eG (c.2.2 (bk M w j))), decide (bk M w j = c.2.1),
    false, false, false, false, false, false⟩

theorem E_injective : Function.Injective (E M w) := by
  intro c c' h
  have hS : ∀ j, (E M w c j).ST = (E M w c' j).ST := fun j => by rw [h]
  have hY : ∀ j, (E M w c j).SY = (E M w c' j).SY := fun j => by rw [h]
  have hH : ∀ j, (E M w c j).H = (E M w c' j).H := fun j => by rw [h]
  have hLL := (two_le_LL : 2 ≤ LL Γ σ)
  have hW := two_le_WW M
  obtain ⟨q, hd, t⟩ := c
  obtain ⟨q', hd', t'⟩ := c'
  -- the state
  have e1 : q = q' := by
    have := hS (at3 M w 0 0 (eS q) (by omega) (eS_lt q |>.trans' (by omega)))
    obtain ⟨-, h2, h3⟩ := at3_coords M w 0 0 (eS q) (by omega) (eS_lt q |>.trans' (by omega))
    simp only [E, h2, h3, true_and, decide_true] at this
    exact eS_inj (by simpa using this.symm)
  -- the head
  have e2 : hd = hd' := by
    have := hH (at3 M w hd 0 0 (by omega) (by omega))
    obtain ⟨h1, -, -⟩ := at3_coords M w hd 0 0 (by omega) (by omega)
    simp only [E, h1, decide_true] at this
    exact (by simpa using this.symm)
  -- the tape
  have e3 : t = t' := by
    funext i
    have := hY (at3 M w i 0 (eG (t i)) (by omega) ((eG_lt (t i)).trans' (by omega)))
    obtain ⟨h1, h2, h3⟩ :=
      at3_coords M w i 0 (eG (t i)) (by omega) ((eG_lt (t i)).trans' (by omega))
    simp only [E, h1, h2, h3, true_and, decide_true] at this
    exact eG_inj (by simpa using this.symm)
  rw [e1, e2, e3]

/-! ## The initialization pass -/

theorem iOut_xi (j : Pos M w) : iOut (xi M w j) = E M w (M.init w) j := by
  rw [xi_eq]
  simp only [iOut, E, NLBA.init, Cell.mk.injEq, and_true]
  have hT : (tagOf (bk M w j) = .L) ↔ bk M w j = 0 := by
    rw [BlockSim.tagOf_L]; exact ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  by_cases h0 : sg M w j = 0
  · rw [h0, info_cfg]
    simp only [Bool.true_and, decide_true, true_and]
    rw [Bool.eq_iff_iff]
    exact ⟨fun h => decide_eq_true (hT.mp (of_decide_eq_true h)),
      fun h => decide_eq_true (hT.mpr (of_decide_eq_true h))⟩
  · have hk : (info M (tagOf (bk M w j)) (sg M w j) (of M w j)
        (M.initTape w (bk M w j))).kind = .cfg ↔ False := by rw [info_cfg_iff]; simp [h0]
    simp only [hk, h0, decide_false, Bool.false_and, false_and, true_and, info_tag]
    rw [Bool.eq_iff_iff]
    exact ⟨fun h => decide_eq_true (hT.mp (of_decide_eq_true h)),
      fun h => decide_eq_true (hT.mpr (of_decide_eq_true h))⟩

/-- **The initialization pass writes the start configuration.** -/
theorem macro_init (T : Pos M w → Cell) (b : Ctl × (Pos M w → Cell)) :
    UP.Macro (enc M w) (.init, T) b ↔ b = (.main, E M w (M.init w)) := by
  constructor
  · rintro ⟨ch, g, h1, h2⟩
    obtain ⟨c', T'⟩ := b
    simp only at h1 h2
    have : c' = .main := by
      simp only [Prog.result, UP] at h1; exact (Option.some.inj h1).symm
    subst this
    rw [h2]
    congr 1
    funext j
    exact iOut_xi M w j
  · rintro rfl
    refine ⟨none, fun _ => (false, false, false), rfl, ?_⟩
    funext j
    exact (iOut_xi M w j).symm

/-! ## The acceptance pass -/

theorem acc_iff (c : Config Γ σ w.length) :
    (∃ j : Pos M w, (E M w c j).ST = true ∧ (xi M w j).acc = true) ↔ c.1 ∈ M.accept := by
  have hLL := (two_le_LL : 2 ≤ LL Γ σ)
  have hW := two_le_WW M
  constructor
  · rintro ⟨j, h1, h2⟩
    simp only [E, decide_eq_true_eq] at h1
    rw [xi_eq, h1.1, info_cfg] at h2
    simp only [decide_eq_true_eq] at h2
    obtain ⟨q, hq, hq'⟩ := h2
    rw [h1.2] at hq'
    rwa [eS_inj hq']
  · intro h
    have ho : eS c.1 < LL Γ σ := (eS_lt c.1).trans' (by omega)
    obtain ⟨-, h2, h3⟩ := at3_coords M w 0 0 (eS c.1) (by omega) ho
    refine ⟨at3 M w 0 0 (eS c.1) (by omega) ho, ?_, ?_⟩
    · simp only [E, h2, h3, true_and, decide_true]
    · rw [xi_eq, h2, h3, info_cfg]
      simp only [decide_eq_true_eq]
      exact ⟨c.1, h, rfl⟩

/-- **The acceptance pass.** -/
theorem macro_none (T : Pos M w → Cell) (g : Pos M w → Bool × Bool × Bool) (c' : Ctl) :
    UP.result (enc M w) .main none T g = some c' ↔
      c' = .acc ∧ ∃ j : Pos M w, (T j).ST = true ∧ (xi M w j).acc = true := by
  have := Prog.stAt_or (P := UP) (w := enc M w) (c := .main) (ch := none) (T := T) (g := g)
    (fun s => s.2.2.2) (fun x t _ => t.ST && (rd x).acc) (fun _ _ _ _ => rfl) _ le_rfl
  unfold Prog.result
  rw [show UP.fin Ctl.main none (UP.stAt (enc M w) .main none T g ((enc M w).length + 2)) =
    if (UP.stAt (enc M w) .main none T g ((enc M w).length + 2)).2.2.2 then some .acc
    else none from rfl, this]
  have hi : (UP.init Ctl.main none).2.2.2 = false := rfl
  simp only [hi, Bool.false_or, Bool.and_eq_true]
  by_cases h : ∃ j : Pos M w, (j : ℕ) < (enc M w).length + 2 ∧ (T j).ST = true ∧
      (rd (inputAt (enc M w) j)).acc = true
  · have h' : ∃ j : Pos M w, (T j).ST = true ∧ (xi M w j).acc = true := by
      obtain ⟨j, -, h⟩ := h; exact ⟨j, h⟩
    simp only [h, h', decide_true, ↓reduceIte, Option.some.injEq, and_true]
    exact eq_comm
  · have h' : ¬ ∃ j : Pos M w, (T j).ST = true ∧ (xi M w j).acc = true := by
      rintro ⟨j, hj⟩; exact h ⟨j, j.isLt, hj⟩
    simp only [h, h', decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, and_false]

theorem out_none (T : Pos M w → Cell) (g : Pos M w → Bool × Bool × Bool) :
    UP.out (enc M w) .main none T g = T := rfl

end Automata.Universal
