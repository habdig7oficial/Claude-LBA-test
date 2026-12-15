/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.BlockSim
import AutomatasProof.LBA.Complement
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# The universal LBA, part 1: how a machine and its input are written down

The universal machine `U` works over **one fixed** input alphabet `In`. To run an NLBA
`M` (with any finite `Γ`, `σ`) on a word `w`, we write each of `M`'s tape cells as a
**block** of `In`-letters. All blocks have the same length `BB = WW · LL`; a block is a
sequence of `WW` **segments** of length `LL`:

```
  block  =  [ cfg ] [ entry 1 ] … [ entry J ] [ pad ]
```

* the **cfg** segment marks, at offset `eS M.start`, the start state, at offset `eG g` the
  symbol `g` that the cell holds initially, and at offsets `eS q` the accepting states `q`;
* **entry** `e` describes one transition `(q, g, q', g', d)` of `M`: four marker tracks at
  offsets `eS q`, `eG g`, `eS q'`, `eG g'`, and the direction `d`;
* the **pad** segment is empty; it only makes the last cell of every block look alike.

Offsets `0` and `LL - 1` are never marked, so the endmarkers `⊢` and `⊣` of the universal
machine's tape look exactly like the first cell of a cfg segment and the last cell of a pad
segment (`read_enc`). The word given to `U` is the block encoding
`enc M w = p ++ (w.map h).flatten ++ s` of `BlockSim`.
-/

namespace Automata.LBA

deriving instance Fintype for Dir

end Automata.LBA

namespace Automata.Universal

open Automata.LBA Automata.Space
open Automata.LBA.DetCompl (Tag tagOf)

/-- The three kinds of segments. -/
inductive Kind
  | cfg
  | ent
  | pad
  deriving DecidableEq, Fintype

/-- **The input alphabet of the universal machine.** -/
structure In where
  /-- first, middle or last block -/
  tag : Tag
  /-- the kind of segment -/
  kind : Kind
  /-- offset `0` of a segment -/
  first : Bool
  /-- offset `LL - 1` of a segment -/
  last : Bool
  /-- cfg: the start state; entry: the state `q` -/
  mQ : Bool
  /-- cfg: the initial symbol; entry: the symbol `g` -/
  mG : Bool
  /-- entry: the new state `q'` -/
  mQ' : Bool
  /-- entry: the new symbol `g'` -/
  mG' : Bool
  /-- cfg: an accepting state -/
  acc : Bool
  /-- entry: the direction -/
  dir : Dir

/-- What `U` sees on its left endmarker. -/
def lendIn : In := ⟨.L, .cfg, true, false, false, false, false, false, false, .stay⟩

/-- What `U` sees on its right endmarker. -/
def rendIn : In := ⟨.R, .pad, false, true, false, false, false, false, false, .stay⟩

/-- The universal machine reads its endmarkers as ordinary letters. -/
def rd : InSym In → In
  | .lend => lendIn
  | .sym x => x
  | .rend => rendIn

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ]

/-! ## Offsets, segments and blocks -/

/-- The segment length. -/
def LL (Γ σ : Type) [Fintype Γ] [Fintype σ] : ℕ := Fintype.card σ + Fintype.card Γ + 2

/-- The offset coding a state. -/
noncomputable def eS (q : σ) : ℕ := (Fintype.equivFin σ q : ℕ) + 1

/-- The offset coding a tape symbol. -/
noncomputable def eG (g : Γ) : ℕ := (Fintype.equivFin Γ g : ℕ) + 1

theorem two_le_LL : 2 ≤ LL Γ σ := by unfold LL; omega

theorem eS_pos (q : σ) : 1 ≤ eS q := by unfold eS; omega

theorem eG_pos (g : Γ) : 1 ≤ eG g := by unfold eG; omega

theorem eS_lt (q : σ) : eS q + 1 < LL Γ σ := by
  have := (Fintype.equivFin σ q).isLt
  unfold eS LL; omega

theorem eG_lt (g : Γ) : eG g + 1 < LL Γ σ := by
  have := (Fintype.equivFin Γ g).isLt
  unfold eG LL; omega

theorem eS_inj {q q' : σ} (h : eS q = eS q') : q = q' := by
  unfold eS at h
  exact (Fintype.equivFin σ).injective (Fin.ext (by omega))

theorem eG_inj {g g' : Γ} (h : eG g = eG g') : g = g' := by
  unfold eG at h
  exact (Fintype.equivFin Γ).injective (Fin.ext (by omega))

/-- A transition `(q, g, q', g', d)`. -/
abbrev Tr (Γ σ : Type) : Type := σ × Γ × σ × Γ × Dir

variable (M : NLBA α Γ σ)

open Classical in
/-- **The transition table of `M`, as a list.** -/
noncomputable def ents : List (Tr Γ σ) :=
  (Finset.univ.filter fun x : Tr Γ σ => (x.2.2.1, x.2.2.2.1, x.2.2.2.2) ∈ M.step x.1 x.2.1).toList

theorem mem_ents (x : Tr Γ σ) :
    x ∈ ents M ↔ (x.2.2.1, x.2.2.2.1, x.2.2.2.2) ∈ M.step x.1 x.2.1 := by
  classical
  unfold ents
  simp

/-- Segments per block. -/
noncomputable def WW : ℕ := (ents M).length + 2

/-- The block length. -/
noncomputable def BB : ℕ := WW M * LL Γ σ

theorem two_le_WW : 2 ≤ WW M := by unfold WW; omega

theorem four_le_BB : 4 ≤ BB M := by
  unfold BB
  have := two_le_WW M
  have := (two_le_LL : 2 ≤ LL Γ σ)
  nlinarith

open Classical in
/-- **The letter at offset `o` of segment `s` of a block** whose cell initially holds `g0`. -/
noncomputable def info (t : Tag) (s o : ℕ) (g0 : Γ) : In :=
  if s = 0 then
    ⟨t, .cfg, decide (o = 0), decide (o + 1 = LL Γ σ), decide (o = eS M.start),
      decide (o = eG g0), false, false, decide (∃ q ∈ M.accept, o = eS q), .stay⟩
  else if h : s - 1 < (ents M).length then
    ⟨t, .ent, decide (o = 0), decide (o + 1 = LL Γ σ), decide (o = eS ((ents M)[s - 1]).1),
      decide (o = eG ((ents M)[s - 1]).2.1), decide (o = eS ((ents M)[s - 1]).2.2.1),
      decide (o = eG ((ents M)[s - 1]).2.2.2.1), false, ((ents M)[s - 1]).2.2.2.2⟩
  else ⟨t, .pad, decide (o = 0), decide (o + 1 = LL Γ σ), false, false, false, false, false,
    .stay⟩

/-- A block, as a list of letters. -/
noncomputable def blk (t : Tag) (g0 : Γ) : List In :=
  (List.range (BB M)).map fun r => info M t (r / LL Γ σ) (r % LL Γ σ) g0

/-- The block of an input letter. -/
noncomputable def hblk (a : α) : List In := blk M .M (M.embed a)

/-- The prefix: the first block without its first cell (which is `⊢`). -/
noncomputable def pre : List In := (blk M .L M.lmark).tail

/-- The suffix: the last block without its last cell (which is `⊣`). -/
noncomputable def suf : List In := (blk M .R M.rmark).take (BB M - 1)

/-- **The input of the universal machine for `M` and `w`.** -/
noncomputable def enc (w : List α) : List In := pre M ++ (w.map (hblk M)).flatten ++ suf M

theorem blk_get (t : Tag) (g0 : Γ) (r : ℕ) :
    (blk M t g0)[r]? = if r < BB M then some (info M t (r / LL Γ σ) (r % LL Γ σ) g0)
      else none := by
  unfold blk
  rw [List.getElem?_map]
  by_cases h : r < BB M <;> simp [h]

theorem blk_len (t : Tag) (g0 : Γ) : (blk M t g0).length = BB M := by
  simp [blk]

theorem hblk_len (a : α) : (hblk M a).length = BB M - 1 + 1 := by
  have := four_le_BB M
  rw [hblk, blk_len]; omega

theorem pre_len : (pre M).length = BB M - 1 := by
  simp [pre, blk_len]

theorem suf_len : (suf M).length = BB M - 1 := by
  have := four_le_BB M
  simp [suf, blk_len]

theorem enc_len (w : List α) : (enc M w).length + 2 = (w.length + 2) * BB M := by
  have := four_le_BB M
  have h := BlockSim.flat_len (BB M - 1) (hblk M) (hblk_len M) w
  simp only [enc, List.length_append, pre_len, suf_len, h, Nat.add_mul]
  rw [Nat.sub_add_cancel (by omega)]
  omega

/-! ## Reading the input -/

theorem dm (i r L : ℕ) (hr : r < L) : (i * L + r) / L = i ∧ (i * L + r) % L = r := by
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem inputAt_pos (x : List In) (j : ℕ) (hj : j < x.length + 2) (h0 : j ≠ 0) :
    rd (inputAt x ⟨j, hj⟩) = (x[j - 1]?).getD rendIn := by
  unfold inputAt
  simp only [h0, ↓reduceIte]
  split_ifs with h
  · rw [List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl

theorem info_lend : info M .L 0 0 M.lmark = lendIn := by
  have h1 := (two_le_LL : 2 ≤ LL Γ σ)
  have h2 := eS_pos M.start
  have h3 := eG_pos M.lmark
  have h4 : ¬ ∃ q ∈ M.accept, 0 = eS q := fun ⟨q, _, hq⟩ => by have := eS_pos q; omega
  have h5 : ¬ (0 + 1 = LL Γ σ) := by omega
  have h6 : ¬ (0 = eS M.start) := by omega
  have h7 : ¬ (0 = eG M.lmark) := by omega
  simp only [info, ↓reduceIte, lendIn, h5, h6, h7, h4, decide_true, decide_false]

theorem info_rend (g0 : Γ) :
    info M .R (WW M - 1) (LL Γ σ - 1) g0 = rendIn := by
  have h1 := (two_le_LL : 2 ≤ LL Γ σ)
  have h2 := two_le_WW M
  have hs : WW M - 1 ≠ 0 := by omega
  have hs' : ¬ WW M - 1 - 1 < (ents M).length := by unfold WW; omega
  have h5 : ¬ (LL Γ σ - 1 = 0) := by omega
  have h6 : LL Γ σ - 1 + 1 = LL Γ σ := by omega
  simp only [info, hs, hs', ↓reduceIte, dite_false, rendIn, h5, h6, decide_true, decide_false]

theorem BB_sub : (BB M - 1) / LL Γ σ = WW M - 1 ∧ (BB M - 1) % LL Γ σ = LL Γ σ - 1 := by
  have h1 := (two_le_LL : 2 ≤ LL Γ σ)
  have h2 := two_le_WW M
  have : BB M - 1 = (WW M - 1) * LL Γ σ + (LL Γ σ - 1) := by
    unfold BB
    obtain ⟨a, ha⟩ : ∃ a, WW M = a + 1 := ⟨WW M - 1, by omega⟩
    rw [ha, Nat.succ_mul, Nat.add_sub_cancel]
    omega
  rw [this]
  exact dm _ _ _ (by omega)

/-- **What `U` reads at offset `r` of block `i` of `enc M w`.** -/
theorem read_enc (w : List α) (i : Fin (w.length + 2)) (r : ℕ) (hr : r < BB M)
    (hj : (i : ℕ) * BB M + r < (enc M w).length + 2) :
    rd (inputAt (enc M w) ⟨i * BB M + r, hj⟩) =
      info M (tagOf i) (r / LL Γ σ) (r % LL Γ σ) (M.initTape w i) := by
  have hB := four_le_BB M
  have hi := i.isLt
  have hk : BB M - 1 + 1 = BB M := by omega
  have hF := BlockSim.flat_len (BB M - 1) (hblk M) (hblk_len M) w
  rw [hk] at hF
  have hlen := enc_len M w
  rw [BlockSim.initTape_eq M]
  -- the encoding read at offset `BB - 1 + t`
  have gk : ∀ t, (enc M w)[BB M - 1 + t]? = ((w.map (hblk M)).flatten ++ suf M)[t]? := by
    intro t
    rw [enc, List.append_assoc, List.getElem?_append_right (by rw [pre_len]; omega), pre_len,
      Nat.add_sub_cancel_left]
  by_cases h0 : (i : ℕ) = 0
  · -- the first block
    have ht : tagOf i = .L := by simp [tagOf, h0]
    simp only [ht, h0, ↓reduceIte, zero_mul, zero_add] at hj ⊢
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.zero_div, Nat.zero_mod]
      rw [info_lend]
      unfold inputAt
      simp only [↓reduceIte]
      rfl
    · rw [inputAt_pos _ _ _ hr0, enc, List.append_assoc,
        List.getElem?_append_left (by rw [pre_len]; omega), pre, List.getElem?_tail,
        Nat.sub_add_cancel (by omega), blk_get]
      simp only [hr, ↓reduceIte]
      rfl
  · have hne : (i : ℕ) * BB M + r ≠ 0 := by
      intro h; apply h0
      rcases Nat.eq_zero_of_add_eq_zero h with ⟨h1, -⟩
      rcases Nat.mul_eq_zero.mp h1 with h | h
      · exact h
      · omega
    have e : ((i : ℕ) - 1) * BB M + BB M = i * BB M := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [inputAt_pos _ _ _ hne]
    by_cases h1 : (i : ℕ) - 1 < w.length
    · -- a middle block
      have ht : tagOf i = .M := by simp [tagOf, h0]; omega
      rw [ht, show (i : ℕ) * BB M + r - 1 = BB M - 1 + ((i - 1) * BB M + r) by omega, gk,
        List.getElem?_append_left (by
          rw [hF]
          have : ((i : ℕ) - 1) * BB M + BB M ≤ w.length * BB M := by
            rw [e]; exact Nat.mul_le_mul_right _ (by omega)
          omega)]
      have hr' : r < BB M - 1 + 1 := by omega
      have fg := BlockSim.flat_get (BB M - 1) (hblk M) (hblk_len M) w ((i : ℕ) - 1) r hr'
      rw [hk] at fg
      rw [fg, List.getElem?_eq_getElem h1, Option.bind_some, hblk, blk_get]
      simp only [hr, ↓reduceIte, Option.getD_some, h0]
      unfold BlockSim.emb
      rw [List.getElem?_eq_getElem h1]
    · -- the last block
      have hiw : (i : ℕ) = w.length + 1 := by omega
      have ht : tagOf i = .R := by simp [tagOf, hiw]
      have hm : (i : ℕ) * BB M = w.length * BB M + BB M := by rw [hiw, Nat.succ_mul]
      rw [ht, show (i : ℕ) * BB M + r - 1 = BB M - 1 + ((w.map (hblk M)).flatten.length + r) by
          rw [hF]; omega,
        gk, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, suf,
        List.getElem?_take]
      simp only [h0, ↓reduceIte]
      unfold BlockSim.emb
      rw [List.getElem?_eq_none (l := w) (by omega)]
      by_cases hrl : r < BB M - 1
      · rw [blk_get]
        simp only [hrl, hr, ↓reduceIte]
        rfl
      · simp only [hrl, ↓reduceIte]
        have : r = BB M - 1 := by omega
        subst this
        rw [BB_sub M |>.1, BB_sub M |>.2, info_rend]
        rfl

end Automata.Universal
