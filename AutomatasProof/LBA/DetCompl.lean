/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import AutomatasProof.LBA.Savitch
import AutomatasProof.LBA.Counting
import AutomatasProof.Space.Digits

/-!
# Deterministic context-sensitive languages are closed under complement

A DLBA `D` may run forever, so "swap accepting and rejecting states" does not work.
The classical fix: **count the steps.** On an input of length `n`, `D` has at most
`|σ| · (n + 2) · |Γ| ^ (n + 2)` configurations. A deterministic run that is longer
than that repeats a configuration, so it loops and never accepts afterwards.

The complement machine `compl D` keeps a step counter on an extra track, one base-`B`
digit per cell with `B = 2 · |σ| · |Γ|`, so it counts up to `B ^ (n + 2)`, which is at
least the number of configurations. Between two steps of `D` it

1. walks to the left end,
2. sweeps right, adding one to the counter with carry,
3. walks back to `D`'s head, which a mark on a third track remembers.

It **accepts** when `D` halts without accepting, or when the counter overflows.
It **rejects** (halts in a non-accepting state) as soon as `D` is in an accepting state.

`accepts_compl` proves `(compl D).accepts = D.acceptsᶜ`, hence `dcsl_compl`.
-/

namespace Automata.LBA.DetCompl

open Automata.Savitch Automata.Space

/-- Which part of the tape a cell is: left end, middle, right end. -/
inductive Tag
  | L | M | R
  deriving DecidableEq, Fintype

/-- A cell of the complement machine: `D`'s symbol, a counter digit, the head mark,
and the position tag. -/
structure Cell (Γ : Type) (B : ℕ) where
  g : Γ
  dg : Fin B
  mark : Bool
  tag : Tag
  deriving Fintype

/-- States of the complement machine. -/
inductive St (σ : Type)
  /-- at `D`'s head, `D` in state `q`: a milestone -/
  | ready (q : σ)
  /-- just moved `D`'s head: mark the new head cell -/
  | mark (q : σ)
  /-- walk to the left end -/
  | goL (q : σ)
  /-- sweep right adding one to the counter; `cy` is the carry into this cell -/
  | inc (q : σ) (cy : Bool)
  /-- walk left back to the marked cell -/
  | back (q : σ)
  /-- accept and halt -/
  | acc
  /-- reject and halt -/
  | rej
  deriving Fintype

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ]

/-- The counter base. -/
def BB (Γ σ : Type) [Fintype Γ] [Fintype σ] : ℕ := 2 * Fintype.card σ * Fintype.card Γ

theorem BB_pos (D : DLBA α Γ σ) : 0 < BB Γ σ := by
  have h1 : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨D.lmark⟩
  have h2 : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨D.start⟩
  unfold BB
  positivity

/-- The digit `0`. -/
def z0 (D : DLBA α Γ σ) : Fin (BB Γ σ) := ⟨0, BB_pos D⟩

variable (D : DLBA α Γ σ)

/-- Add the carry `cy` to a cell's digit. -/
def incCell (cy : Bool) (c : Cell Γ (BB Γ σ)) : Cell Γ (BB Γ σ) :=
  {c with dg := if cy then Digits.bump c.dg else c.dg}

/-- The carry out of a cell. -/
def cyOut (cy : Bool) (c : Cell Γ (BB Γ σ)) : Bool := cy && decide (c.dg.val + 1 = BB Γ σ)

open Classical in
/-- **The transition function of the complement machine.** -/
noncomputable def cstep : St σ → Cell Γ (BB Γ σ) → Option (St σ × Cell Γ (BB Γ σ) × Dir)
  | .ready q, c =>
      if q ∈ D.accept then some (.rej, c, .stay) else
        match D.step q c.g with
        | none => some (.acc, c, .stay)
        | some (q', g', d) => some (.mark q', {c with g := g', mark := false}, d)
  | .mark q, c => some (.goL q, {c with mark := true}, .stay)
  | .goL q, c => if c.tag = .L then some (.inc q true, c, .stay) else some (.goL q, c, .left)
  | .inc q cy, c =>
      if c.tag = .R then
        (if cyOut cy c then some (.acc, incCell cy c, .stay)
          else some (.back q, incCell cy c, .stay))
      else some (.inc q (cyOut cy c), incCell cy c, .right)
  | .back q, c => if c.mark then some (.ready q, c, .stay) else some (.back q, c, .left)
  | .acc, _ => none
  | .rej, _ => none

/-- **The complement machine.** -/
noncomputable def compl : DLBA α (Cell Γ (BB Γ σ)) (St σ) where
  embed a := ⟨D.embed a, z0 D, false, .M⟩
  lmark := ⟨D.lmark, z0 D, true, .L⟩
  rmark := ⟨D.rmark, z0 D, false, .R⟩
  step := cstep D
  start := .ready D.start
  accept := {.acc}

/-! ## Single steps and loops -/

variable {n : ℕ}

/-- One step of the complement machine. -/
abbrev S : Config (Cell Γ (BB Γ σ)) (St σ) n → Config (Cell Γ (BB Γ σ)) (St σ) n → Prop :=
  (compl D).toNLBA.Next

theorem next_of {q q' : St σ} {h : Fin (n + 2)} {T : Fin (n + 2) → Cell Γ (BB Γ σ)}
    {c' : Cell Γ (BB Γ σ)} {d : Dir} (hs : cstep D q (T h) = some (q', c', d)) :
    S D (q, h, T) (q', move h d, Function.update T h c') :=
  ⟨q', c', d, hs, rfl⟩

/-- A step that leaves the cell unchanged. -/
theorem next_same {q q' : St σ} {h : Fin (n + 2)} {T : Fin (n + 2) → Cell Γ (BB Γ σ)}
    {d : Dir} (hs : cstep D q (T h) = some (q', T h, d)) : S D (q, h, T) (q', move h d, T) := by
  have := next_of D hs
  rwa [Function.update_eq_self] at this

theorem next_to {q q' : St σ} {h h' : Fin (n + 2)} {T : Fin (n + 2) → Cell Γ (BB Γ σ)}
    {d : Dir} (hs : cstep D q (T h) = some (q', T h, d)) (hm : move h d = h') :
    S D (q, h, T) (q', h', T) :=
  hm ▸ next_same D hs

theorem move_left_succ {i : ℕ} (hi : i + 1 < n + 2) :
    move (⟨i + 1, hi⟩ : Fin (n + 2)) .left = ⟨i, by omega⟩ := by
  ext; simp [move]

theorem move_right_lt {i : ℕ} (hi : i < n + 2) (h1 : i + 1 < n + 2) :
    move (⟨i, hi⟩ : Fin (n + 2)) .right = ⟨i + 1, h1⟩ := by
  ext; simp [move, h1]

theorem stuck_acc (h : Fin (n + 2)) (T : Fin (n + 2) → Cell Γ (BB Γ σ)) (y) :
    ¬ S D (.acc, h, T) y := by
  rintro ⟨q', g', d, hm, -⟩
  have hm' : cstep D .acc (T h) = some (q', g', d) := hm
  simp [cstep] at hm'

theorem stuck_rej (h : Fin (n + 2)) (T : Fin (n + 2) → Cell Γ (BB Γ σ)) (y) :
    ¬ S D (.rej, h, T) y := by
  rintro ⟨q', g', d, hm, -⟩
  have hm' : cstep D .rej (T h) = some (q', g', d) := hm
  simp [cstep] at hm'

/-- The tag of a cell position. -/
def tagOf (i : Fin (n + 2)) : Tag := if (i : ℕ) = 0 then .L else if (i : ℕ) = n + 1 then .R else .M

/-- The tape of a milestone: `D`'s tape `t`, counter digits `ds`, head mark at `h`. -/
def tapeOf (t : Fin (n + 2) → Γ) (ds : Fin (n + 2) → Fin (BB Γ σ)) (h : Fin (n + 2)) :
    Fin (n + 2) → Cell Γ (BB Γ σ) :=
  fun i => ⟨t i, ds i, decide (i = h), tagOf i⟩

/-- The milestone for configuration `d` of `D` and counter digits `ds`. -/
def phi (d : Config Γ σ n) (ds : Fin (n + 2) → Fin (BB Γ σ)) :
    Config (Cell Γ (BB Γ σ)) (St σ) n :=
  (.ready d.1, d.2.1, tapeOf d.2.2 ds d.2.1)

theorem goL_run (q : σ) (t : Fin (n + 2) → Γ) (ds : Fin (n + 2) → Fin (BB Γ σ))
    (h : Fin (n + 2)) : ∀ i (hi : i < n + 2),
      Relation.ReflTransGen (S D) (.goL q, ⟨i, hi⟩, tapeOf t ds h)
        (.inc q true, ⟨0, by omega⟩, tapeOf t ds h) := by
  intro i
  induction i with
  | zero =>
    intro hi
    refine .single (next_same D (d := .stay) ?_)
    simp [cstep, tapeOf, tagOf]
  | succ i ih =>
    intro hi
    refine .head (next_to D (q' := .goL q) (d := .left) ?_ (move_left_succ hi)) (ih (by omega))
    simp only [cstep, tapeOf, tagOf]
    split_ifs <;> simp_all

theorem next_eq {q q' : St σ} {h h' : Fin (n + 2)} {T T' : Fin (n + 2) → Cell Γ (BB Γ σ)}
    {c' : Cell Γ (BB Γ σ)} {d : Dir} (hs : cstep D q (T h) = some (q', c', d))
    (hm : move h d = h') (hT : Function.update T h c' = T') : S D (q, h, T) (q', h', T') :=
  hm ▸ hT ▸ next_of D hs

open Classical in
/-- The tape during the counter sweep: the cells `< i` are already incremented. -/
noncomputable def tapeInc (t : Fin (n + 2) → Γ) (ds : Fin (n + 2) → Fin (BB Γ σ))
    (h : Fin (n + 2)) (i : ℕ) : Fin (n + 2) → Cell Γ (BB Γ σ) :=
  fun j => if (j : ℕ) < i then ⟨t j, Digits.incT ds j, decide (j = h), tagOf j⟩
    else tapeOf t ds h j

section
variable (t : Fin (n + 2) → Γ) (ds : Fin (n + 2) → Fin (BB Γ σ)) (h : Fin (n + 2))

theorem tapeInc_zero : tapeInc t ds h 0 = tapeOf t ds h := by
  funext j; simp [tapeInc]

theorem tapeInc_full : tapeInc t ds h (n + 2) = tapeOf t (Digits.incT ds) h := by
  funext j; simp [tapeInc, tapeOf, j.isLt]

open Classical in
theorem inc_cell (i : ℕ) (hi : i < n + 2) :
    cstep D (.inc q (decide (Digits.CarryTo ds i))) (tapeInc t ds h i ⟨i, hi⟩) =
      (if (i : ℕ) = n + 1 then
        (if Digits.CarryTo ds (i + 1) then some (.acc, tapeInc t ds h (i + 1) ⟨i, hi⟩, .stay)
          else some (.back q, tapeInc t ds h (i + 1) ⟨i, hi⟩, .stay))
      else some (.inc q (decide (Digits.CarryTo ds (i + 1))), tapeInc t ds h (i + 1) ⟨i, hi⟩,
        .right)) := by
  classical
  have hcy : cyOut (decide (Digits.CarryTo ds i)) (tapeInc t ds h i ⟨i, hi⟩) =
      decide (Digits.CarryTo ds (i + 1)) := by
    have key := Digits.carryTo_succ ds hi
    have hc : (tapeInc t ds h i ⟨i, hi⟩).dg = ds ⟨i, hi⟩ := by simp [tapeInc, tapeOf]
    simp only [cyOut, hc]
    by_cases h1 : Digits.CarryTo ds i <;> by_cases h2 : Digits.IsMax (ds ⟨i, hi⟩)
    · have : Digits.CarryTo ds (i + 1) := key.mpr ⟨h1, h2⟩
      simp only [Digits.IsMax] at h2
      simp [h1, h2, this]
    · have : ¬ Digits.CarryTo ds (i + 1) := fun h' => h2 (key.mp h').2
      simp only [Digits.IsMax] at h2
      simp [h1, h2, this]
    · have : ¬ Digits.CarryTo ds (i + 1) := fun h' => h1 (key.mp h').1
      simp [h1, this]
    · have : ¬ Digits.CarryTo ds (i + 1) := fun h' => h1 (key.mp h').1
      simp [h1, this]
  have hcell : incCell (decide (Digits.CarryTo ds i)) (tapeInc t ds h i ⟨i, hi⟩) =
      tapeInc t ds h (i + 1) ⟨i, hi⟩ := by
    simp only [incCell, tapeInc, tapeOf, lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Digits.incT]
    by_cases hc : Digits.CarryTo ds i <;> simp [hc]
  have htag : (tapeInc t ds h i ⟨i, hi⟩).tag = tagOf ⟨i, hi⟩ := by
    simp [tapeInc, tapeOf]
  simp only [cstep, htag, hcy, hcell]
  by_cases hl : i = n + 1
  · simp [tagOf, hl]
  · have : tagOf (⟨i, hi⟩ : Fin (n + 2)) ≠ .R := by simp [tagOf, hl]; split_ifs <;> simp
    simp [this, hl]

theorem update_inc (i : ℕ) (hi : i < n + 2) :
    Function.update (tapeInc t ds h i) ⟨i, hi⟩ (tapeInc t ds h (i + 1) ⟨i, hi⟩) =
      tapeInc t ds h (i + 1) := by
  funext j
  rw [Function.update_apply]
  split_ifs with hj
  · rw [hj]
  · have : (j : ℕ) ≠ i := fun h' => hj (Fin.ext h')
    simp only [tapeInc]
    split_ifs <;> first | rfl | omega

open Classical in
theorem inc_run (q : σ) : ∀ i (hi : i < n + 2),
    Relation.ReflTransGen (S D) (.inc q true, ⟨0, by omega⟩, tapeOf t ds h)
      (.inc q (decide (Digits.CarryTo ds i)), ⟨i, hi⟩, tapeInc t ds h i) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [tapeInc_zero]
    simp only [Digits.carryTo_zero, decide_true]
    exact .refl
  | succ i ih =>
    intro hi
    refine (ih (by omega)).tail (next_eq D ?_ (move_right_lt _ hi) (update_inc t ds h i _))
    rw [inc_cell]
    have : i ≠ n + 1 := by omega
    simp [this]

theorem back_run (q : σ) : ∀ i (hi : i < n + 2), (h : ℕ) ≤ i →
    Relation.ReflTransGen (S D) (.back q, ⟨i, hi⟩, tapeOf t ds h) (.ready q, h, tapeOf t ds h) := by
  intro i
  induction i with
  | zero =>
    intro hi hh
    obtain rfl : h = ⟨0, hi⟩ := Fin.ext (Nat.le_zero.mp hh)
    exact .single (next_to D (d := .stay) (by simp [cstep, tapeOf]) rfl)
  | succ i ih =>
    intro hi hh
    by_cases heq : (h : ℕ) = i + 1
    · obtain rfl : h = ⟨i + 1, hi⟩ := Fin.ext heq
      exact .single (next_to D (d := .stay) (by simp [cstep, tapeOf]) rfl)
    · have hne : (⟨i + 1, hi⟩ : Fin (n + 2)) ≠ h := fun e => heq (by rw [← e])
      refine .head (next_to D (q' := .back q) (d := .left) ?_ (move_left_succ hi))
        (ih (by omega) (by omega))
      simp [cstep, tapeOf, hne]

/-- **After a step of `D`:** walk left, count, walk back (or accept on overflow). -/
theorem after_step (q : σ) :
    (¬ Digits.CarryTo ds (n + 2) → Relation.ReflTransGen (S D) (.goL q, h, tapeOf t ds h)
      (.ready q, h, tapeOf t (Digits.incT ds) h)) ∧
    (Digits.CarryTo ds (n + 2) →
      ∃ y, Relation.ReflTransGen (S D) (.goL q, h, tapeOf t ds h) y ∧ y.1 = .acc) := by
  classical
  have h1 := (goL_run D q t ds h h.val h.isLt).trans (inc_run D t ds h q (n + 1) (by omega))
  have hstep := inc_cell D (q := q) t ds h (n + 1) (by omega)
  simp only [↓reduceIte] at hstep
  have hmv : move (⟨n + 1, by omega⟩ : Fin (n + 2)) .stay = ⟨n + 1, by omega⟩ := rfl
  have hfull := update_inc t ds h (n + 1) (by omega)
  have hf' : tapeInc t ds h (n + 1 + 1) = tapeOf t (Digits.incT ds) h := tapeInc_full t ds h
  rw [hf'] at hfull hstep
  constructor
  · intro hc
    have hc' : ¬ Digits.CarryTo ds (n + 1 + 1) := hc
    simp only [hc', ↓reduceIte] at hstep
    exact (h1.tail (next_eq D hstep hmv hfull)).trans
      (back_run D t (Digits.incT ds) h q (n + 1) (by omega) (by omega))
  · intro hc
    have hc' : Digits.CarryTo ds (n + 1 + 1) := hc
    simp only [hc', ↓reduceIte] at hstep
    exact ⟨_, h1.tail (next_eq D hstep hmv hfull), rfl⟩

end

/-! ## From milestone to milestone -/

theorem tape_after (t : Fin (n + 2) → Γ) (ds : Fin (n + 2) → Fin (BB Γ σ)) (h h' : Fin (n + 2))
    (g' : Γ) :
    let T1 := Function.update (tapeOf t ds h) h {tapeOf t ds h h with g := g', mark := false}
    Function.update T1 h' {T1 h' with mark := true} = tapeOf (Function.update t h g') ds h' := by
  intro T1
  funext j
  by_cases hj' : j = h'
  · subst hj'
    by_cases hj : j = h
    · subst hj; simp [T1, tapeOf]
    · simp [T1, tapeOf, Function.update_of_ne hj]
  · by_cases hj : j = h
    · subst hj; simp [T1, tapeOf, hj']
    · simp [T1, tapeOf, hj, hj']

/-- **One step of `D`, simulated.** -/
theorem mile_step (d d' : Config Γ σ n) (ds : Fin (n + 2) → Fin (BB Γ σ)) (hq : d.1 ∉ D.accept)
    (hn : D.toNLBA.Next d d') :
    (¬ Digits.CarryTo ds (n + 2) →
      Relation.ReflTransGen (S D) (phi d ds) (phi d' (Digits.incT ds))) ∧
    (Digits.CarryTo ds (n + 2) →
      ∃ y, Relation.ReflTransGen (S D) (phi d ds) y ∧ y.1 = .acc) := by
  obtain ⟨q, h, t⟩ := d
  obtain ⟨q', g', dd, hs, rfl⟩ := hn
  have hs' : D.step q (t h) = some (q', g', dd) := hs
  have s1 : S D (phi (q, h, t) ds) (.mark q', move h dd,
      Function.update (tapeOf t ds h) h {tapeOf t ds h h with g := g', mark := false}) :=
    next_eq D (by simp [cstep, hq, tapeOf, hs']) rfl rfl
  have s2 := next_eq D (q := .mark q') (q' := .goL q') (h := move h dd) (d := .stay)
    (c' := {(Function.update (tapeOf t ds h) h
      {tapeOf t ds h h with g := g', mark := false}) (move h dd) with mark := true})
    (by simp [cstep]) rfl (tape_after t ds h (move h dd) g')
  have run := after_step D (Function.update t h g') ds (move h dd) q'
  constructor
  · intro hc
    exact ((Relation.ReflTransGen.single s1).tail s2).trans (run.1 hc)
  · intro hc
    obtain ⟨y, hy, hacc⟩ := run.2 hc
    exact ⟨y, ((Relation.ReflTransGen.single s1).tail s2).trans hy, hacc⟩

/-- `D` halts without accepting: the complement machine accepts. -/
theorem mile_halt (d : Config Γ σ n) (ds : Fin (n + 2) → Fin (BB Γ σ)) (hq : d.1 ∉ D.accept)
    (hn : ∀ d', ¬ D.toNLBA.Next d d') :
    S D (phi d ds) (.acc, d.2.1, tapeOf d.2.2 ds d.2.1) := by
  obtain ⟨q, h, t⟩ := d
  have hnone : D.step q (t h) = none := by
    cases hst : D.step q (t h) with
    | none => rfl
    | some m =>
      obtain ⟨q', g', dd⟩ := m
      exact absurd (⟨q', g', dd, hst, rfl⟩ : D.toNLBA.Next (q, h, t) _) (hn _)
  exact next_same D (q := .ready q) (h := h) (T := tapeOf t ds h) (d := .stay)
    (by simp [cstep, hq, tapeOf, hnone])

/-- `D` accepts: the complement machine rejects. -/
theorem mile_acc (d : Config Γ σ n) (ds : Fin (n + 2) → Fin (BB Γ σ)) (hq : d.1 ∈ D.accept) :
    S D (phi d ds) (.rej, d.2.1, tapeOf d.2.2 ds d.2.1) := by
  obtain ⟨q, h, t⟩ := d
  exact next_same D (q := .ready q) (h := h) (T := tapeOf t ds h) (d := .stay)
    (by simp [cstep, hq])

theorem init_eq (w : List α) :
    (compl D).toNLBA.init w = phi (D.toNLBA.init w) (fun _ => z0 D) := by
  simp only [NLBA.init, phi, Prod.mk.injEq, true_and]
  refine ⟨rfl, ?_⟩
  funext i
  simp only [NLBA.initTape, tapeOf, tagOf, DLBA.toNLBA, compl]
  by_cases h0 : (i : ℕ) = 0
  · have : i = 0 := Fin.ext h0
    simp [this]
  · have hi0 : i ≠ 0 := fun e => h0 (by rw [e]; rfl)
    by_cases h1 : (i : ℕ) - 1 < w.length
    · have : (i : ℕ) ≠ w.length + 1 := by omega
      simp [h1, hi0, this]
    · have : (i : ℕ) = w.length + 1 := by omega
      simp [hi0, this]

/-! ## The counting argument -/

theorem card_le (D : DLBA α Γ σ) (n : ℕ) : Fintype.card (Config Γ σ n) ≤ BB Γ σ ^ (n + 2) := by
  rw [config_card, BB, mul_pow, mul_pow]
  have h2 : 1 ≤ Fintype.card σ := Fintype.card_pos_iff.mpr ⟨D.start⟩
  have h1 : Fintype.card σ ≤ Fintype.card σ ^ (n + 2) := Nat.le_self_pow (by omega) _
  have h3 : n + 2 ≤ 2 ^ (n + 2) := (Nat.lt_two_pow_self).le
  calc Fintype.card σ * ((n + 2) * Fintype.card Γ ^ (n + 2))
      ≤ Fintype.card σ ^ (n + 2) * (2 ^ (n + 2) * Fintype.card Γ ^ (n + 2)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h3)
    _ = 2 ^ (n + 2) * Fintype.card σ ^ (n + 2) * Fintype.card Γ ^ (n + 2) := by ring

theorem det_to_stuck {C : Type} {R : C → C → Prop} (hdet : ∀ x y z, R x y → R x z → y = z)
    {x y z : C} (hy : Relation.ReflTransGen R x y) (hz : Relation.ReflTransGen R x z)
    (hst : ∀ u, ¬ R z u) : Relation.ReflTransGen R y z := by
  induction hy with
  | refl => exact hz
  | tail _ hbc ih =>
    rcases ih.cases_head with h | ⟨b', hb', hrest⟩
    · subst h; exact absurd hbc (hst _)
    · rw [hdet _ _ _ hbc hb']; exact hrest

/-- Steps of `D` out of non-accepting configurations. -/
def TT (D : DLBA α Γ σ) (x y : Config Γ σ n) : Prop := D.toNLBA.Next x y ∧ x.1 ∉ D.accept

omit [Fintype Γ] [Fintype σ] in
/-- If `D` reaches an accepting configuration, it reaches one through non-accepting ones. -/
theorem first_acc {x c : Config Γ σ n} (h : Relation.ReflTransGen D.toNLBA.Next x c)
    (hc : c.1 ∈ D.accept) : ∃ c', Relation.ReflTransGen (TT D) x c' ∧ c'.1 ∈ D.accept := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨c, .refl, hc⟩
  | @head a b hab _ ih =>
    obtain ⟨c', hr, hc'⟩ := ih
    by_cases ha : a.1 ∈ D.accept
    · exact ⟨a, .refl, ha⟩
    · exact ⟨c', hr.head ⟨hab, ha⟩, hc'⟩

/-- **If `D` does not accept, the complement machine accepts:** it follows `D` until `D`
halts or the counter overflows. -/
theorem compl_of_not (w : List α) (hw : w ∉ D.accepts) : w ∈ (compl D).accepts := by
  classical
  have hK : 0 < BB Γ σ ^ (w.length + 2) := pow_pos (BB_pos D) _
  have hnot : ∀ c, Relation.ReflTransGen D.toNLBA.Next (D.toNLBA.init w) c → c.1 ∉ D.accept :=
    fun c hc ha => hw ⟨c, hc, ha⟩
  have claim : ∀ j, j < BB Γ σ ^ (w.length + 2) →
      (∃ y, Relation.ReflTransGen (S D) ((compl D).toNLBA.init w) y ∧ y.1 = .acc) ∨
      ∃ c ds, Relation.ReflTransGen D.toNLBA.Next (D.toNLBA.init w) c ∧ Digits.val ds = j ∧
        Relation.ReflTransGen (S D) ((compl D).toNLBA.init w) (phi c ds) := by
    intro j
    induction j with
    | zero =>
      intro _
      right
      exact ⟨_, fun _ => z0 D, .refl, Digits.val_zero (BB_pos D), by rw [init_eq]⟩
    | succ j ih =>
      intro hj
      rcases ih (by omega) with hl | ⟨c, ds, hc, hv, hr⟩
      · exact Or.inl hl
      · by_cases hex : ∃ c', D.toNLBA.Next c c'
        · obtain ⟨c', hn⟩ := hex
          have hnc : ¬ Digits.CarryTo ds (w.length + 2) := by
            rw [Digits.allMax_iff]; omega
          right
          refine ⟨c', Digits.incT ds, hc.tail hn, ?_,
            hr.trans ((mile_step D c c' ds (hnot c hc) hn).1 hnc)⟩
          rw [Digits.val_incT, hv, Nat.mod_eq_of_lt hj]
        · exact Or.inl ⟨_, hr.tail (mile_halt D c ds (hnot c hc) fun d' h => hex ⟨d', h⟩), rfl⟩
  have hfin : ∃ y, Relation.ReflTransGen (S D) ((compl D).toNLBA.init w) y ∧ y.1 = .acc := by
    rcases claim (BB Γ σ ^ (w.length + 2) - 1) (by omega) with hl | ⟨c, ds, hc, hv, hr⟩
    · exact hl
    · by_cases hex : ∃ c', D.toNLBA.Next c c'
      · obtain ⟨c', hn⟩ := hex
        have hcar : Digits.CarryTo ds (w.length + 2) := by
          rw [Digits.allMax_iff]; omega
        obtain ⟨y, hy, hacc⟩ := (mile_step D c c' ds (hnot c hc) hn).2 hcar
        exact ⟨y, hr.trans hy, hacc⟩
      · exact ⟨_, hr.tail (mile_halt D c ds (hnot c hc) fun d' h => hex ⟨d', h⟩), rfl⟩
  obtain ⟨y, hy, hacc⟩ := hfin
  exact ⟨y, hy, hacc⟩

/-- **If `D` accepts, the complement machine reaches `rej`** within the counter's range. -/
theorem reach_rej (w : List α) (hw : w ∈ D.accepts) :
    ∃ y, Relation.ReflTransGen (S D) ((compl D).toNLBA.init w) y ∧ y.1 = .rej := by
  classical
  obtain ⟨c, hc, hacc⟩ := hw
  obtain ⟨c', hc', hacc'⟩ := first_acc D hc hacc
  obtain ⟨k, hk⟩ := exists_within_of_reflTransGen hc'
  have hk' := Counting.within_card_pred hk
  have claim : ∀ k (c : Config Γ σ w.length), Within (TT D) k (D.toNLBA.init w) c →
      k < BB Γ σ ^ (w.length + 2) → ∃ ds, Digits.val ds ≤ k ∧
        Relation.ReflTransGen (S D) ((compl D).toNLBA.init w) (phi c ds) := by
    intro k
    induction k with
    | zero =>
      intro c hc _
      rw [within_zero] at hc
      subst hc
      exact ⟨fun _ => z0 D, le_of_eq (Digits.val_zero (BB_pos D)), by rw [init_eq]⟩
    | succ k ih =>
      intro c hc hk
      rcases hc with hc | ⟨x, hx, hn, hxa⟩
      · obtain ⟨ds, hv, hr⟩ := ih c hc (by omega)
        exact ⟨ds, by omega, hr⟩
      · obtain ⟨ds, hv, hr⟩ := ih x hx (by omega)
        have hnc : ¬ Digits.CarryTo ds (w.length + 2) := by
          rw [Digits.allMax_iff]; omega
        refine ⟨Digits.incT ds, ?_, hr.trans ((mile_step D x c ds hxa hn).1 hnc)⟩
        rw [Digits.val_incT, Nat.mod_eq_of_lt (by omega)]
        omega
  obtain ⟨ds, -, hr⟩ := claim _ c' hk' (by
    have := card_le D w.length; have := pow_pos (BB_pos D) (w.length + 2); omega)
  exact ⟨_, hr.tail (mile_acc D c' ds hacc'), rfl⟩

/-- **If `D` accepts, the complement machine does not:** it reaches `rej`, and being
deterministic it has no other run. -/
theorem not_of_accepts (w : List α) (hw : w ∈ D.accepts) : w ∉ (compl D).accepts := by
  obtain ⟨⟨q0, h0, T0⟩, hz, hq0⟩ := reach_rej D w hw
  change q0 = .rej at hq0
  subst hq0
  rintro ⟨⟨q, h, T⟩, hy, hyacc⟩
  have hq : q = .acc := hyacc
  subst hq
  have hdet : ∀ x y z : Config (Cell Γ (BB Γ σ)) (St σ) w.length, S D x y → S D x z → y = z :=
    fun _ _ _ => (compl D).next_unique
  have h1 := det_to_stuck hdet hy hz (fun u => stuck_rej D _ _ u)
  rcases h1.cases_head with h' | ⟨b, hb, -⟩
  · simp at h'
  · exact stuck_acc D _ _ _ hb

/-- **The complement machine always halts**: its run reaches `acc` or `rej`, where it has no
move. -/
theorem compl_halts (w : List α) : ∃ y, Relation.ReflTransGen (S D) ((compl D).toNLBA.init w) y ∧
    ∀ u, ¬ S D y u := by
  by_cases hw : w ∈ D.accepts
  · obtain ⟨⟨q, h, T⟩, hy, hq⟩ := reach_rej D w hw
    change q = .rej at hq
    subst hq
    exact ⟨_, hy, stuck_rej D h T⟩
  · obtain ⟨⟨q, h, T⟩, hy, hq⟩ := compl_of_not D w hw
    change q = .acc at hq
    subst hq
    exact ⟨_, hy, stuck_acc D h T⟩

/-- **The complement machine accepts exactly the words `D` does not accept.** -/
theorem accepts_compl : (compl D).accepts = (D.accepts)ᶜ := by
  ext w
  exact ⟨fun h hw => not_of_accepts D w hw h, compl_of_not D w⟩

end Automata.LBA.DetCompl

namespace Automata.LBA

/-- **Deterministic context-sensitive languages are closed under complement**
(a halting DLBA is obtained by counting steps). -/
theorem dcsl_compl {α : Type} {L : Set (List α)} (h : L ∈ DCSL α) : Lᶜ ∈ DCSL α := by
  obtain ⟨Γ, σ, hΓ, hσ, D, rfl⟩ := h
  exact ⟨_, _, inferInstance, inferInstance, DetCompl.compl D, DetCompl.accepts_compl D⟩

end Automata.LBA
