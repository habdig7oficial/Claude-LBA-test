/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# Reachability between two configurations is context-sensitive

Fix an NLBA `M`. Its **configuration graph** on tapes of `n + 2` cells has the
configurations as vertices and `M.Next` as edges. This file defines the *s–t reachability
problem* of that graph as a language, `ReachL M`, and shows it is context-sensitive
(`reach_csl`).

**Instances.** A word `u` of length `n` over pairs of cells `(a, b)` describes two
configurations on `n + 2` cells, one per track:

* cell `0` holds `M.lmark` and cell `n + 1` holds `M.rmark` (they are not written in `u`);
* cell `i ∈ [1, n]` holds the symbol of track letter `i`;
* the head is on the **first** cell whose track letter carries a state, in that state.

`u ∈ ReachL M` iff the configuration on track `a` reaches the one on track `b`.

**The machine `R M`** decides this with the cells of `u` as its tape. Its tape is aligned
with `M`'s: its own endmarker cells play the roles of `M`'s cells `0` and `n + 1`. It

1. walks right to the first `a`-mark (phase `find`) and then becomes `M` (phase `sim`);
2. guesses when `M` has reached the target and checks it: the head cell carries the `b`-mark
   with the current state (switch to `chk`), no `b`-mark lies to its left (`chk`, walking
   left), and every cell holds the `b`-symbol (`cmp`, walking right).
-/

namespace Automata.LBA.Reach

open Relation

variable {α Γ σ : Type}

/-- One cell of a configuration track: a tape symbol, and a state if the head is here. -/
abbrev Cell (Γ σ : Type) := Γ × Option σ

/-- A letter of an instance: a cell of the start track and a cell of the target track. -/
abbrev Ltr (Γ σ : Type) := Cell Γ σ × Cell Γ σ

/-- The instance letter at tape cell `j` (`none` at the two endmarker cells). -/
def cellAt (u : List (Ltr Γ σ)) (j : Fin (u.length + 2)) : Option (Ltr Γ σ) :=
  if (j : ℕ) = 0 then none else u[(j : ℕ) - 1]?

/-- The tape described by the track `p` of `u`. -/
def tapeOf (M : NLBA α Γ σ) (p : Ltr Γ σ → Cell Γ σ) (u : List (Ltr Γ σ))
    (j : Fin (u.length + 2)) : Γ :=
  match cellAt u j with
  | some x => (p x).1
  | none => if (j : ℕ) = 0 then M.lmark else M.rmark

/-- The state mark of track `p` at cell `j`. -/
def mk (p : Ltr Γ σ → Cell Γ σ) (u : List (Ltr Γ σ)) (j : Fin (u.length + 2)) : Option σ :=
  (cellAt u j).bind fun x => (p x).2

/-- `c` is the configuration described by the track `p` of `u`. -/
def Dec (M : NLBA α Γ σ) (p : Ltr Γ σ → Cell Γ σ) (u : List (Ltr Γ σ))
    (c : Config Γ σ u.length) : Prop :=
  c.2.2 = tapeOf M p u ∧ mk p u c.2.1 = some c.1 ∧ ∀ j, j < c.2.1 → mk p u j = none

/-- **The reachability problem of `M`'s configuration graph.** -/
def ReachL (M : NLBA α Γ σ) : Set (List (Ltr Γ σ)) :=
  {u | ∃ c₁ c₂, Dec M Prod.fst u c₁ ∧ Dec M Prod.snd u c₂ ∧ ReflTransGen M.Next c₁ c₂}

theorem cellAt_none_iff (u : List (Ltr Γ σ)) (j : Fin (u.length + 2)) :
    cellAt u j = none ↔ (j : ℕ) = 0 ∨ (j : ℕ) = u.length + 1 := by
  have := j.isLt
  unfold cellAt
  by_cases h0 : (j : ℕ) = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, List.getElem?_eq_none_iff, false_or]
    omega

theorem cellAt_some (u : List (Ltr Γ σ)) (j : Fin (u.length + 2)) (h1 : 1 ≤ (j : ℕ))
    (h2 : (j : ℕ) ≤ u.length) : ∃ x, cellAt u j = some x := by
  rcases h : cellAt u j with _ | x
  · rw [cellAt_none_iff] at h
    omega
  · exact ⟨x, rfl⟩

theorem mk_some {p : Ltr Γ σ → Cell Γ σ} {u : List (Ltr Γ σ)} {j : Fin (u.length + 2)}
    {q : σ} (h : mk p u j = some q) : ∃ x, cellAt u j = some x ∧ (p x).2 = some q := by
  unfold mk at h
  rcases hc : cellAt u j with _ | x
  · simp [hc] at h
  · simp only [hc, Option.bind_some] at h
    exact ⟨x, rfl, h⟩

theorem mk_of {p : Ltr Γ σ → Cell Γ σ} {u : List (Ltr Γ σ)} {j : Fin (u.length + 2)}
    {x : Ltr Γ σ} (h : cellAt u j = some x) : mk p u j = (p x).2 := by
  simp [mk, h]

theorem tapeOf_of {M : NLBA α Γ σ} {p : Ltr Γ σ → Cell Γ σ} {u : List (Ltr Γ σ)}
    {j : Fin (u.length + 2)} {x : Ltr Γ σ} (h : cellAt u j = some x) :
    tapeOf M p u j = (p x).1 := by
  simp [tapeOf, h]

theorem some_lt {u : List (Ltr Γ σ)} {j : Fin (u.length + 2)} {x : Ltr Γ σ}
    (hx : cellAt u j = some x) : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ u.length := by
  have h' : ¬ ((j : ℕ) = 0 ∨ (j : ℕ) = u.length + 1) := by
    rw [← cellAt_none_iff]
    simp [hx]
  have := j.isLt
  omega

theorem mk_lt {p : Ltr Γ σ → Cell Γ σ} {u : List (Ltr Γ σ)} {j : Fin (u.length + 2)}
    {q : σ} (h : mk p u j = some q) : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ u.length := by
  obtain ⟨x, hx, -⟩ := mk_some h
  have h' : ¬ ((j : ℕ) = 0 ∨ (j : ℕ) = u.length + 1) := by
    rw [← cellAt_none_iff]
    simp [hx]
  have := j.isLt
  omega

/-! ## The machine -/

/-- The states of `R M`. -/
inductive RS (σ : Type)
  /-- the first step, off the left endmarker -/
  | f0
  /-- walk right to the first `a`-mark -/
  | find
  /-- run `M`, in state `q` -/
  | sim (q : σ)
  /-- walk left, checking that no `b`-mark lies left of the head -/
  | chk
  /-- walk right, comparing every cell with the `b`-track -/
  | cmp
  /-- accept -/
  | acc
  deriving Fintype

/-- A cell of `R M`: `M`'s current symbol, and the instance letter (none at the ends). -/
abbrev RT (Γ σ : Type) := Γ × Option (Ltr Γ σ)

/-- The moves of `R M`. -/
def rstep (M : NLBA α Γ σ) : RS σ → RT Γ σ → Set (RS σ × RT Γ σ × Dir)
  | .f0, c => {(.find, c, .right)}
  | .find, c => {y | ∃ x, c.2 = some x ∧
      ((∃ q, x.1.2 = some q ∧ y = (.sim q, c, .stay)) ∨ (x.1.2 = none ∧ y = (.find, c, .right)))}
  | .sim q, c => {y | (∃ q' g' d, (q', g', d) ∈ M.step q c.1 ∧ y = (.sim q', (g', c.2), d)) ∨
      (∃ x, c.2 = some x ∧ x.2.2 = some q ∧ y = (.chk, c, .left))}
  | .chk, c => {y | (∃ x, c.2 = some x ∧ x.2.2 = none ∧ y = (.chk, c, .left)) ∨
      (c.2 = none ∧ c.1 = M.lmark ∧ y = (.cmp, c, .right))}
  | .cmp, c => {y | (∃ x, c.2 = some x ∧ c.1 = x.2.1 ∧ y = (.cmp, c, .right)) ∨
      (c.2 = none ∧ c.1 = M.rmark ∧ y = (.acc, c, .stay))}
  | .acc, _ => ∅

/-- **The reachability machine.** -/
def R (M : NLBA α Γ σ) : NLBA (Ltr Γ σ) (RT Γ σ) (RS σ) where
  embed x := (x.1.1, some x)
  lmark := (M.lmark, none)
  rmark := (M.rmark, none)
  step := rstep M
  start := .f0
  accept := {.acc}

/-- The tape of `R M` when `M`'s tape is `t`. -/
def rt (u : List (Ltr Γ σ)) (t : Fin (u.length + 2) → Γ) : Fin (u.length + 2) → RT Γ σ :=
  fun j => (t j, cellAt u j)

variable (M : NLBA α Γ σ) (u : List (Ltr Γ σ))

theorem init_tape : (R M).initTape u = rt u (tapeOf M Prod.fst u) := by
  funext j
  have := j.isLt
  by_cases h0 : (j : ℕ) = 0
  · simp [NLBA.initTape, rt, tapeOf, cellAt, h0, R]
  · by_cases h1 : (j : ℕ) - 1 < u.length
    · simp [NLBA.initTape, rt, tapeOf, cellAt, h0, h1, R]
    · have h2 : u.length ≤ (j : ℕ) - 1 := by omega
      simp [NLBA.initTape, rt, tapeOf, cellAt, h0, h1, R]

theorem rt_update (t : Fin (u.length + 2) → Γ) (h : Fin (u.length + 2)) (g : Γ) :
    Function.update (rt u t) h (g, cellAt u h) = rt u (Function.update t h g) := by
  funext j
  by_cases hj : j = h
  · subst hj
    simp [rt]
  · simp [rt, Function.update_of_ne hj]

theorem rt_self (t : Fin (u.length + 2) → Γ) (h : Fin (u.length + 2)) :
    Function.update (rt u t) h (t h, cellAt u h) = rt u t :=
  Function.update_eq_self_iff.mpr rfl

variable {M u}

/-- One move of `R M`, read off its step set. -/
theorem nx {s s' : RS σ} {h : Fin (u.length + 2)} {t : Fin (u.length + 2) → Γ}
    {c : RT Γ σ} {d : Dir} (hm : (s', c, d) ∈ rstep M s (t h, cellAt u h)) :
    (R M).Next (s, h, rt u t) (s', move h d, Function.update (rt u t) h c) :=
  ⟨s', c, d, hm, rfl⟩

/-! ## Soundness -/

/-- What every reachable configuration of `R M` satisfies. -/
def Inv (M : NLBA α Γ σ) (u : List (Ltr Γ σ)) (c : Config (RT Γ σ) (RS σ) u.length) :
    Prop :=
  ∃ t, c.2.2 = rt u t ∧ match c.1 with
  | .f0 => t = tapeOf M Prod.fst u ∧ (c.2.1 : ℕ) = 0
  | .find => t = tapeOf M Prod.fst u ∧ 1 ≤ (c.2.1 : ℕ) ∧
      ∀ j, j < c.2.1 → mk Prod.fst u j = none
  | .sim q => ∃ c₁, Dec M Prod.fst u c₁ ∧ ReflTransGen M.Next c₁ (q, c.2.1, t)
  | .chk => ∃ c₁ c₂, Dec M Prod.fst u c₁ ∧ ReflTransGen M.Next c₁ c₂ ∧ c₂.2.2 = t ∧
      c.2.1 < c₂.2.1 ∧ mk Prod.snd u c₂.2.1 = some c₂.1 ∧
      ∀ j, c.2.1 < j → j < c₂.2.1 → mk Prod.snd u j = none
  | .cmp => ∃ c₁ c₂, Dec M Prod.fst u c₁ ∧ ReflTransGen M.Next c₁ c₂ ∧ c₂.2.2 = t ∧
      1 ≤ (c.2.1 : ℕ) ∧ mk Prod.snd u c₂.2.1 = some c₂.1 ∧
      (∀ j, j < c₂.2.1 → mk Prod.snd u j = none) ∧
      ∀ j, j < c.2.1 → t j = tapeOf M Prod.snd u j
  | .acc => u ∈ ReachL M

theorem move_right_val' {m : ℕ} (x : Fin (m + 1)) :
    (move x .right : ℕ) = if (x : ℕ) + 1 < m + 1 then (x : ℕ) + 1 else x := by
  simp only [move]
  split_ifs <;> rfl

theorem inv_init : Inv M u ((R M).init u) :=
  ⟨tapeOf M Prod.fst u, init_tape M u, rfl, rfl⟩

theorem inv_step {c c' : Config (RT Γ σ) (RS σ) u.length} (hc : Inv M u c)
    (hn : (R M).Next c c') : Inv M u c' := by
  obtain ⟨s, h, T⟩ := c
  obtain ⟨t, hT, hI⟩ := hc
  simp only at hT
  subst hT
  obtain ⟨s', g', d, hm, rfl⟩ := hn
  change (s', g', d) ∈ rstep M s (t h, cellAt u h) at hm
  cases s with
  | f0 =>
    dsimp only at hI
    obtain ⟨rfl, h0⟩ := hI
    simp only [rstep, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    dsimp only [Inv]
    refine ⟨tapeOf M Prod.fst u, rt_self u _ h, rfl, ?_, ?_⟩
    · rw [move_right_val']
      split_ifs <;> omega
    · intro j hj
      have : (j : ℕ) = 0 := by
        have := (Fin.lt_def.mp hj)
        rw [move_right_val'] at this
        split_ifs at this <;> omega
      rw [mk, (cellAt_none_iff u j).mpr (Or.inl this)]
      rfl
  | find =>
    dsimp only at hI
    dsimp only [rstep, Set.mem_ofPred_eq] at hm
    obtain ⟨rfl, h1, hb⟩ := hI
    obtain ⟨x, hx, ⟨q, hq, he⟩ | ⟨hq, he⟩⟩ := hm
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      dsimp only [Inv]
      refine ⟨tapeOf M Prod.fst u, rt_self u _ h, ⟨q, h, tapeOf M Prod.fst u⟩, ⟨rfl, ?_, hb⟩,
        .refl⟩
      rw [mk_of hx, hq]
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      dsimp only [Inv]
      refine ⟨tapeOf M Prod.fst u, rt_self u _ h, rfl, ?_, ?_⟩
      · rw [move_right_val']
        split_ifs <;> omega
      · intro j hj
        by_cases hjh : j = h
        · rw [hjh, mk_of hx, hq]
        · have hj' := Fin.lt_def.mp hj
          rw [move_right_val'] at hj'
          exact hb j (Fin.lt_def.mpr (by
            have : (j : ℕ) ≠ h := fun e => hjh (Fin.ext e)
            split_ifs at hj' <;> omega))
  | sim q =>
    dsimp only at hI
    dsimp only [rstep, Set.mem_ofPred_eq] at hm
    obtain ⟨c₁, hd, hr⟩ := hI
    rcases hm with ⟨q', g, d, hs, he⟩ | ⟨x, hx, hq, he⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      dsimp only [Inv]
      refine ⟨Function.update t h g, rt_update u t h g, c₁, hd, hr.tail ⟨q', g, d, hs, rfl⟩⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      dsimp only [Inv]
      have h1 : 1 ≤ (h : ℕ) := (some_lt hx).1
      refine ⟨t, rt_self u t h, c₁, (q, h, t), hd, hr, rfl, ?_, ?_, ?_⟩
      · change ((move h .left : Fin _) : ℕ) < h
        simp only [move]
        omega
      · rw [mk_of hx, hq]
      · intro j hj1 hj2
        have : ((move h .left : Fin _) : ℕ) = h - 1 := rfl
        dsimp only at hj1 hj2
        have := Fin.lt_def.mp hj1
        have := Fin.lt_def.mp hj2
        omega
  | chk =>
    dsimp only at hI
    dsimp only [rstep, Set.mem_ofPred_eq] at hm
    obtain ⟨c₁, c₂, hd, hr, rfl, hlt, hm2, hb⟩ := hI
    obtain ⟨x2, hx2, -⟩ := mk_some hm2
    have hle := mk_lt hm2
    rcases hm with ⟨x, hx, hq, he⟩ | ⟨hx, hg, he⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      dsimp only [Inv]
      refine ⟨c₂.2.2, rt_self u _ h, c₁, c₂, hd, hr, rfl, ?_, hm2, ?_⟩
      · change ((move h .left : Fin _) : ℕ) < c₂.2.1
        have := Fin.lt_def.mp hlt
        simp only [move]
        omega
      · intro j hj1 hj2
        have h1 : ((move h .left : Fin _) : ℕ) = h - 1 := rfl
        have hj1' := Fin.lt_def.mp hj1
        rw [h1] at hj1'
        by_cases hjh : j = h
        · rw [hjh, mk_of hx, hq]
        · have : (j : ℕ) ≠ h := fun e => hjh (Fin.ext e)
          have hh1 : 1 ≤ (h : ℕ) := (some_lt hx).1
          exact hb j (Fin.lt_def.mpr (by omega)) hj2
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      dsimp only [Inv]
      have h0 : (h : ℕ) = 0 := by
        have := (cellAt_none_iff u h).mp hx
        have := Fin.lt_def.mp hlt
        omega
      refine ⟨c₂.2.2, rt_self u _ h, c₁, c₂, hd, hr, rfl, ?_, hm2, ?_, ?_⟩
      · rw [move_right_val']
        split_ifs <;> omega
      · intro j hj
        by_cases hj0 : (j : ℕ) = 0
        · rw [mk, (cellAt_none_iff u j).mpr (Or.inl hj0)]
          rfl
        · exact hb j (Fin.lt_def.mpr (by omega)) hj
      · intro j hj
        have hj' := Fin.lt_def.mp hj
        rw [move_right_val'] at hj'
        have hj0 : (j : ℕ) = 0 := by split_ifs at hj' <;> omega
        have e : j = h := Fin.ext (by omega)
        subst e
        simp only [tapeOf, hx, hj0, ↓reduceIte]
        exact hg
  | cmp =>
    dsimp only at hI
    dsimp only [rstep, Set.mem_ofPred_eq] at hm
    obtain ⟨c₁, c₂, hd, hr, rfl, h1, hm2, hb, hpre⟩ := hI
    rcases hm with ⟨x, hx, hq, he⟩ | ⟨hx, hg, he⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      dsimp only [Inv]
      refine ⟨c₂.2.2, rt_self u _ h, c₁, c₂, hd, hr, rfl, ?_, hm2, hb, ?_⟩
      · rw [move_right_val']
        split_ifs <;> omega
      · intro j hj
        by_cases hjh : j = h
        · rw [hjh, tapeOf_of hx]
          exact hq
        · have hj' := Fin.lt_def.mp hj
          rw [move_right_val'] at hj'
          have : (j : ℕ) ≠ h := fun e => hjh (Fin.ext e)
          exact hpre j (Fin.lt_def.mpr (by split_ifs at hj' <;> omega))
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      dsimp only [Inv]
      have hl : (h : ℕ) = u.length + 1 := by
        have := (cellAt_none_iff u h).mp hx
        omega
      refine ⟨c₂.2.2, rt_self u _ h, c₁, c₂, hd, ⟨?_, hm2, hb⟩, hr⟩
      funext j
      by_cases hjh : j = h
      · subst hjh
        simp only [tapeOf, hx, hl, ↓reduceIte, Nat.add_one_ne_zero]
        exact hg
      · have : (j : ℕ) ≠ h := fun e => hjh (Fin.ext e)
        exact hpre j (Fin.lt_def.mpr (by have := j.isLt; omega))
  | acc => simp [rstep] at hm

theorem sound (hu : u ∈ (R M).accepts) : u ∈ ReachL M := by
  obtain ⟨c, hr, hc⟩ := hu
  have hI : Inv M u c := by
    clear hc
    induction hr with
    | refl => exact inv_init
    | tail _ hn ih => exact inv_step ih hn
  obtain ⟨s, h, T⟩ := c
  change s = .acc at hc
  subst hc
  obtain ⟨t, -, hI⟩ := hI
  exact hI

/-! ## Completeness -/

/-- A move that keeps the cell, landing on `h'`. -/
theorem nx' {s s' : RS σ} {h h' : Fin (u.length + 2)} {t : Fin (u.length + 2) → Γ} {d : Dir}
    (hm : (s', (t h, cellAt u h), d) ∈ rstep M s (t h, cellAt u h))
    (hh : (move h d : ℕ) = h') : (R M).Next (s, h, rt u t) (s', h', rt u t) := by
  have := nx hm
  rw [rt_self, Fin.ext hh] at this
  exact this

theorem walkR {s : RS σ} {t : Fin (u.length + 2) → Γ} {a b : ℕ} (hab : a ≤ b)
    (hb : b < u.length + 2)
    (hs : ∀ j : Fin (u.length + 2), a ≤ (j : ℕ) → (j : ℕ) < b →
      (s, (t j, cellAt u j), Dir.right) ∈ rstep M s (t j, cellAt u j)) :
    ReflTransGen (R M).Next (s, ⟨a, by omega⟩, rt u t) (s, ⟨b, hb⟩, rt u t) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact .refl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact .refl
    · refine (ih (by omega) (by omega) fun j h1 h2 => hs j h1 (by omega)).tail
        (nx' (hs ⟨b, by omega⟩ (by simp only; omega) (by simp only; omega)) ?_)
      rw [move_right_val']
      simp only
      split_ifs <;> omega

theorem walkL {s : RS σ} {t : Fin (u.length + 2) → Γ} {a b : ℕ} (hab : a ≤ b)
    (hb : b < u.length + 2)
    (hs : ∀ j : Fin (u.length + 2), a < (j : ℕ) → (j : ℕ) ≤ b →
      (s, (t j, cellAt u j), Dir.left) ∈ rstep M s (t j, cellAt u j)) :
    ReflTransGen (R M).Next (s, ⟨b, hb⟩, rt u t) (s, ⟨a, by omega⟩, rt u t) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact .refl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact .refl
    · refine (ReflTransGen.single (nx' (hs ⟨b + 1, hb⟩ (by simp only; omega) le_rfl) ?_)).trans
        (ih (by omega) (by omega) fun j h1 h2 => hs j h1 (by omega))
      rfl

theorem lift {c c' : Config Γ σ u.length} (h : M.Next c c') :
    (R M).Next (.sim c.1, c.2.1, rt u c.2.2) (.sim c'.1, c'.2.1, rt u c'.2.2) := by
  obtain ⟨q', g', d, hs, rfl⟩ := h
  have := nx (M := M) (s := .sim c.1) (s' := .sim q') (c := (g', cellAt u c.2.1)) (d := d)
    (h := c.2.1) (t := c.2.2) (Or.inl ⟨q', g', d, hs, rfl⟩)
  rwa [rt_update] at this

theorem lift_star {c c' : Config Γ σ u.length} (h : ReflTransGen M.Next c c') :
    ReflTransGen (R M).Next (.sim c.1, c.2.1, rt u c.2.2) (.sim c'.1, c'.2.1, rt u c'.2.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hn ih => exact ih.tail (lift hn)

theorem complete (hu : u ∈ ReachL M) : u ∈ (R M).accepts := by
  obtain ⟨⟨q₁, h₁, t₁⟩, ⟨q₂, h₂, t₂⟩, ⟨ht₁, hm₁, hb₁⟩, ⟨ht₂, hm₂, hb₂⟩, hr⟩ := hu
  dsimp only at ht₁ hm₁ hb₁ ht₂ hm₂ hb₂
  subst ht₁ ht₂
  obtain ⟨x₁, hx₁, hq₁⟩ := mk_some hm₁
  obtain ⟨x₂, hx₂, hq₂⟩ := mk_some hm₂
  have l₁ := some_lt hx₁
  have l₂ := some_lt hx₂
  refine ⟨(.acc, ⟨u.length + 1, by omega⟩, rt u (tapeOf M Prod.snd u)), ?_, rfl⟩
  have e0 : (R M).init u = (.f0, ⟨0, by omega⟩, rt u (tapeOf M Prod.fst u)) := by
    rw [NLBA.init, init_tape]
    rfl
  rw [e0]
  -- leave the left endmarker
  refine (ReflTransGen.single (nx' (s' := .find) (h' := ⟨1, by omega⟩)
    (Set.mem_singleton _) ?_)).trans ?_
  · rw [move_right_val']
    simp only
    split_ifs <;> omega
  -- walk to the first `a`-mark
  refine (walkR (a := 1) (b := h₁) (by omega) h₁.isLt fun j hj1 hj2 => ?_).trans ?_
  · obtain ⟨x, hx⟩ := cellAt_some u j hj1 (by omega)
    have := hb₁ j (Fin.lt_def.mpr hj2)
    rw [mk_of hx] at this
    exact ⟨x, hx, Or.inr ⟨this, rfl⟩⟩
  -- become `M`
  refine (ReflTransGen.single (nx' (M := M) (s := .find) (s' := .sim q₁) (h := h₁) (h' := h₁)
    (t := tapeOf M Prod.fst u) (d := .stay) ⟨x₁, hx₁, Or.inl ⟨q₁, hq₁, rfl⟩⟩
    rfl)).trans ?_
  refine (lift_star (u := u) hr).trans ?_
  -- the target is reached: check it
  refine (ReflTransGen.single (nx' (M := M) (s := .sim q₂) (s' := .chk) (h := h₂)
    (h' := ⟨h₂ - 1, by omega⟩) (t := tapeOf M Prod.snd u) (d := .left)
    (Or.inr ⟨x₂, hx₂, hq₂, rfl⟩) rfl)).trans ?_
  refine (walkL (a := 0) (b := h₂ - 1) (by omega) (by omega) fun j hj1 hj2 => ?_).trans ?_
  · obtain ⟨x, hx⟩ := cellAt_some u j hj1 (by omega)
    have := hb₂ j (Fin.lt_def.mpr (by omega))
    rw [mk_of hx] at this
    exact Or.inl ⟨x, hx, this, rfl⟩
  have c0 : cellAt u ⟨0, by omega⟩ = none := (cellAt_none_iff u _).mpr (Or.inl rfl)
  refine (ReflTransGen.single (nx' (M := M) (s := .chk) (s' := .cmp) (h := ⟨0, by omega⟩)
    (h' := ⟨1, by omega⟩) (t := tapeOf M Prod.snd u) (d := .right)
    (Or.inr ⟨c0, by rw [tapeOf, c0]; rfl, rfl⟩) ?_)).trans ?_
  · rw [move_right_val']
    simp only
    split_ifs <;> omega
  refine (walkR (a := 1) (b := u.length + 1) (by omega) (by omega) fun j hj1 hj2 => ?_).trans ?_
  · obtain ⟨x, hx⟩ := cellAt_some u j hj1 (by omega)
    exact Or.inl ⟨x, hx, tapeOf_of hx, rfl⟩
  have cl : cellAt u ⟨u.length + 1, by omega⟩ = none := (cellAt_none_iff u _).mpr (Or.inr rfl)
  exact ReflTransGen.single (nx' (M := M) (s := .cmp) (s' := .acc)
    (h := ⟨u.length + 1, by omega⟩) (t := tapeOf M Prod.snd u) (d := .stay)
    (Or.inr ⟨cl, by simp [tapeOf, cl], rfl⟩) rfl)

/-- **`R M` decides the reachability problem of `M`.** -/
theorem accepts_R : (R M).accepts = ReachL M :=
  Set.ext fun _ => ⟨sound, complete⟩

/-- **Reachability in an LBA's configuration graph is context-sensitive.** -/
theorem reach_csl [Finite Γ] [Finite σ] (M : NLBA α Γ σ) : ReachL M ∈ CSL (Ltr Γ σ) :=
  have := Fintype.ofFinite Γ
  have := Fintype.ofFinite σ
  ⟨_, _, inferInstance, inferInstance, R M, accepts_R⟩

end Automata.LBA.Reach
