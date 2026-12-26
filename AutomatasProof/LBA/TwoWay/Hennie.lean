/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.TwoWay.Crossing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# B5: linear-time LBAs (Hennie's theorem)

`LinTime M a d`: **every** run of `M` on every input of length `n` has at most `a · n + d`
steps (the *strong* measure: all runs count, not only the accepting ones).

**Theorem (Hennie 1965; for nondeterministic machines see Tadaki–Yamakami–Lin 2010).** A
linear-time NLBA with finitely many states accepts a regular language (`linTime_regular`).
Every regular language has a linear-time DLBA (`dfaLBA_linTime`). So for linear-time machines
the LBA problem is solved:

  `LTCSL α = LTDCSL α = regular languages` (`ltcsl_eq_ltdcsl`, `ltcsl_eq_regular`).

Under the *weak* measure (only the shortest accepting run counts) this fails: one-tape
nondeterministic machines accept non-regular, even NP-complete, languages in linear time
(Wagner–Wechsung 1986; Michel 1991). That separation is not formalized here.

## The proof: cut and paste, at every boundary

1. **The logging machine `N M`** runs `M` and records in each cell `b` the crossing history
   of the boundary `b | b+1`: a move right out of `b` is logged in `b` at once; a move left
   into `b` sets a *pending* bit in the state, and the next step logs it. `N M` accepts the
   language of `M` and has the same run lengths (`accepts_N`, `linTime_N`).
2. **`hist_step`**: a step appends its new state to the history of exactly the boundary it
   crosses. So the history at `|u|` is the crossing history of `Crossing.lean`
   (`fstep_of`), and the histories add up to at most the run length (`sum_hist`).
3. **Cutting** (`cut`): if the histories at `|x|` and `|x y|` agree, the run on `x y z` is
   pasted, by `Crossing.paste`, from a left run on `x` and a right run on `z`. The logs stay
   on the tape, so the histories outside `y` survive.
4. **Hennie's count** (`hennie`): take a run whose history at `b` first exceeds `K`. The
   histories add up to `≤ a n + d`, so most boundaries have short histories. For long inputs
   two of them on the same side of `b` agree, and cutting gives a shorter input with the same
   long history. For short inputs `a n + d ≤ K` already. So all histories are bounded, and
   `Crossing.cb_regular` finishes the proof.
-/

namespace Automata.TwoWay

open Automata.LBA Relation

variable {α Γ σ : Type}

/-! ## Runs of exactly `k` steps -/

/-- `NS R k a b`: `b` is reached from `a` in exactly `k` steps. -/
inductive NS {C : Type} (R : C → C → Prop) : ℕ → C → C → Prop
  | refl (a : C) : NS R 0 a a
  | tail {k : ℕ} {a b c : C} : NS R k a b → R b c → NS R (k + 1) a c

section NS

variable {C D : Type} {R : C → C → Prop}

theorem NS.rtg {k : ℕ} {a b : C} (h : NS R k a b) : ReflTransGen R a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail hs

theorem ns_of_rtg {a b : C} (h : ReflTransGen R a b) : ∃ k, NS R k a b := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | tail _ hs ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .tail hk hs⟩

theorem NS.map {S : D → D → Prop} (f : C → D) (hf : ∀ a b, R a b → S (f a) (f b)) {k : ℕ}
    {a b : C} (h : NS R k a b) : NS S k (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (hf _ _ hs)

end NS

/-- **Linear time (strong measure)**: every run on an input of length `n` has at most
`a · n + d` steps. -/
def LinTime (M : NLBA α Γ σ) (a d : ℕ) : Prop :=
  ∀ (w : List α) (k : ℕ) (c : Config Γ σ w.length), NS M.Next k (M.init w) c →
    k ≤ a * w.length + d

/-! ## `ℕ`-tape runs and runs -/

section Tape

variable (M : NLBA α Γ σ)

/-- Counted `ℕ`-tape runs are runs of `M`. -/
theorem next_of_tsys (w : List α) {k : ℕ} {c : TC Γ σ}
    (h : NS (TStep M w) k (M.start, 0, cell M w) c) :
    ∃ h : c.2.1 < w.length + 2, NS M.Next k (M.init w) (c.1, ⟨c.2.1, h⟩, fun j => c.2.2 j) := by
  generalize hs : ((M.start, 0, cell M w) : TC Γ σ) = s at h
  induction h with
  | refl =>
    subst hs
    refine ⟨by simp, ?_⟩
    have ht : (fun j : Fin (w.length + 2) => cell M w j) = M.initTape w :=
      funext fun j => (initTape_eq M w j).symm
    dsimp only
    rw [ht, show (⟨0, by omega⟩ : Fin (w.length + 2)) = 0 from Fin.ext (by simp)]
    exact .refl _
  | @tail k a b c _ hn ih =>
    obtain ⟨h, hr⟩ := ih hs
    obtain ⟨g', d, hs, hp, ht⟩ := hn
    have hc : c.2.1 < w.length + 2 := by
      have := pmv_le (lim := w.length + 1) (i := b.2.1) d (by omega)
      omega
    refine ⟨hc, hr.tail ⟨c.1, g', d, hs, ?_⟩⟩
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) ?_)
    · change c.2.1 = (move (⟨b.2.1, h⟩ : Fin (w.length + 1 + 1)) d : ℕ)
      rw [move_val]
      exact hp
    · funext j
      change c.2.2 j = Function.update (fun j : Fin (w.length + 2) => b.2.2 j) ⟨b.2.1, h⟩ g' j
      rw [ht]
      by_cases hj : j = ⟨b.2.1, h⟩
      · subst hj
        simp
      · rw [Function.update_of_ne hj, Function.update_of_ne (fun e => hj (Fin.ext e))]

/-- A tape over `Fin`, extended to `ℕ` by the initial tape. -/
def tExt (w : List α) (t : Fin (w.length + 2) → Γ) (j : ℕ) : Γ :=
  if h : j < w.length + 2 then t ⟨j, h⟩ else cell M w j

/-- Runs of `M` are `ℕ`-tape runs. -/
theorem tsys_of_next (w : List α) {c : Config Γ σ w.length}
    (h : ReflTransGen M.Next (M.init w) c) :
    ReflTransGen (TStep M w) (M.start, 0, cell M w) (c.1, c.2.1, tExt M w c.2.2) := by
  induction h with
  | refl =>
    have : tExt M w (M.initTape w) = cell M w := by
      funext j
      unfold tExt
      split_ifs with hj
      · exact initTape_eq M w ⟨j, hj⟩
      · rfl
    simp only [NLBA.init, Fin.val_zero, this]
    exact .refl
  | @tail b c _ hn ih =>
    refine ih.tail ?_
    obtain ⟨q', g', d, hs, rfl⟩ := hn
    refine ⟨g', d, ?_, ?_, ?_⟩
    · dsimp only
      unfold tExt
      rw [dite_eq_left b.2.1.isLt]
      exact hs
    · exact move_val _ _
    · funext j
      dsimp only
      by_cases hj : j = b.2.1
      · subst hj
        simp [tExt]
      · rw [Function.update_of_ne hj]
        unfold tExt
        split_ifs with h1
        · rw [Function.update_of_ne (fun e => hj (by rw [← e]))]
        · rfl

end Tape

/-! ## The logging machine -/

/-- Which part of `⊢ w ⊣` a cell is. -/
inductive Side
  | L
  | M
  | R
  deriving DecidableEq

/-- A cell of `N M`: `M`'s symbol, the crossing history of its right boundary, its side. -/
abbrev LCell (Γ σ : Type) : Type := Γ × List (σ × Bool) × Side

/-- **The logging machine.** A state `(q, p)`: `M`'s state, and whether a crossing into the
current cell from the right is still to be logged. -/
def N (M : NLBA α Γ σ) : NLBA α (LCell Γ σ) (σ × Bool) where
  embed a := (M.embed a, [], .M)
  lmark := (M.lmark, [], .L)
  rmark := (M.rmark, [], .R)
  step p x := {y | ∃ q' g' d, (q', g', d) ∈ M.step p.1 x.1 ∧
    y = ((q', decide (d = .left ∧ x.2.2 ≠ .L)),
      (g', x.2.1 ++ (if p.2 = true then [p] else []) ++
        (if d = .right ∧ x.2.2 ≠ .R then [(q', false)] else []), x.2.2), d)}
  start := (M.start, false)
  accept := {p | p.1 ∈ M.accept}

section Proj

variable {M : NLBA α Γ σ} {n : ℕ}

/-- Forget the logs. -/
def pr (c : Config (LCell Γ σ) (σ × Bool) n) : Config Γ σ n := (c.1.1, c.2.1, fun j => (c.2.2 j).1)

theorem pr_next {c c' : Config (LCell Γ σ) (σ × Bool) n} (h : (N M).Next c c') :
    M.Next (pr c) (pr c') := by
  obtain ⟨q', g', d, ⟨q₀, g₀, d₀, hs, he⟩, rfl⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine ⟨_, _, _, hs, ?_⟩
  simp only [pr]
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  by_cases hj : j = c.2.1
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

theorem lift_next {c : Config (LCell Γ σ) (σ × Bool) n} {e : Config Γ σ n} (h : M.Next (pr c) e) :
    ∃ c', (N M).Next c c' ∧ pr c' = e := by
  obtain ⟨q', g', d, hs, rfl⟩ := h
  let x := c.2.2 c.2.1
  refine ⟨_, ⟨_, _, d, ⟨q', g', d, hs, rfl⟩, rfl⟩, ?_⟩
  simp only [pr]
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  by_cases hj : j = c.2.1
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

theorem pr_init (w : List α) : pr ((N M).init w) = M.init w := by
  simp only [pr, NLBA.init, NLBA.initTape]
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  dsimp only
  split_ifs with h0 h1
  · simp [NLBA.initTape, h0, N]
  · simp [NLBA.initTape, h0, h1, N]
  · simp [NLBA.initTape, h0, h1, N]

theorem lift_run (w : List α) {e : Config Γ σ w.length} (h : ReflTransGen M.Next (M.init w) e) :
    ∃ c, ReflTransGen (N M).Next ((N M).init w) c ∧ pr c = e := by
  induction h with
  | refl => exact ⟨_, .refl, pr_init w⟩
  | tail _ hs ih =>
    obtain ⟨c, hc, rfl⟩ := ih
    obtain ⟨c', hc', rfl⟩ := lift_next hs
    exact ⟨c', hc.tail hc', rfl⟩

theorem accepts_N : (N M).accepts = M.accepts := by
  ext w
  constructor
  · rintro ⟨c, hc, ha⟩
    refine ⟨pr c, ?_, ha⟩
    have := (ns_of_rtg hc).choose_spec.map pr fun _ _ h => pr_next h
    rw [pr_init] at this
    exact this.rtg
  · rintro ⟨e, he, ha⟩
    obtain ⟨c, hc, rfl⟩ := lift_run w he
    exact ⟨c, hc, ha⟩

theorem linTime_N {a d : ℕ} (h : LinTime M a d) : LinTime (N M) a d := by
  intro w k c hc
  have := hc.map pr fun _ _ h => pr_next h
  rw [pr_init] at this
  exact h w k _ this

end Proj

/-! ## Histories on the tape -/

section Hist

variable {M : NLBA α Γ σ}

/-- The side of cell `j` of `⊢ w ⊣`, `n = |w|`. -/
def side (n j : ℕ) : Side := if j = 0 then .L else if j ≤ n then .M else .R

theorem side_L {n j : ℕ} : side n j = .L ↔ j = 0 := by
  unfold side; split_ifs <;> simp_all

theorem side_R {n j : ℕ} : side n j = .R ↔ n < j := by
  unfold side; split_ifs <;> simp_all

theorem cell_N (w : List α) (j : ℕ) : cell (N M) w j = (cell M w j, [], side w.length j) := by
  unfold cell side
  by_cases h0 : j = 0
  · simp [h0, N]
  · by_cases h1 : j - 1 < w.length
    · simp [h0, h1, show j ≤ w.length by omega, N]
    · simp [h0, show ¬ j ≤ w.length by omega,
        List.getElem?_eq_none (by omega : w.length ≤ j - 1), N]

/-- Configurations of `N M` on the `ℕ`-tape. -/
abbrev NC (Γ σ : Type) : Type := TC (LCell Γ σ) (σ × Bool)

/-- **The crossing history of the boundary `b | b+1`**: the log in cell `b`, and the pending
crossing if the head has just come back into `b`. -/
def hist (c : NC Γ σ) (b : ℕ) : List (σ × Bool) :=
  (c.2.2 b).2.1 ++ (if c.1.2 = true ∧ c.2.1 = b then [c.1] else [])

/-- The head stays on the tape and the sides never change. -/
def HInv (w : List α) (c : NC Γ σ) : Prop :=
  c.2.1 ≤ w.length + 1 ∧ ∀ j, (c.2.2 j).2.2 = side w.length j

theorem hinv_init (w : List α) : HInv w ((N M).start, 0, cell (N M) w) :=
  ⟨Nat.zero_le _, fun j => by dsimp only; rw [cell_N]⟩

theorem hist_init (w : List α) (b : ℕ) : hist ((N M).start, 0, cell (N M) w) b = [] := by
  simp only [hist]
  rw [cell_N]
  simp [N]

/-- A step of `N M`, unfolded. -/
theorem tstep_N {w : List α} {c c' : NC Γ σ} (h : TStep (N M) w c c') :
    ∃ q' g d, (q', g, d) ∈ M.step c.1.1 (c.2.2 c.2.1).1 ∧
      c'.1 = (q', decide (d = .left ∧ (c.2.2 c.2.1).2.2 ≠ .L)) ∧
      c'.2.1 = pmv (w.length + 1) c.2.1 d ∧
      c'.2.2 = Function.update c.2.2 c.2.1 (g, (c.2.2 c.2.1).2.1 ++
        (if c.1.2 = true then [c.1] else []) ++
        (if d = .right ∧ (c.2.2 c.2.1).2.2 ≠ .R then [(q', false)] else []),
        (c.2.2 c.2.1).2.2) := by
  obtain ⟨g', d, ⟨q', g₀, d₀, hm, he⟩, hp, ht⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨h1, rfl, rfl⟩ := he
  exact ⟨q', g₀, d, hm, h1, hp, ht⟩

theorem hinv_step {w : List α} {c c' : NC Γ σ} (hI : HInv w c) (h : TStep (N M) w c c') :
    HInv w c' := by
  obtain ⟨q', g, d, -, -, hp, ht⟩ := tstep_N h
  refine ⟨by rw [hp]; exact pmv_le d hI.1, fun j => ?_⟩
  rw [ht]
  by_cases hj : j = c.2.1
  · subst hj
    simp [hI.2]
  · rw [Function.update_of_ne hj]
    exact hI.2 j

/-- **A step appends its new state to the history of the boundary it crosses, and only
there.** -/
theorem hist_step {w : List α} {c c' : NC Γ σ} (hI : HInv w c) (h : TStep (N M) w c c')
    (b : ℕ) :
    hist c' b = hist c b ++ (if (c.2.1 ≤ b ↔ c'.2.1 ≤ b) then [] else [c'.1]) := by
  obtain ⟨⟨q, p⟩, i, T⟩ := c
  obtain ⟨⟨q₁, p₁⟩, i', T'⟩ := c'
  obtain ⟨q', g, d, -, h1, hp, ht⟩ := tstep_N h
  obtain ⟨hi, hT⟩ := hI
  dsimp only at h1 hp ht hi hT ⊢
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  subst ht
  rw [hT i] at *
  unfold hist
  dsimp only
  by_cases hb : b = i
  · subst hb
    simp only [Function.update_self]
    cases d with
    | left =>
      have : ¬ (b - 1 = b ∧ b ≠ 0) := by omega
      simp only [pmv] at hp
      subst hp
      by_cases h0 : b = 0
      · simp [h0, side_L]
      · simp [side_L, h0, show b - 1 ≠ b by omega, show b - 1 ≤ b by omega]
    | stay =>
      simp only [pmv] at hp
      subst hp
      simp
    | right =>
      simp only [pmv] at hp
      subst hp
      by_cases hn : b ≤ w.length
      · simp [side_R, show ¬ w.length < b by omega,
          show min (b + 1) (w.length + 1) = b + 1 by omega]
      · simp [side_R, show w.length < b by omega, show min (b + 1) (w.length + 1) = b by omega]
  · rw [Function.update_of_ne hb]
    cases d with
    | left =>
      simp only [pmv] at hp
      subst hp
      by_cases h0 : i = 0
      · subst h0
        simp [side_L, Ne.symm hb]
      · by_cases hb' : b = i - 1
        · subst hb'
          simp [side_L, h0, Ne.symm hb, show ¬ i ≤ i - 1 by omega]
        · simp [side_L, h0, Ne.symm hb, Ne.symm hb']
          omega
    | stay =>
      simp only [pmv] at hp
      subst hp
      simp [Ne.symm hb]
    | right =>
      simp only [pmv] at hp
      subst hp
      by_cases hn : i ≤ w.length
      · rw [show min (i + 1) (w.length + 1) = i + 1 by omega]
        simp [Ne.symm hb, show (i ≤ b ↔ i + 1 ≤ b) by omega]
      · rw [show min (i + 1) (w.length + 1) = i by omega]
        simp [Ne.symm hb]

theorem pmv_near {lim i : ℕ} (d : Dir) (h : i ≤ lim) :
    pmv lim i d = i ∨ pmv lim i d = i + 1 ∨ pmv lim i d + 1 = i := by
  cases d with
  | left => simp only [pmv]; omega
  | stay => simp [pmv]
  | right => simp only [pmv]; omega

/-- The `ℕ`-tape initial configuration of `N M`. -/
abbrev nInit (M : NLBA α Γ σ) (w : List α) : NC Γ σ := ((N M).start, 0, cell (N M) w)

/-- **The history at `|u|` is the crossing history of `Crossing.lean`.** -/
theorem fstep_of {u v w : List α} (huv : u ++ v = w) {c : NC Γ σ}
    (h : ReflTransGen (TStep (N M) w) (nInit M w) c) :
    HInv w c ∧ ReflTransGen (FStep (N M) u v) ((N M).start, 0, cell (N M) (u ++ v), [])
      (c.1, c.2.1, c.2.2, hist c u.length) := by
  subst huv
  induction h with
  | refl =>
    refine ⟨hinv_init _, ?_⟩
    rw [hist_init]
  | @tail b c _ hs ih =>
    obtain ⟨hI, hr⟩ := ih
    refine ⟨hinv_step hI hs, hr.tail ?_⟩
    obtain ⟨g', d, hm, hp, ht⟩ := hs
    refine ⟨g', d, hm, hp, ht, ?_⟩
    dsimp only
    rw [hist_step hI ⟨g', d, hm, hp, ht⟩]
    split_ifs <;> simp

/-- **The histories add up to at most the run length.** -/
theorem sum_hist {w : List α} {k : ℕ} {c : NC Γ σ} (h : NS (TStep (N M) w) k (nInit M w) c) :
    HInv w c ∧ ∑ b ∈ Finset.range (w.length + 1), (hist c b).length ≤ k := by
  generalize hs : nInit M w = s at h
  induction h with
  | refl =>
    subst hs
    refine ⟨hinv_init _, ?_⟩
    simp [hist_init]
  | @tail k a b c _ hst ih =>
    obtain ⟨hI, hsum⟩ := ih hs
    refine ⟨hinv_step hI hst, ?_⟩
    have hnear : c.2.1 = b.2.1 ∨ c.2.1 = b.2.1 + 1 ∨ c.2.1 + 1 = b.2.1 := by
      obtain ⟨-, -, d, -, -, hp, -⟩ := tstep_N hst
      rw [hp]
      exact pmv_near d hI.1
    have hle : ∀ j, (hist c j).length ≤ (hist b j).length +
        (if j = min b.2.1 c.2.1 then 1 else 0) := by
      intro j
      rw [hist_step hI hst]
      split_ifs <;> simp only [List.length_append, List.length_nil, List.length_singleton] <;> omega
    calc ∑ j ∈ Finset.range (w.length + 1), (hist c j).length
        ≤ ∑ j ∈ Finset.range (w.length + 1),
            ((hist b j).length + (if j = min b.2.1 c.2.1 then 1 else 0)) :=
          Finset.sum_le_sum fun j _ => hle j
      _ = ∑ j ∈ Finset.range (w.length + 1), (hist b j).length +
            ∑ j ∈ Finset.range (w.length + 1), (if j = min b.2.1 c.2.1 then 1 else 0) :=
          Finset.sum_add_distrib
      _ ≤ k + 1 := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> omega

end Hist

/-! ## Cutting out a segment -/

section Cut

variable {M : NLBA α Γ σ}

theorem finv_of {u v : List α} {c : FC (LCell Γ σ) (σ × Bool)}
    (h : ReflTransGen (FStep (N M) u v) ((N M).start, 0, cell (N M) (u ++ v), []) c) :
    FInv (N M) u v c := by
  induction h with
  | refl => exact finv_init u v
  | tail _ hn ih => exact finv_step ih hn

/-- **Cutting.** If the histories at `|x|` and `|x y|` agree, a run on `x y z` becomes a run on
`x z` with the same histories outside `y`, as long as the head is outside `y`. -/
theorem cut {x y z : List α} {c : NC Γ σ}
    (hr : ReflTransGen (TStep (N M) (x ++ y ++ z)) (nInit M (x ++ y ++ z)) c)
    (hh : hist c x.length = hist c (x.length + y.length)) :
    (c.2.1 ≤ x.length → ∃ c', ReflTransGen (TStep (N M) (x ++ z)) (nInit M (x ++ z)) c' ∧
      ∀ b ≤ x.length, hist c' b = hist c b) ∧
    (x.length + y.length < c.2.1 →
      ∃ c', ReflTransGen (TStep (N M) (x ++ z)) (nInit M (x ++ z)) c' ∧
        ∀ k, hist c' (x.length + 1 + k) = hist c (x.length + y.length + 1 + k)) := by
  have h1 := fstep_of (u := x) (v := y ++ z) (List.append_assoc _ _ _).symm hr
  have h2 := fstep_of (u := x ++ y) (v := z) rfl hr
  obtain ⟨⟨tl, htl, hl⟩, -⟩ := finv_of h1.2
  obtain ⟨-, hrr⟩ := finv_of h2.2
  have hxy : (x ++ y).length = x.length + y.length := List.length_append
  have hp := paste hl _ hrr (by simpa [hxy] using hh)
  constructor
  · intro hc
    have e1 : mL x (c.1, c.2.1, c.2.2, hist c x.length) = some (c.1, c.2.1) := by
      simp [mL, hc]
    have e2 : mR (x ++ y) (c.1, c.2.1, c.2.2, hist c (x ++ y).length) = none := by
      simp [mR, hxy]
      omega
    refine ⟨_, hp.1 c.1 c.2.1 e1 e2, fun b hb => ?_⟩
    simp only [hist]
    rw [merge_le hb, htl b hb]
  · intro hc
    have e1 : mL x (c.1, c.2.1, c.2.2, hist c x.length) = none := by
      simp [mL]
      omega
    have e2 : mR (x ++ y) (c.1, c.2.1, c.2.2, hist c (x ++ y).length) =
        some (c.1, c.2.1 - (x.length + y.length + 1)) := by
      simp [mR, hxy]
      omega
    refine ⟨_, hp.2 c.1 _ e1 e2, fun k => ?_⟩
    simp only [hist]
    rw [merge_gt, hxy]
    congr 2
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩

end Cut

/-! ## Hennie's count -/

section Count

variable {M : NLBA α Γ σ}

theorem split3 {w : List α} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    ∃ x y z, w = x ++ y ++ z ∧ x.length = i ∧ y.length = j - i := by
  refine ⟨w.take i, (w.drop i).take (j - i), w.drop j, ?_, by simp; omega, by simp; omega⟩
  rw [← List.take_add, show i + (j - i) = j by omega, List.take_append_drop]

/-- **Hennie's lemma: in a linear-time machine every crossing history is bounded.** -/
theorem hennie [Finite σ] {a d : ℕ} (hT : LinTime M a d) :
    ∃ K, ∀ (w : List α) (c : NC Γ σ), ReflTransGen (TStep (N M) w) (nInit M w) c →
      ∀ b ≤ w.length, (hist c b).length ≤ K := by
  classical
  have hTN : ∀ (w : List α) k (c : NC Γ σ), NS (TStep (N M) w) k (nInit M w) c →
      k ≤ a * w.length + d := by
    intro w k c hk
    obtain ⟨_, hn⟩ := next_of_tsys (N M) w hk
    exact linTime_N hT w k _ hn
  set L := 2 * a + 1 with hL
  let _ : Fintype (Hist (σ × Bool) L) := Fintype.ofFinite _
  set t : Finset (List (σ × Bool)) :=
    (Finset.univ : Finset (Hist (σ × Bool) L)).image Subtype.val with ht
  set P := t.card with hP
  have hmem : ∀ l : List (σ × Bool), l.length ≤ L → l ∈ t := fun l hl =>
    Finset.mem_image.2 ⟨⟨l, hl⟩, Finset.mem_univ _, rfl⟩
  set K := a * (4 * P + d) + d + L with hK
  refine ⟨K, ?_⟩
  suffices H : ∀ n (w : List α), w.length = n → ∀ k (c : NC Γ σ),
      NS (TStep (N M) w) k (nInit M w) c → ∀ b ≤ n, (hist c b).length ≤ K by
    intro w c hc b hb
    obtain ⟨k, hk⟩ := ns_of_rtg hc
    exact H _ w rfl k c hk b hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro w hw k c hk
  generalize hs : nInit M w = s at hk
  revert hs
  induction hk with
  | refl =>
    intro hs b _
    subst hs
    simp [hist_init]
  | @tail k s₀ c₀ c hk0 hst ih =>
  intro hs b hb
  subst hs
  have ih := ih rfl
  have hI := (sum_hist hk0).1
  by_contra hlong
  rw [not_le] at hlong
  -- the history at `b` has just grown past `K`
  have hgrow := hist_step hI hst b
  have hcross : ¬ (c₀.2.1 ≤ b ↔ c.2.1 ≤ b) := by
    intro e
    rw [ite_eq_left e, List.append_nil] at hgrow
    rw [hgrow] at hlong
    exact absurd (ih b hb) (by omega)
  have hlen : (hist c b).length = K + 1 := by
    rw [hgrow, ite_eq_right hcross, List.length_append, List.length_singleton]
    have := ih b hb
    rw [hgrow, ite_eq_right hcross, List.length_append, List.length_singleton] at hlong
    omega
  have hnear : c.2.1 = c₀.2.1 ∨ c.2.1 = c₀.2.1 + 1 ∨ c.2.1 + 1 = c₀.2.1 := by
    obtain ⟨-, -, d, -, -, hp, -⟩ := tstep_N hst
    rw [hp]
    exact pmv_near d hI.1
  have hhead : b ≤ c.2.1 ∧ c.2.1 ≤ b + 1 := by omega
  -- the histories add up to at most `a n + d`
  have hrun : NS (TStep (N M) w) (k + 1) (nInit M w) c := .tail hk0 hst
  have hsum := (sum_hist hrun).2
  have htime := hTN w (k + 1) c hrun
  rw [hw] at hsum htime
  set R := Finset.range (n + 1)
  have hbR : b ∈ R := Finset.mem_range.2 (by omega)
  have hb_le : (hist c b).length ≤ ∑ j ∈ R, (hist c j).length :=
    Finset.single_le_sum (f := fun j => (hist c j).length) (fun _ _ => Nat.zero_le _) hbR
  -- so the input is long
  have hn : 4 * P + d < n := by
    by_contra hn
    rw [not_lt] at hn
    have : a * n ≤ a * (4 * P + d) := Nat.mul_le_mul_left _ hn
    omega
  -- the short histories
  set S := R.filter fun j => (hist c j).length ≤ L
  have hbS : b ∉ S := by
    simp only [S, Finset.mem_filter, not_and, not_le]
    intro _
    omega
  have hS : 2 * P + 1 ≤ S.card := by
    by_contra hS
    rw [not_le] at hS
    have hcard := Finset.card_filter_add_card_filter_not
      (s := R) (fun j => (hist c j).length ≤ L)
    rw [Finset.card_range] at hcard
    set Lg := R.filter fun j => ¬ (hist c j).length ≤ L
    have h1 : Lg.card • (L + 1) ≤ ∑ j ∈ Lg, (hist c j).length :=
      Finset.card_nsmul_le_sum _ _ _ fun j hj => by
        simp only [Lg, Finset.mem_filter] at hj
        omega
    have h2 : ∑ j ∈ Lg, (hist c j).length ≤ ∑ j ∈ R, (hist c j).length :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    replace h1 : Lg.card * (L + 1) ≤ ∑ j ∈ Lg, (hist c j).length := h1
    have hSo : (R.filter fun j => (hist c j).length ≤ L).card = S.card := rfl
    have h3 : n + d + 3 ≤ 2 * Lg.card := by omega
    have h4 : (a + 1) * (n + d + 3) ≤ (a + 1) * (2 * Lg.card) := Nat.mul_le_mul_left _ h3
    have h5 : (a + 1) * (2 * Lg.card) = Lg.card * (L + 1) := by rw [hL]; ring
    nlinarith
  -- two short boundaries on the same side of `b` with the same history
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun j => j < b)
  have hside : P < (S.filter fun j => j < b).card ∨ P < (S.filter fun j => ¬ j < b).card := by
    omega
  have hmaps : ∀ T ⊆ S, ∀ j ∈ T, hist c j ∈ t := fun T hT j hj => by
    have := hT hj
    simp only [S, Finset.mem_filter] at this
    exact hmem _ this.2
  have hR : ∀ j ∈ S, j ≤ n := fun j hj => by
    simp only [S, R, Finset.mem_filter, Finset.mem_range] at hj
    omega
  have hrt : ReflTransGen (TStep (N M) w) (nInit M w) c := hrun.rtg
  rcases hside with hlt | hgt
  · -- both left of `b`: the head is right of the cut
    obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (hmaps _ (Finset.filter_subset _ _))
    wlog hij : i < j generalizing i j
    · exact this j hj i hi (Ne.symm hne) heq.symm (by omega)
    simp only [Finset.mem_filter] at hi hj
    have hjn := hR j hj.1
    obtain ⟨x, y, z, rfl, hx, hy⟩ := split3 (w := w) hij.le (by omega)
    have hl : (x ++ y ++ z).length = n := hw
    simp only [List.length_append] at hl
    have hcut := (cut hrt (by rw [hx, hy, show i + (j - i) = j by omega]; exact heq)).2
      (by omega)
    obtain ⟨c', hc', hh⟩ := hcut
    obtain ⟨k', hk'⟩ := ns_of_rtg hc'
    have := IH (x ++ z).length (by simp; omega) (x ++ z) rfl k' c' hk'
      (x.length + 1 + (b - (j + 1))) (by simp; omega)
    rw [hh, show x.length + y.length + 1 + (b - (j + 1)) = b by omega] at this
    omega
  · -- both right of `b`: the head is left of the cut
    obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hgt
      (hmaps _ (Finset.filter_subset _ _))
    wlog hij : i < j generalizing i j
    · exact this j hj i hi (Ne.symm hne) heq.symm (by omega)
    simp only [Finset.mem_filter] at hi hj
    have hbi : b < i := by
      rcases Nat.lt_or_ge b i with h | h
      · exact h
      · exfalso
        have : i = b := by omega
        exact hbS (this ▸ hi.1)
    have hjn := hR j hj.1
    obtain ⟨x, y, z, rfl, hx, hy⟩ := split3 (w := w) hij.le (by omega)
    have hl : (x ++ y ++ z).length = n := hw
    simp only [List.length_append] at hl
    have hcut := (cut hrt (by rw [hx, hy, show i + (j - i) = j by omega]; exact heq)).1
      (by omega)
    obtain ⟨c', hc', hh⟩ := hcut
    obtain ⟨k', hk'⟩ := ns_of_rtg hc'
    have := IH (x ++ z).length (by simp; omega) (x ++ z) rfl k' c' hk' b (by simp; omega)
    rw [hh b (by omega)] at this
    omega

end Count

/-! ## The theorem -/

section Main

variable {M : NLBA α Γ σ}

/-- **A linear-time machine is crossing-bounded** (its logging machine is). -/
theorem cb_N [Finite σ] {a d : ℕ} (hT : LinTime M a d) : ∃ K, CrossBounded (N M) K := by
  obtain ⟨K, hK⟩ := hennie hT
  refine ⟨K, fun u v hw => ?_⟩
  obtain ⟨c, hc, ha⟩ := hw
  have h1 := tsys_of_next (N M) (u ++ v) hc
  have h2 := fstep_of (u := u) (v := v) rfl h1
  exact ⟨_, h2.2, ha, hK _ _ h1 _ (by simp)⟩

/-- **Hennie's theorem: a linear-time NLBA with finitely many states accepts a regular
language.** -/
theorem linTime_regular [Finite σ] {a d : ℕ} (hT : LinTime M a d) :
    IsDFALanguage M.accepts := by
  obtain ⟨K, hK⟩ := cb_N hT
  rw [← accepts_N]
  exact cb_regular hK

end Main

/-! ## The one-sweep DLBA runs in linear time -/

section Sweep

variable {τ : Type} (D : DFA α τ)

theorem dfaLBA_linTime : LinTime (dfaLBA D).toNLBA 1 2 := by
  intro w k c hk
  suffices H : ∀ k c, NS (dfaLBA D).toNLBA.Next k ((dfaLBA D).toNLBA.init w) c →
      (k ≤ w.length + 1 ∧ c.1.2 = false ∧ (c.2.1 : ℕ) = k ∧
        c.2.2 = (dfaLBA D).toNLBA.initTape w ∧ (k = 0 ↔ c.1.1 = none)) ∨
      (k = w.length + 2 ∧ c.1.2 = true) by
    rcases H k c hk with h | h <;> omega
  intro k c hk
  generalize hs : (dfaLBA D).toNLBA.init w = s at hk
  revert hs
  induction hk with
  | refl =>
    intro hs
    subst hs
    left
    simp [NLBA.init, DLBA.toNLBA, dfaLBA]
  | @tail k a b c _ hn ih =>
    intro hs
    subst hs
    obtain ⟨q', g', d, hm, rfl⟩ := hn
    change (dfaLBA D).step b.1 (b.2.2 b.2.1) = some (q', g', d) at hm
    obtain ⟨⟨o, fl⟩, i, t⟩ := b
    rcases ih rfl with ⟨hk, hb2, hpos, htape, hnone⟩ | ⟨-, hb2⟩
    · dsimp only at hk hb2 hpos htape hnone hm ⊢
      subst hb2 htape
      have hcell : (dfaLBA D).toNLBA.initTape w i = cell (dfaLBA D).toNLBA w k := by
        rw [initTape_eq, hpos]
      by_cases h0 : k = 0
      · obtain rfl : o = none := hnone.1 h0
        rw [step_init] at hm
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        left
        refine ⟨by omega, rfl, ?_, Function.update_eq_self _ _, by simp⟩
        rw [move_val, hpos, h0]
        simp [pmv]
      · obtain ⟨s, rfl⟩ : ∃ s, o = some s := Option.ne_none_iff_exists'.1 fun e => h0 (hnone.2 e)
        by_cases hkn : k ≤ w.length
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [hcell, cell_lt D w j (by omega), step_run] at hm
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl, rfl⟩ := hm
          left
          refine ⟨by omega, rfl, ?_, ?_, by simp⟩
          · rw [move_val, hpos]
            simp only [pmv]
            omega
          · rw [← cell_lt D w j (by omega), ← hcell, Function.update_eq_self]
        · have hk1 : k = w.length + 1 := by omega
          rw [hcell, hk1, cell_end] at hm
          by_cases hacc : s ∈ D.accept
          · rw [step_end_acc D s hacc] at hm
            simp only [Option.some.injEq, Prod.mk.injEq] at hm
            obtain ⟨rfl, rfl, rfl⟩ := hm
            right
            exact ⟨by omega, rfl⟩
          · rw [step_end_rej D s hacc] at hm
            cases hm
    · dsimp only at hb2 hm
      subst hb2
      rw [step_done] at hm
      cases hm

end Sweep

/-! ## The classes -/

/-- Languages of linear-time NLBAs. -/
def LTCSL (α : Type) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ) (a d : ℕ),
    LinTime M a d ∧ M.accepts = L}

/-- Languages of linear-time DLBAs. -/
def LTDCSL (α : Type) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : DLBA α Γ σ) (a d : ℕ),
    LinTime M.toNLBA a d ∧ M.accepts = L}

theorem ltcsl_regular {L : Set (List α)} (h : L ∈ LTCSL α) : IsDFALanguage L := by
  obtain ⟨Γ, σ, _, _, M, a, d, hT, rfl⟩ := h
  exact linTime_regular hT

theorem regular_ltdcsl {L : Set (List α)} (h : IsDFALanguage L) : L ∈ LTDCSL α := by
  obtain ⟨τ, _, D, rfl⟩ := h
  exact ⟨_, _, Fintype.ofFinite _, Fintype.ofFinite _, dfaLBA D, 1, 2, dfaLBA_linTime D,
    dfaLBA_accepts D⟩

theorem ltdcsl_subset_ltcsl : LTDCSL α ⊆ LTCSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, a, d, hT, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M.toNLBA, a, d, hT, h⟩

/-- **The LBA problem for linear-time machines: determinism = nondeterminism.** -/
theorem ltcsl_eq_ltdcsl : LTCSL α = LTDCSL α :=
  Set.Subset.antisymm (fun _ h => regular_ltdcsl (ltcsl_regular h)) ltdcsl_subset_ltcsl

/-- **… and both are exactly the regular languages.** -/
theorem ltcsl_eq_regular : LTCSL α = {L | IsDFALanguage L} :=
  Set.Subset.antisymm (fun _ h => ltcsl_regular h)
    (fun _ h => ltdcsl_subset_ltcsl (regular_ltdcsl h))

end Automata.TwoWay
