/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.ToLBA

/-!
# Pass machines: a convenient linear-space programming model

Writing algorithms directly as Turing machines is painful: every head movement must
be proven correct by hand. Many linear-space algorithms, among them the inductive
counting of Immerman–Szelepcsényi, only ever need to do one thing: **sweep the whole
tape from left to right, rewriting each cell with a finite-state transducer, then
start over**. This file packages that discipline as a machine model.

## The model

A **pass machine** has a finite set of control states `Q` and a work alphabet `C`.
Its work tape has as many cells as the input tape (`n + 2`), and starts as
`⊢ blank … blank ⊣`. A **pass** starts in some state `q` at cell `0` and visits every cell
`i = 0, 1, …, n + 1` once. At cell `i` the transducer `δ` reads the state, the input
symbol `w̃ᵢ` and the work cell, then chooses a new state and a new cell content:
```
   (q', c') ∈ δ q (input at i) (work cell i)
```
The state at the end of the pass is the start state of the next pass. The machine
**accepts** if some sequence of passes ends in an accepting state.

## The result

`PM.toNTM` compiles a pass machine into an ordinary machine with `n` work cells
(`NSPACE(n)`): both heads sweep right together, applying `δ`, then walk back. The
theorem `PM.toNTM_acceptsIn` shows that the two accept the same words, so

* `PM.accepts_mem_nspace`: every pass-machine language is in `NSPACE(n)`, and
* `PM.accepts_mem_csl`: it is context-sensitive.
-/

namespace Automata.Space

open Automata.LBA (Dir move CSL)

/-- A **pass machine** with input alphabet `α`, cell alphabet `C`, and control states `Q`. -/
structure PM (α C Q : Type) where
  /-- the initial content of the inner work cells -/
  blank : C
  /-- the initial content of cell `0` -/
  wl : C
  /-- the initial content of the last cell -/
  wr : C
  /-- the transducer: in state `q`, reading input symbol `x` and cell `c`, it may go to
  any `(q', c') ∈ δ q x c`, writing `c'` -/
  δ : Q → InSym α → C → Set (Q × C)
  /-- the control state before the first pass -/
  start : Q
  /-- accepting control states (checked between passes) -/
  accept : Set Q

namespace PM

variable {α C Q : Type} (M : PM α C Q) (w : List α)

/-- The initial work tape `⊢ blank … blank ⊣`. -/
def initTape : Fin (w.length + 2) → C := fun i =>
  if (i : ℕ) = 0 then M.wl else if (i : ℕ) = w.length + 1 then M.wr else M.blank

/-- `Sweep q₀ T₀ i q T`: a pass that started in state `q₀` on tape `T₀` has processed
cells `0, …, i - 1` and is now in state `q` with tape `T`. -/
inductive Sweep (q₀ : Q) (T₀ : Fin (w.length + 2) → C) :
    ℕ → Q → (Fin (w.length + 2) → C) → Prop
  | zero : Sweep q₀ T₀ 0 q₀ T₀
  | cell {i : ℕ} {q p : Q} {T : Fin (w.length + 2) → C} {c : C} (hi : i < w.length + 2) :
      Sweep q₀ T₀ i q T → (p, c) ∈ M.δ q (inputAt w ⟨i, hi⟩) (T ⟨i, hi⟩) →
      Sweep q₀ T₀ (i + 1) p (Function.update T ⟨i, hi⟩ c)

theorem Sweep.of_eq {q₀ : Q} {T₀ : Fin (w.length + 2) → C} {i j : ℕ} {q : Q}
    {T : Fin (w.length + 2) → C} (h : i = j) (hs : M.Sweep w q₀ T₀ i q T) :
    M.Sweep w q₀ T₀ j q T := h ▸ hs

/-- **One pass**: all `n + 2` cells processed. -/
def Pass (a b : Q × (Fin (w.length + 2) → C)) : Prop :=
  M.Sweep w a.1 a.2 (w.length + 2) b.1 b.2

/-- `(q, T)` can be reached at a pass boundary. -/
def Reach (q : Q) (T : Fin (w.length + 2) → C) : Prop :=
  Relation.ReflTransGen (M.Pass w) (M.start, M.initTape w) (q, T)

/-- The language of a pass machine. -/
def Accepts : Set (List α) := {w | ∃ q T, M.Reach w q T ∧ q ∈ M.accept}

/-! ## Compiling a pass machine into a linear-space machine -/

/-- Phases of the compiled machine. -/
inductive Ph (Q : Type)
  /-- at cell `0`, about to start a pass in state `q` -/
  | start (q : Q)
  /-- in the middle of a pass, moving right -/
  | sweep (q : Q)
  /-- the pass is over: walk back to cell `0` -/
  | rewind (q : Q)

/-- An injective code, to show there are finitely many phases. -/
def Ph.code : Ph Q → Fin 3 × Q
  | .start q => (0, q)
  | .sweep q => (1, q)
  | .rewind q => (2, q)

instance [Finite Q] : Finite (Ph Q) :=
  Finite.of_injective Ph.code (by intro a b h; cases a <;> cases b <;> simp_all [Ph.code])

/-- The compiled move for a transducer choice `(q', c')`: write `c'`, and move both
heads right, or start rewinding at the right end. -/
def sweepMove (x : InSym α) (pc : Q × C) : Ph Q × Dir × C × Dir :=
  if x.isRend then (.rewind pc.1, .stay, pc.2, .stay) else (.sweep pc.1, .right, pc.2, .right)

/-- **The compiled machine.** Its two heads always stand on the same cell. -/
def toNTM : NTM α C (Ph Q) where
  blank := M.blank
  wl := M.wl
  wr := M.wr
  step s x g := match s with
    | .start q => sweepMove x '' M.δ q x g
    | .sweep q => sweepMove x '' M.δ q x g
    | .rewind q =>
      if x.isLend then {(.start q, .stay, g, .stay)} else {(.rewind q, .left, g, .left)}
  start := .start M.start
  accept := {s | ∃ q ∈ M.accept, s = .start q}

variable {M w}

/-- The compiled machine about to process cell `i` in state `q`. -/
def cfgAt (i : Fin (w.length + 2)) (q : Q) (T : Fin (w.length + 2) → C) :
    Config C (Ph Q) w.length w.length :=
  ⟨if (i : ℕ) = 0 then .start q else .sweep q, i, i, T⟩

theorem sweepMove_rend {x : InSym α} (h : x.isRend = true) (pc : Q × C) :
    sweepMove x pc = (.rewind pc.1, .stay, pc.2, .stay) := by
  simp [sweepMove, h]

theorem sweepMove_not_rend {x : InSym α} (h : x.isRend = false) (pc : Q × C) :
    sweepMove x pc = (.sweep pc.1, .right, pc.2, .right) := by
  simp [sweepMove, h]

theorem step_rewind_lend {x : InSym α} (h : x.isLend = true) (q : Q) (g : C) :
    M.toNTM.step (.rewind q) x g = {(.start q, .stay, g, .stay)} := by
  simp [toNTM, h]

theorem step_rewind_not_lend {x : InSym α} (h : x.isLend = false) (q : Q) (g : C) :
    M.toNTM.step (.rewind q) x g = {(.rewind q, .left, g, .left)} := by
  simp [toNTM, h]

theorem step_ite (P : Prop) [Decidable P] (q : Q) (x : InSym α) (g : C) :
    M.toNTM.step (if P then .start q else .sweep q) x g = sweepMove x '' M.δ q x g := by
  split <;> rfl

/-! ### Completeness: passes are runs of the compiled machine -/

/-- A partial pass is a run of the compiled machine; a complete pass ends at the right end,
ready to rewind. -/
theorem sweep_reach {q₀ : Q} {T₀ : Fin (w.length + 2) → C} :
    ∀ {i : ℕ} {q : Q} {T : Fin (w.length + 2) → C}, M.Sweep w q₀ T₀ i q T →
    (∀ hi : i < w.length + 2, Relation.ReflTransGen (M.toNTM.Next w)
      (cfgAt ⟨0, by omega⟩ q₀ T₀) (cfgAt ⟨i, hi⟩ q T)) ∧
    (i = w.length + 2 → Relation.ReflTransGen (M.toNTM.Next w)
      (cfgAt ⟨0, by omega⟩ q₀ T₀) ⟨.rewind q, ⟨w.length + 1, by omega⟩,
        ⟨w.length + 1, by omega⟩, T⟩) := by
  intro i q T h
  induction h with
  | zero => exact ⟨fun _ => .refl, fun h => absurd h (by omega)⟩
  | @cell i q p T c hi _ hδ ih =>
    have hR := ih.1 hi
    have hmem : ∀ y, y = sweepMove (inputAt w ⟨i, hi⟩) (p, c) →
        y ∈ M.toNTM.step (cfgAt ⟨i, hi⟩ q T).state (inputAt w (cfgAt ⟨i, hi⟩ q T).ihead)
          ((cfgAt ⟨i, hi⟩ q T).tape (cfgAt ⟨i, hi⟩ q T).whead) := by
      rintro y rfl
      simp only [cfgAt]
      rw [step_ite]
      exact ⟨(p, c), hδ, rfl⟩
    by_cases hlast : i = w.length + 1
    · have hrend : (inputAt w ⟨i, hi⟩).isRend = true := (inputAt_isRend w _).mpr hlast
      refine ⟨fun h' => absurd h' (by omega), fun _ => hR.tail ?_⟩
      refine ⟨.rewind p, .stay, c, .stay, hmem _ (sweepMove_rend hrend (p, c)).symm, ?_⟩
      simp only [cfgAt]
      subst hlast
      rfl
    · have hrend : (inputAt w ⟨i, hi⟩).isRend = false := by
        cases h : (inputAt w ⟨i, hi⟩).isRend
        · rfl
        · exact absurd ((inputAt_isRend w _).mp h) hlast
      refine ⟨fun hi' => hR.tail ?_, fun h' => absurd h' (by omega)⟩
      refine ⟨.sweep p, .right, c, .right, hmem _ (sweepMove_not_rend hrend (p, c)).symm, ?_⟩
      simp only [cfgAt, move_right_mk hi hi', Nat.add_one_ne_zero, ite_false]

/-- Rewinding: from any cell back to cell `0`, ready for the next pass. -/
theorem rewind_reach (q : Q) (T : Fin (w.length + 2) → C) :
    ∀ (i : ℕ) (hi : i < w.length + 2), Relation.ReflTransGen (M.toNTM.Next w)
      ⟨.rewind q, ⟨i, hi⟩, ⟨i, hi⟩, T⟩ (cfgAt ⟨0, by omega⟩ q T) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have hlend : (inputAt w ⟨0, hi⟩).isLend = true := (inputAt_isLend w _).mpr rfl
    refine .single ⟨.start q, .stay, T ⟨0, hi⟩, .stay, ?_, ?_⟩
    · change _ ∈ M.toNTM.step (.rewind q) (inputAt w ⟨0, hi⟩) (T ⟨0, hi⟩)
      rw [step_rewind_lend hlend]
      rfl
    · simp [cfgAt, move]
  | succ i ih =>
    intro hi
    have hlend : (inputAt w ⟨i + 1, hi⟩).isLend = false := by
      cases h : (inputAt w ⟨i + 1, hi⟩).isLend
      · rfl
      · exact absurd ((inputAt_isLend w _).mp h) (by simp)
    refine .head ⟨.rewind q, .left, T ⟨i + 1, hi⟩, .left, ?_, ?_⟩ (ih (by omega))
    · change _ ∈ M.toNTM.step (.rewind q) (inputAt w ⟨i + 1, hi⟩) (T ⟨i + 1, hi⟩)
      rw [step_rewind_not_lend hlend]
      rfl
    · simp [move_left_mk hi (by omega : i < w.length + 2)]

/-- Every pass is a run of the compiled machine, from cell `0` back to cell `0`. -/
theorem pass_reach {a b : Q × (Fin (w.length + 2) → C)} (h : M.Pass w a b) :
    Relation.ReflTransGen (M.toNTM.Next w) (cfgAt ⟨0, by omega⟩ a.1 a.2)
      (cfgAt ⟨0, by omega⟩ b.1 b.2) :=
  ((sweep_reach h).2 rfl).trans (rewind_reach b.1 b.2 _ _)

/-! ### Soundness: every run of the compiled machine is made of passes -/

/-- What every reachable configuration of the compiled machine looks like: at the start
of a pass, in the middle of one, or rewinding after one. -/
def SInv (c : Config C (Ph Q) w.length w.length) : Prop :=
  (∃ q, c.state = .start q ∧ (c.ihead : ℕ) = 0 ∧ c.whead = c.ihead ∧ M.Reach w q c.tape) ∨
  (∃ q q₀ T₀, c.state = .sweep q ∧ c.whead = c.ihead ∧ 1 ≤ (c.ihead : ℕ) ∧
    M.Reach w q₀ T₀ ∧ M.Sweep w q₀ T₀ c.ihead q c.tape) ∨
  (∃ q, c.state = .rewind q ∧ c.whead = c.ihead ∧ M.Reach w q c.tape)

/-- The first cell of a pass. -/
theorem sweep_one {q : Q} {T : Fin (w.length + 2) → C} {p : Q} {c : C}
    (ih : Fin (w.length + 2)) (h0 : (ih : ℕ) = 0)
    (hδ : (p, c) ∈ M.δ q (inputAt w ih) (T ih)) :
    M.Sweep w q T 1 p (Function.update T ih c) := by
  obtain ⟨i, hi⟩ := ih
  simp only at h0
  subst h0
  exact .cell hi .zero hδ

theorem sinv_step {c c' : Config C (Ph Q) w.length w.length} (hc : SInv (M := M) c)
    (h : M.toNTM.Next w c c') : SInv (M := M) c' := by
  obtain ⟨q', di, g, dw, hm, rfl⟩ := h
  obtain ⟨st, i0, ih, T⟩ := c
  rcases hc with ⟨q, hst, h0, hw, hR⟩ | ⟨q, q₀, T₀, hst, hw, h1, hR, hS⟩ | ⟨q, hst, hw, hR⟩
  · -- start of a pass: process cell 0
    simp only at hst h0 hw hR
    subst hst hw
    obtain ⟨⟨p, cc⟩, hδ, heq⟩ := hm
    have hrend : (inputAt w ih).isRend = false := by
      cases h : (inputAt w ih).isRend
      · rfl
      · have := (inputAt_isRend w _).mp h; omega
    have heq' : (q', di, g, dw) = sweepMove (inputAt w ih) (p, cc) := heq.symm
    rw [sweepMove_not_rend hrend, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at heq'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
    have hm1 : ((move ih .right : Fin (w.length + 2)) : ℕ) = 1 := by simp [move, h0]
    refine Or.inr (Or.inl ⟨_, q, T, rfl, rfl, le_of_eq hm1.symm, hR, ?_⟩)
    rw [hm1]
    exact sweep_one ih h0 hδ
  · -- in the middle of a pass
    simp only at hst hw h1 hS
    subst hst hw
    obtain ⟨⟨p, cc⟩, hδ, heq⟩ := hm
    have hS' : M.Sweep w q₀ T₀ (ih + 1) p (Function.update T ih cc) := by
      have := Sweep.cell (M := M) ih.isLt hS hδ
      simpa using this
    by_cases hr : (inputAt w ih).isRend = true
    · have heq' : (q', di, g, dw) = sweepMove (inputAt w ih) (p, cc) := heq.symm
      rw [sweepMove_rend hr, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at heq'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
      have hlast := (inputAt_isRend w _).mp hr
      refine Or.inr (Or.inr ⟨_, rfl, rfl, hR.tail ?_⟩)
      exact Sweep.of_eq M w (by omega) hS'
    · have heq' : (q', di, g, dw) = sweepMove (inputAt w ih) (p, cc) := heq.symm
      rw [sweepMove_not_rend (by simpa using hr), Prod.mk.injEq, Prod.mk.injEq,
        Prod.mk.injEq] at heq'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
      have hne : (ih : ℕ) ≠ w.length + 1 := fun h => hr ((inputAt_isRend w ih).mpr h)
      have hlt : (ih : ℕ) + 1 < w.length + 2 := by have := ih.isLt; omega
      have hmv : ((move ih .right : Fin (w.length + 2)) : ℕ) = ih + 1 := by
        simp [move, hlt]
      refine Or.inr (Or.inl ⟨_, q₀, T₀, rfl, rfl, by rw [hmv]; omega, hR, ?_⟩)
      rw [hmv]
      exact hS'
  · -- rewinding
    simp only at hst hw hR
    subst hst hw
    by_cases hl : (inputAt w ih).isLend = true
    · have : (q', di, g, dw) = (Ph.start q, Dir.stay, T ih, Dir.stay) := by
        change _ ∈ M.toNTM.step (.rewind q) (inputAt w ih) (T ih) at hm
        rw [step_rewind_lend hl] at hm
        exact hm
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this
      refine Or.inl ⟨q, rfl, (inputAt_isLend w _).mp hl, rfl, ?_⟩
      simpa using hR
    · have : (q', di, g, dw) = (Ph.rewind q, Dir.left, T ih, Dir.left) := by
        change _ ∈ M.toNTM.step (.rewind q) (inputAt w ih) (T ih) at hm
        rw [step_rewind_not_lend (by simpa using hl)] at hm
        exact hm
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this
      refine Or.inr (Or.inr ⟨q, rfl, rfl, ?_⟩)
      simpa using hR

/-! ### The language -/

variable (M w)

/-- **The compiled machine accepts exactly the words the pass machine accepts.** -/
theorem toNTM_acceptsIn : M.toNTM.AcceptsIn w w.length ↔ w ∈ M.Accepts := by
  have hinit : M.toNTM.init w w.length = cfgAt ⟨0, by omega⟩ M.start (M.initTape w) := by
    simp only [NTM.init, cfgAt]
    rfl
  constructor
  · rintro ⟨c, hc, q, hq, hcs⟩
    have key : ∀ c', Relation.ReflTransGen (M.toNTM.Next w) (M.toNTM.init w w.length) c' →
        SInv (M := M) c' := by
      intro c' hc'
      induction hc' with
      | refl => exact Or.inl ⟨M.start, rfl, rfl, rfl, .refl⟩
      | tail _ hs ih => exact sinv_step ih hs
    rcases key c hc with ⟨q', hst, -, -, hR⟩ | ⟨_, _, _, hst, -⟩ | ⟨_, hst, -⟩
    · rw [hcs] at hst
      cases hst
      exact ⟨q, c.tape, hR, hq⟩
    · rw [hcs] at hst; cases hst
    · rw [hcs] at hst; cases hst
  · rintro ⟨q, T, hR, hq⟩
    refine ⟨cfgAt ⟨0, by omega⟩ q T, ?_, q, hq, by simp [cfgAt]⟩
    rw [hinit]
    have : ∀ b, Relation.ReflTransGen (M.Pass w) (M.start, M.initTape w) b →
        Relation.ReflTransGen (M.toNTM.Next w) (cfgAt ⟨0, by omega⟩ M.start (M.initTape w))
          (cfgAt ⟨0, by omega⟩ b.1 b.2) := by
      intro b hb
      induction hb with
      | refl => exact .refl
      | tail _ hp ih => exact ih.trans (pass_reach hp)
    exact this _ hR

/-- **Pass machines run in linear space:** their languages are in `NSPACE(n)`. -/
theorem accepts_mem_nspace [Finite C] [Finite Q] : M.Accepts ∈ NSPACE α (fun n => n) := by
  refine ⟨C, Ph Q, Fintype.ofFinite _, Fintype.ofFinite _, M.toNTM, ?_⟩
  ext w
  exact M.toNTM_acceptsIn w

/-- **Pass-machine languages are context-sensitive.** -/
theorem accepts_mem_csl [Finite C] [Finite Q] : M.Accepts ∈ CSL α := by
  rw [csl_eq_nspace]
  exact M.accepts_mem_nspace

end PM

end Automata.Space
