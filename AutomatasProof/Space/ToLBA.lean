/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.PadDown
import AutomatasProof.LBA.OpenProblem
import Mathlib.Data.Fintype.Powerset

/-!
# The converse: linear-space machines are LBAs

`AutomatasProof/Space/FromLBA.lean` proved `CSL ⊆ NSPACE(n)` and
`DCSL ⊆ DSPACE(n)`. This file proves the converse inclusions, so that

* `CSL α = NSPACE α (n ↦ n)`, and
* `DCSL α = DSPACE α (n ↦ n)`.

## The construction

A machine `M` with `n` work cells has **two** tapes of the same length `n + 2`
(input and work) and **two** heads. An LBA has one tape of length `n + 2` and
one head. We stack the two tapes into one, track by track:

```
  track  v    : what M can do on the input letter here  (read-only)
  track  g    : M's work symbol here
  track  im   : is M's input head here?
  track  wm   : is M's work head here?
  track  left : is this cell 0?
```

The LBA's head always rests on `M`'s **work** head. Its state remembers what is
written under `M`'s **input** head, so one step of `M` can be chosen at once.
When `M` moves its input head, the LBA walks to the left end, finds the `im`
mark, moves it, reads the new input cell, and walks back to the `wm` mark.

**The input letters.** The input alphabet `α` need not be finite, but an LBA's
tape alphabet must be. So a letter `a` is stored as its *view*: the function
`q g ↦ M.step q (sym a) g`. That is all `M` can ever learn about `a`, and there
are only finitely many views. The construction is generic in the type `V` of
views (`vw` stores a symbol, `mv` reads its moves back), so the deterministic case
can use `Option`-valued views and give a `DLBA`.

**Correctness.** The LBA guesses only in `ready` states (the milestones `φ d`).
Everywhere else it is deterministic, so `DetSim.sound_nd` applies.
-/

namespace Automata.Space.ToLBA

open Automata.LBA (Dir move NLBA DLBA CSL DCSL)
open Automata.Space.DetSim

variable {α Γ σ V : Type}

/-! ## Part 1 – The machine -/

/-- There are three directions. -/
def dirCode : Dir → Fin 3
  | .left => 0
  | .stay => 1
  | .right => 2

instance : Finite Dir := Finite.of_injective dirCode (by
  intro a b h; cases a <;> cases b <;> simp_all [dirCode])

/-- One cell of the LBA's tape: five tracks. -/
structure LCell (V Γ : Type) where
  /-- the input symbol here, stored as its view -/
  v : V
  /-- the work symbol here -/
  g : Γ
  /-- mark of the input head -/
  im : Bool
  /-- mark of the work head -/
  wm : Bool
  /-- is this cell 0? -/
  left : Bool

/-- A cell is just a 5-tuple. -/
def LCell.equiv : LCell V Γ ≃ V × Γ × Bool × Bool × Bool where
  toFun c := (c.v, c.g, c.im, c.wm, c.left)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite V] [Finite Γ] : Finite (LCell V Γ) := Finite.of_equiv _ LCell.equiv.symm

/-- The states of the LBA. `q` is always a state of `M`, `v` a cached view. -/
inductive St (V σ : Type)
  /-- milestone: head on `M`'s work head, `v` = the input symbol under `M`'s input head -/
  | ready (q : σ) (v : V)
  /-- just moved the work head: mark the new cell -/
  | setW (q : σ) (di : Dir) (v : V)
  /-- walk to cell 0, to then look for the input-head mark -/
  | goI (q : σ) (di : Dir)
  /-- walk right to the input-head mark, then move it by `di` -/
  | findI (q : σ) (di : Dir)
  /-- mark the new input-head cell and read it -/
  | setI (q : σ)
  /-- walk to cell 0, to then look for the work-head mark -/
  | goW (q : σ) (v : V)
  /-- walk right to the work-head mark -/
  | findW (q : σ) (v : V)

/-- An injective code for the states, to show there are finitely many. -/
def St.enc : St V σ → Fin 7 × σ × Option Dir × Option V
  | .ready q v => (0, q, none, some v)
  | .setW q di v => (1, q, some di, some v)
  | .goI q di => (2, q, some di, none)
  | .findI q di => (3, q, some di, none)
  | .setI q => (4, q, none, none)
  | .goW q v => (5, q, none, some v)
  | .findW q v => (6, q, none, some v)

theorem St.enc_injective : Function.Injective (St.enc (V := V) (σ := σ)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [St.enc]

instance [Finite V] [Finite σ] : Finite (St V σ) := Finite.of_injective _ St.enc_injective

/-- Milestone states. -/
def St.isReady : St V σ → Bool
  | .ready _ _ => true
  | _ => false

/-- The bookkeeping steps (everything except the milestone). They are
deterministic. -/
def detStep : St V σ → LCell V Γ → Option (St V σ × LCell V Γ × Dir)
  | .ready _ _, _ => none
  | .setW q di v, c =>
      some (if di = .stay then .ready q v else .goI q di, {c with wm := true}, .stay)
  | .goI q di, c => if c.left then some (.findI q di, c, .stay) else some (.goI q di, c, .left)
  | .findI q di, c =>
      if c.im then some (.setI q, {c with im := false}, di) else some (.findI q di, c, .right)
  | .setI q, c => some (.goW q c.v, {c with im := true}, .stay)
  | .goW q v, c => if c.left then some (.findW q v, c, .stay) else some (.goW q v, c, .left)
  | .findW q v, c => if c.wm then some (.ready q v, c, .stay) else some (.findW q v, c, .right)

/-- One milestone move for the chosen step `m = (q', di, g', dw)` of `M`: write
`g'`, lift the work mark, move the work head by `dw`. -/
def stepCell (v : V) (c : LCell V Γ) (m : σ × Dir × Γ × Dir) : St V σ × LCell V Γ × Dir :=
  (.setW m.1 m.2.1 v, {c with g := m.2.2.1, wm := false}, m.2.2.2)

/-- The guessing step: the LBA chooses one of `M`'s moves. -/
def readyStep (mv : V → σ → Γ → Set (σ × Dir × Γ × Dir)) (q : σ) (v : V)
    (c : LCell V Γ) : Set (St V σ × LCell V Γ × Dir) :=
  stepCell v c '' mv v q c.g

variable (M : NTM α Γ σ) (vw : InSym α → V) (mv : V → σ → Γ → Set (σ × Dir × Γ × Dir))

/-- **The LBA simulating `M`.** -/
def toNLBA : NLBA α (LCell V Γ) (St V σ) where
  embed a := ⟨vw (.sym a), M.blank, false, false, false⟩
  lmark := ⟨vw .lend, M.wl, true, true, true⟩
  rmark := ⟨vw .rend, M.wr, false, false, false⟩
  step s c := match s with
    | .ready q v => readyStep mv q v c
    | s => {x | detStep s c = some x}
  start := .ready M.start (vw .lend)
  accept := {s | ∃ q v, q ∈ M.accept ∧ s = .ready q v}

/-- The deterministic version, for a deterministic `D`: views are `Option`-valued. -/
def toDLBA (D : DTM α Γ σ) :
    DLBA α (LCell (σ → Γ → Option (σ × Dir × Γ × Dir)) Γ)
      (St (σ → Γ → Option (σ × Dir × Γ × Dir)) σ) where
  embed a := ⟨fun q g => D.step q (.sym a) g, D.blank, false, false, false⟩
  lmark := ⟨fun q g => D.step q .lend g, D.wl, true, true, true⟩
  rmark := ⟨fun q g => D.step q .rend g, D.wr, false, false, false⟩
  step s c := match s with
    | .ready q v => (v q c.g).map (stepCell v c)
    | s => detStep s c
  start := .ready D.start (fun q g => D.step q .lend g)
  accept := {s | ∃ q v, q ∈ D.accept ∧ s = .ready q v}

/-- `toDLBA D`, seen as an NLBA, is the generic construction for `D`. -/
theorem toDLBA_toNLBA (D : DTM α Γ σ) :
    (toDLBA D).toNLBA =
      toNLBA D.toNTM (fun x q g => D.step q x g) (fun v q g => {y | v q g = some y}) := by
  simp only [DLBA.toNLBA, toDLBA, toNLBA]
  congr 1
  funext s c
  cases s with
  | ready q v =>
    ext y
    simp only [Set.mem_ofPred_eq, readyStep, Set.mem_image]
    cases v q c.g <;> simp [eq_comm]
  | _ => rfl

/-! ## Part 2 – The image of a configuration of `M` -/

variable {M vw mv}

/-- The LBA tape for work tape `t` and head marks `im`, `wm`. -/
def cells (vw : InSym α → V) (w : List α) (t : Fin (w.length + 2) → Γ)
    (im wm : Fin (w.length + 2) → Bool) : Fin (w.length + 2) → LCell V Γ :=
  fun j => ⟨vw (inputAt w j), t j, im j, wm j, decide ((j : ℕ) = 0)⟩

/-- The mark of a head at position `h`. -/
def mk {m : ℕ} (h : Fin m) : Fin m → Bool := fun j => decide (j = h)

/-- The milestone for configuration `d` of `M`. -/
def φ (vw : InSym α → V) (w : List α) (d : Config Γ σ w.length w.length) :
    LBA.Config (LCell V Γ) (St V σ) w.length :=
  (.ready d.state (vw (inputAt w d.ihead)), d.whead,
    cells vw w d.tape (mk d.ihead) (mk d.whead))

/-- Intermediate (non-milestone) configurations. -/
def P {w : List α} (c : LBA.Config (LCell V Γ) (St V σ) w.length) : Prop := c.1.isReady = false

section Sim

variable (M vw mv) (w : List α)

/-- The step relation of the LBA on `w`. -/
abbrev S := (toNLBA M vw mv).Next (n := w.length)

/-- Steps into intermediate configurations. -/
def PS (a b : LBA.Config (LCell V Γ) (St V σ) w.length) : Prop := S M vw mv w a b ∧ P b

variable {M vw mv w}

theorem step_of_not_ready {s : St V σ} (hs : s.isReady = false) (c : LCell V Γ) :
    (toNLBA M vw mv).step s c = {x | detStep s c = some x} := by
  cases s <;> first | rfl | simp [St.isReady] at hs

/-- Building one LBA step from a bookkeeping move. -/
theorem next_det {s s' : St V σ} {h h' : Fin (w.length + 2)}
    {T T' : Fin (w.length + 2) → LCell V Γ} {g : LCell V Γ} {d : Dir}
    (hs : s.isReady = false) (hd : detStep s (T h) = some (s', g, d))
    (hh : h' = move h d) (hT : T' = Function.update T h g) :
    S M vw mv w (s, h, T) (s', h', T') := by
  subst hh hT
  refine ⟨_, _, _, ?_, rfl⟩
  rw [step_of_not_ready hs]
  exact hd

/-- Intermediate configurations have at most one successor. -/
theorem det_P (x y z : LBA.Config (LCell V Γ) (St V σ) w.length) (hx : P x)
    (h1 : S M vw mv w x y) (h2 : S M vw mv w x z) : y = z := by
  obtain ⟨q1, g1, d1, hm1, rfl⟩ := h1
  obtain ⟨q2, g2, d2, hm2, rfl⟩ := h2
  rw [step_of_not_ready hx] at hm1 hm2
  have e : some (q1, g1, d1) = some (q2, g2, d2) := hm1.symm.trans hm2
  cases e
  rfl

/-- A path of intermediate steps followed by one step is a `Via` path. -/
theorem via_of_path {x y z : LBA.Config (LCell V Γ) (St V σ) w.length}
    (hp : Relation.ReflTransGen (PS M vw mv w) x y) (hs : S M vw mv w y z) :
    Via (S M vw mv w) P x z := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact .single hs
  | head h _ ih => exact .cons h.1 h.2 ih

/-- Walking left to cell 0 over cells that say "keep going left". -/
theorem walkL (s : St V σ) (hs : s.isReady = false) (T : Fin (w.length + 2) → LCell V Γ)
    (hstep : ∀ j (hj : j < w.length + 2), 0 < j →
      detStep s (T ⟨j, hj⟩) = some (s, T ⟨j, hj⟩, .left)) :
    ∀ j (hj : j < w.length + 2), Relation.ReflTransGen (PS M vw mv w)
      (s, ⟨j, hj⟩, T) (s, ⟨0, by omega⟩, T) := by
  intro j
  induction j with
  | zero => intro _; exact .refl
  | succ j ih =>
    intro hj
    exact .head ⟨next_det hs (hstep (j + 1) hj (by omega)) (move_left_mk _ _).symm
      (Function.update_eq_self _ _).symm, hs⟩ (ih (by omega))

/-- Walking right to position `h` over cells that say "keep going right". -/
theorem walkR (s : St V σ) (hs : s.isReady = false) (T : Fin (w.length + 2) → LCell V Γ)
    (h : Fin (w.length + 2))
    (hstep : ∀ j (hj : j < w.length + 2), j < h.val →
      detStep s (T ⟨j, hj⟩) = some (s, T ⟨j, hj⟩, .right)) :
    ∀ k j (hj : j < w.length + 2), j + k = h.val → Relation.ReflTransGen (PS M vw mv w)
      (s, ⟨j, hj⟩, T) (s, h, T) := by
  intro k
  induction k with
  | zero =>
    intro j hj hjk
    have : (⟨j, hj⟩ : Fin (w.length + 2)) = h := Fin.ext (by simp; omega)
    rw [this]
  | succ k ih =>
    intro j hj hjk
    exact .head ⟨next_det hs (hstep j hj (by omega)) (move_right_mk _ (by omega)).symm
      (Function.update_eq_self _ _).symm, hs⟩ (ih (j + 1) (by omega) (by omega))

/-! ## Part 3 – One step of `M` is one macro-step of the LBA -/

theorem cells_left (t : Fin (w.length + 2) → Γ) (im wm : Fin (w.length + 2) → Bool)
    (j : Fin (w.length + 2)) : (cells vw w t im wm j).left = decide ((j : ℕ) = 0) := rfl

/-- **The macro-step.** If `M` may move by `m` from `d`, the LBA's milestone move for
`m` starts a path of intermediate configurations that ends in `φ d'`. -/
theorem macroStep (d : Config Γ σ w.length w.length) (q' : σ) (di : Dir) (g' : Γ) (dw : Dir) :
    (stepCell (vw (inputAt w d.ihead)) ((φ vw w d).2.2 d.whead) (q', di, g', dw)).1.isReady =
      false ∧
    Via (S M vw mv w) P
      ((stepCell (vw (inputAt w d.ihead)) ((φ vw w d).2.2 d.whead) (q', di, g', dw)).1,
        move d.whead dw,
        Function.update (φ vw w d).2.2 d.whead
          (stepCell (vw (inputAt w d.ihead)) ((φ vw w d).2.2 d.whead) (q', di, g', dw)).2.1)
      (φ vw w ⟨q', move d.ihead di, move d.whead dw, Function.update d.tape d.whead g'⟩) := by
  obtain ⟨q, ih, wh, t⟩ := d
  refine ⟨rfl, ?_⟩
  simp only [stepCell, φ]
  set ih' := move ih di with hih'
  set wh' := move wh dw with hwh'
  set t' := Function.update t wh g' with ht'
  -- the tape after the milestone move: work symbol written, work mark lifted
  have hT1 : Function.update (cells vw w t (mk ih) (mk wh)) wh
      {cells vw w t (mk ih) (mk wh) wh with g := g', wm := false} =
      cells vw w t' (mk ih) (fun _ => false) := by
    funext j; rw [Function.update_apply]
    split_ifs with hj
    · subst hj; simp [cells, t']
    · simp [cells, t', mk, hj]
  rw [hT1]
  -- the tape with both marks in place
  set C := cells vw w t' (mk ih) (mk wh') with hC
  have hT2 : Function.update (cells vw w t' (mk ih) (fun _ => false)) wh'
      {cells vw w t' (mk ih) (fun _ => false) wh' with wm := true} = C := by
    funext j; rw [Function.update_apply]
    split_ifs with hj
    · subst hj; simp [C, cells, mk]
    · simp [C, cells, mk, hj]
  by_cases hdi : di = .stay
  · -- the input head stays: mark the work head and we are done
    subst hdi
    refine .single (next_det (d := .stay) rfl ?_ rfl hT2.symm)
    simp [detStep]
    rfl
  · -- step 1: mark the work head
    have s1 : PS M vw mv w
        (.setW q' di (vw (inputAt w ih)), wh', cells vw w t' (mk ih) (fun _ => false))
        (.goI q' di, wh', C) :=
      ⟨next_det (d := .stay) rfl (by simp [detStep, hdi]) rfl hT2.symm, rfl⟩
    -- step 2: walk to cell 0
    have s2 := walkL (M := M) (vw := vw) (mv := mv) (.goI q' di) rfl C
      (fun j hj hj0 => by
        have : j ≠ 0 := by omega
        simp [detStep, C, cells, this]) wh'.val wh'.isLt
    -- step 3: start looking for the input mark
    have s3 : PS M vw mv w (.goI q' di, ⟨0, by omega⟩, C) (.findI q' di, ⟨0, by omega⟩, C) :=
      ⟨next_det (d := .stay) rfl (by simp [detStep, C, cells]) rfl
        (Function.update_eq_self _ _).symm, rfl⟩
    -- step 4: walk right to the input mark
    have s4 := walkR (M := M) (vw := vw) (mv := mv) (.findI q' di) rfl C ih
      (fun j hj hjk => by
        have : (⟨j, hj⟩ : Fin (w.length + 2)) ≠ ih := fun e => by rw [← e] at hjk; simp at hjk
        simp [detStep, C, cells, mk, this]) ih.val 0 (by omega) (by omega)
    -- step 5: lift the input mark and move by `di`
    have hT5 : Function.update C ih {C ih with im := false} =
        cells vw w t' (fun _ => false) (mk wh') := by
      funext j; rw [Function.update_apply]
      split_ifs with hj
      · subst hj; simp [C, cells, mk]
      · simp [C, cells, mk, hj]
    have s5 : PS M vw mv w (.findI q' di, ih, C)
        (.setI q', ih', cells vw w t' (fun _ => false) (mk wh')) :=
      ⟨next_det (d := di) rfl (by simp [detStep, C, cells, mk]) rfl hT5.symm, rfl⟩
    -- step 6: mark the new input cell and read it
    set C' := cells vw w t' (mk ih') (mk wh') with hC'
    have hT6 : Function.update (cells vw w t' (fun _ => false) (mk wh')) ih'
        {cells vw w t' (fun _ => false) (mk wh') ih' with im := true} = C' := by
      funext j; rw [Function.update_apply]
      split_ifs with hj
      · subst hj; simp [C', cells, mk]
      · simp [C', cells, mk, hj]
    have s6 : PS M vw mv w (.setI q', ih', cells vw w t' (fun _ => false) (mk wh'))
        (.goW q' (vw (inputAt w ih')), ih', C') :=
      ⟨next_det (d := .stay) rfl (by simp [detStep, cells]) rfl hT6.symm, rfl⟩
    -- step 7: walk to cell 0
    have s7 := walkL (M := M) (vw := vw) (mv := mv) (.goW q' (vw (inputAt w ih'))) rfl C'
      (fun j hj hj0 => by
        have : j ≠ 0 := by omega
        simp [detStep, C', cells, this]) ih'.val ih'.isLt
    -- step 8: start looking for the work mark
    have s8 : PS M vw mv w (.goW q' (vw (inputAt w ih')), ⟨0, by omega⟩, C')
        (.findW q' (vw (inputAt w ih')), ⟨0, by omega⟩, C') :=
      ⟨next_det (d := .stay) rfl (by simp [detStep, C', cells]) rfl
        (Function.update_eq_self _ _).symm, rfl⟩
    -- step 9: walk right to the work mark
    have s9 := walkR (M := M) (vw := vw) (mv := mv) (.findW q' (vw (inputAt w ih'))) rfl C' wh'
      (fun j hj hjk => by
        have : (⟨j, hj⟩ : Fin (w.length + 2)) ≠ wh' := fun e => by rw [← e] at hjk; simp at hjk
        simp [detStep, C', cells, mk, this]) wh'.val 0 (by omega) (by omega)
    -- step 10: back at the milestone
    have s10 : S M vw mv w (.findW q' (vw (inputAt w ih')), wh', C')
        (.ready q' (vw (inputAt w ih')), wh', C') :=
      next_det (d := .stay) rfl (by simp [detStep, C', cells, mk]) rfl
        (Function.update_eq_self _ _).symm
    simp only [Fin.eta] at s2 s4 s7 s9
    exact via_of_path ((((((((Relation.ReflTransGen.single s1).trans s2).tail s3).trans
      s4).tail s5).tail s6).trans s7).tail s8 |>.trans s9) s10

/-! ## Part 4 – Correctness -/

variable (hmv : ∀ x q g, mv (vw x) q g = M.step q x g)
include hmv

/-- Every step of `M` is simulated. -/
theorem sim_step (d d' : Config Γ σ w.length w.length) (h : M.Next w d d') :
    Via (S M vw mv w) P (φ vw w d) (φ vw w d') := by
  obtain ⟨q', di, g', dw, hm, rfl⟩ := h
  obtain ⟨hP, hv⟩ := macroStep (M := M) (mv := mv) d q' di g' dw
  refine .cons ⟨_, _, _, ?_, rfl⟩ hP hv
  refine ⟨(q', di, g', dw), ?_, rfl⟩
  change (q', di, g', dw) ∈ mv _ d.state (d.tape d.whead)
  rw [hmv]; exact hm

/-- Every step out of a milestone commits to a step of `M`. -/
theorem sim_mile (d : Config Γ σ w.length w.length) (y) (h : S M vw mv w (φ vw w d) y) :
    ∃ d', M.Next w d d' ∧ (y = φ vw w d' ∨ (P y ∧ Via (S M vw mv w) P y (φ vw w d'))) := by
  obtain ⟨s', g, dd, hmem, rfl⟩ := h
  obtain ⟨⟨q', di, g', dw⟩, hm, he⟩ := hmem
  change (q', di, g', dw) ∈ mv _ d.state (d.tape d.whead) at hm
  rw [hmv] at hm
  refine ⟨⟨q', move d.ihead di, move d.whead dw, Function.update d.tape d.whead g'⟩,
    ⟨q', di, g', dw, hm, rfl⟩, Or.inr ?_⟩
  simp only [stepCell, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact macroStep (M := M) (mv := mv) d q' di g' dw

omit hmv in
/-- The LBA starts at the milestone of `M`'s initial configuration. -/
theorem init_eq : (toNLBA M vw mv).init w = φ vw w (M.init w w.length) := by
  simp only [NLBA.init, φ, NTM.init]
  have h0 : inputAt w (0 : Fin (w.length + 2)) = .lend := by simp [inputAt]
  refine Prod.ext (by simp [toNLBA, h0]) (Prod.ext rfl ?_)
  funext i
  simp only [NLBA.initTape, toNLBA, cells, NTM.workInit, mk]
  by_cases hi0 : (i : ℕ) = 0
  · have : i = 0 := Fin.ext hi0
    subst this
    simp [h0]
  · have hne : i ≠ 0 := fun e => hi0 (by simp [e])
    by_cases h1 : (i : ℕ) - 1 < w.length
    · have hlast : (i : ℕ) ≠ w.length + 1 := by omega
      simp [hi0, h1, hne, hlast, inputAt]
    · have hlast : (i : ℕ) = w.length + 1 := by omega
      simp [hne, hlast, inputAt]

/-- **The LBA accepts exactly what `M` accepts in `n` work cells.** -/
theorem accepts_iff (w : List α) : w ∈ (toNLBA M vw mv).accepts ↔ M.AcceptsIn w w.length := by
  constructor
  · rintro ⟨c, hc, q, v, hq, hcs⟩
    rw [init_eq] at hc
    have hny : ¬ P c := by simp [P, hcs, St.isReady]
    obtain ⟨d, hd, rfl⟩ := sound_nd (det_P (M := M) (mv := mv)) (sim_mile hmv) hc hny
    have : q = d.state := by
      simp only [φ, St.ready.injEq] at hcs
      exact hcs.1.symm
    exact ⟨d, hd, this ▸ hq⟩
  · rintro ⟨d, hd, hacc⟩
    refine ⟨φ vw w d, ?_, d.state, _, hacc, rfl⟩
    rw [init_eq]
    exact complete (sim_step hmv) hd

end Sim

end Automata.Space.ToLBA

namespace Automata.Space

open Automata.LBA (Dir CSL DCSL dcsl_subset_csl LBAEqual)
open ToLBA

/-- **`NSPACE(n) ⊆ CSL`**: a nondeterministic machine with `n` work cells is an LBA. -/
theorem nspace_linear_subset_csl (α : Type) : NSPACE α (fun n => n) ⊆ CSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, rfl⟩
  refine ⟨_, _, Fintype.ofFinite _, Fintype.ofFinite _,
    toNLBA M (fun x q g => M.step q x g) (fun v => v), ?_⟩
  ext w
  exact accepts_iff (fun _ _ _ => rfl) w

/-- **`DSPACE(n) ⊆ DCSL`**: a deterministic machine with `n` work cells is a
deterministic LBA. -/
theorem dspace_linear_subset_dcsl (α : Type) : DSPACE α (fun n => n) ⊆ DCSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, D, rfl⟩
  refine ⟨_, _, Fintype.ofFinite _, Fintype.ofFinite _, toDLBA D, ?_⟩
  change (toDLBA D).toNLBA.accepts = D.toNTM.lang _
  rw [toDLBA_toNLBA]
  ext w
  exact accepts_iff (fun _ _ _ => rfl) w

/-- **`CSL = NSPACE(n)`.** -/
theorem csl_eq_nspace (α : Type) : CSL α = NSPACE α (fun n => n) :=
  subset_antisymm (csl_subset_nspace α) (nspace_linear_subset_csl α)

/-- **`DCSL = DSPACE(n)`.** -/
theorem dcsl_eq_dspace (α : Type) : DCSL α = DSPACE α (fun n => n) :=
  subset_antisymm (dcsl_subset_dspace α) (dspace_linear_subset_dcsl α)

/-- **If `L = NL` (over the padded alphabet), then deterministic and nondeterministic
LBAs are equally powerful.** This combines `csl_eq_nspace`, `dcsl_eq_dspace` and the
padding argument of `PadDown.lean`. -/
theorem lbaEqual_of_log
    {α : Type}
    (hLNL : NSPACE (Option α) (fun m => Nat.log 2 m) ⊆ DSPACE (Option α) (fun m => Nat.log 2 m)) :
    LBAEqual α := by
  refine subset_antisymm (dcsl_subset_csl α) ?_
  rw [csl_eq_nspace, dcsl_eq_dspace]
  exact nspace_linear_subset_dspace_linear_of_log hLNL

end Automata.Space
