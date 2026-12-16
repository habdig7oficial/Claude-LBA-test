/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.DetCompl
import AutomatasProof.Space.Digits

/-!
# Linearly many guesses do not help a linear bounded automaton

**`dcsl_proj`**: if `V` is a deterministic context-sensitive language over pairs `(a, b)`
with `b` from a finite alphabet, then so is

  `Proj V = {w | ∃ γ, |γ| = |w| ∧ w.zip γ ∈ V}`,

the words that have a *certificate* `γ` of the same length checked deterministically by `V`.
In other words, an LBA that first **guesses one letter per cell** and then computes
deterministically can be made deterministic. Nondeterminism can therefore only help a linear
bounded automaton through the *number* of its guesses: an accepting run may make exponentially
many choices, and it is exactly this that no known simulation removes in linear space.

## The machine `E H`

`H` is a deterministic LBA for `V` that **always halts** (`compl (compl D)`, from
`AutomatasProof/LBA/DetCompl.lean`). `E H` keeps on each cell the guess digit, `H`'s current
symbol, and the table `b ↦ H.embed (a, b)` of the input letter. It tries the certificates in
counter order:

1. **run `H`** on `w.zip γ`; if `H` reaches an accepting state, accept;
2. when `H` halts without accepting: walk to the left end (`goL`), sweep right adding one to the
   counter (the digit track, endmarker cells included) and rewriting `H`'s initial tape for the
   next `γ` (`inc`), and walk back (`back`);
3. if the counter overflows, every `γ` failed: reject.

Both directions are forward runs (`reach_out`): from the digit track `ds`, `E H` reaches `acc`
if some track of value `≥ val ds` is a certificate, and `rej` otherwise. Being deterministic it
then has no other outcome.
-/

namespace Automata.LBA.Guess

open Relation Automata.Space Automata.Space.Digits

/-- The position tag of a cell. -/
inductive Tg
  | L
  | M
  | R
  deriving DecidableEq, Fintype

/-- A cell of `E H`: the table of the input letter, the guess digit, `H`'s symbol, the tag. -/
structure GC (Γ : Type) (k : ℕ) where
  src : Fin (k + 1) → Γ
  dg : Fin (k + 1)
  h : Γ
  tag : Tg
  deriving Fintype

/-- The states of `E H`. -/
inductive GS (σ : Type)
  | run (q : σ)
  | goL
  | inc (cy : Bool)
  | back
  | acc
  | rej
  deriving Fintype

variable {α Γ σ : Type} {k : ℕ} (H : DLBA (α × Fin (k + 1)) Γ σ)

/-- The next digit in the sweep. -/
def nd (cy : Bool) (d : Fin (k + 1)) : Fin (k + 1) := if cy then bump d else d

open Classical in
/-- The moves of `E H`. -/
noncomputable def gstep : GS σ → GC Γ k → Option (GS σ × GC Γ k × Dir)
  | .run q, c => if q ∈ H.accept then some (.acc, c, .stay) else
      match H.step q c.h with
      | none => some (.goL, c, .stay)
      | some (q', g', d) => some (.run q', { c with h := g' }, d)
  | .goL, c => if c.tag = .L then some (.inc true, c, .stay) else some (.goL, c, .left)
  | .inc cy, c =>
      let c' : GC Γ k := { c with dg := nd cy c.dg, h := c.src (nd cy c.dg) }
      let cy' := cy && decide (c.dg.val + 1 = k + 1)
      if c.tag = .R then (if cy' then some (.rej, c', .stay) else some (.back, c', .stay))
      else some (.inc cy', c', .right)
  | .back, c => if c.tag = .L then some (.run H.start, c, .stay) else some (.back, c, .left)
  | .acc, _ => none
  | .rej, _ => none

/-- **The certificate-enumerating machine.** -/
noncomputable def E : DLBA α (GC Γ k) (GS σ) where
  embed a := ⟨fun b => H.embed (a, b), 0, H.embed (a, 0), .M⟩
  lmark := ⟨fun _ => H.lmark, 0, H.lmark, .L⟩
  rmark := ⟨fun _ => H.rmark, 0, H.rmark, .R⟩
  step := gstep H
  start := .run H.start
  accept := {.acc}

/-- Words with a certificate of their own length in `V`. -/
def Proj (V : Set (List (α × Fin (k + 1)))) : Set (List α) :=
  {w | ∃ γ : List (Fin (k + 1)), γ.length = w.length ∧ w.zip γ ∈ V}

/-! ## Tapes -/

section Tape

variable (w : List α)

/-- The tag of cell `j`. -/
def tagOf {n : ℕ} (j : Fin (n + 2)) : Tg :=
  if (j : ℕ) = 0 then .L else if (j : ℕ) = n + 1 then .R else .M

/-- `H`'s initial symbol at cell `j` for the guess `b`. -/
def srcOf (j : Fin (w.length + 2)) (b : Fin (k + 1)) : Γ :=
  if (j : ℕ) = 0 then H.lmark
  else if h : (j : ℕ) - 1 < w.length then H.embed (w.get ⟨(j : ℕ) - 1, h⟩, b) else H.rmark

/-- The tape of `E H` with digits `ds` and `H`'s tape `t`. -/
def rep (ds : Fin (w.length + 2) → Fin (k + 1)) (t : Fin (w.length + 2) → Γ) :
    Fin (w.length + 2) → GC Γ k :=
  fun j => ⟨srcOf H w j, ds j, t j, tagOf j⟩

/-- `H`'s initial tape for the digits `ds`. -/
def T0 (ds : Fin (w.length + 2) → Fin (k + 1)) : Fin (w.length + 2) → Γ :=
  fun j => srcOf H w j (ds j)

/-- The word `H` runs on for the digits `ds`. -/
def gw (ds : Fin (w.length + 2) → Fin (k + 1)) : List (α × Fin (k + 1)) :=
  List.ofFn fun j : Fin w.length => (w.get j, ds ⟨(j : ℕ) + 1, by omega⟩)

theorem tag_L {n : ℕ} (j : Fin (n + 2)) : tagOf j = .L ↔ (j : ℕ) = 0 := by
  unfold tagOf; split_ifs <;> simp_all

theorem tag_R {n : ℕ} (j : Fin (n + 2)) : tagOf j = .R ↔ (j : ℕ) = n + 1 := by
  have := j.isLt
  unfold tagOf; split_ifs <;> simp_all

theorem init_tape :
    (E H).toNLBA.initTape w = rep H w (fun _ => 0) (T0 H w (fun _ => 0)) := by
  funext j
  have := j.isLt
  simp only [NLBA.initTape, rep, T0, srcOf, tagOf]
  by_cases h0 : (j : ℕ) = 0
  · simp [h0, E, DLBA.toNLBA, funext_iff, srcOf]
  · by_cases h1 : (j : ℕ) - 1 < w.length
    · have h2 : (j : ℕ) ≠ w.length + 1 := by omega
      simp [h0, h1, h2, E, DLBA.toNLBA, funext_iff, srcOf]
    · have h2 : (j : ℕ) = w.length + 1 := by omega
      simp [h2, E, DLBA.toNLBA, funext_iff, srcOf]

theorem rep_update (ds : Fin (w.length + 2) → Fin (k + 1)) (t : Fin (w.length + 2) → Γ)
    (h : Fin (w.length + 2)) (d : Fin (k + 1)) (g : Γ) :
    Function.update (rep H w ds t) h ⟨srcOf H w h, d, g, tagOf h⟩ =
      rep H w (Function.update ds h d) (Function.update t h g) := by
  funext j
  by_cases hj : j = h
  · subst hj
    simp [rep]
  · simp [rep, Function.update_of_ne hj]

theorem rep_self (ds : Fin (w.length + 2) → Fin (k + 1)) (t : Fin (w.length + 2) → Γ)
    (h : Fin (w.length + 2)) : Function.update (rep H w ds t) h (rep H w ds t h) = rep H w ds t :=
  Function.update_eq_self _ _

/-- `H`'s view, moved to the cells of `w`. -/
theorem transport (P : ∀ n : ℕ, (Fin (n + 2) → Γ) → Prop) (u : List (α × Fin (k + 1)))
    {n : ℕ} (hn : u.length = n) (T : Fin (n + 2) → Γ)
    (hT : ∀ j : Fin (n + 2), T j = H.toNLBA.initTape u ⟨j, by omega⟩) :
    P n T ↔ P u.length (H.toNLBA.initTape u) := by
  subst hn
  have : T = H.toNLBA.initTape u := funext fun j => hT j
  rw [this]

theorem gw_length (ds : Fin (w.length + 2) → Fin (k + 1)) : (gw w ds).length = w.length :=
  List.length_ofFn

theorem T0_eq (ds : Fin (w.length + 2) → Fin (k + 1)) (j : Fin (w.length + 2)) :
    T0 H w ds j = H.toNLBA.initTape (gw w ds) ⟨j, by rw [gw_length]; omega⟩ := by
  simp only [T0, srcOf, NLBA.initTape, gw_length]
  by_cases h0 : (j : ℕ) = 0
  · simp [h0, DLBA.toNLBA]
  · by_cases h1 : (j : ℕ) - 1 < w.length
    · have hj : (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin (w.length + 2)) = j := Fin.ext (by simp; omega)
      simp [h0, h1, gw, DLBA.toNLBA, hj]
    · simp [h0, h1, DLBA.toNLBA]

/-- `H` accepts `gw ds` iff it accepts from `T0 ds` on the cells of `w`. -/
theorem acc_iff (ds : Fin (w.length + 2) → Fin (k + 1)) :
    (∃ c : Config Γ σ w.length, ReflTransGen H.toNLBA.Next (H.start, 0, T0 H w ds) c ∧
      c.1 ∈ H.accept) ↔ gw w ds ∈ H.accepts :=
  transport H (fun n T => ∃ c : Config Γ σ n, ReflTransGen H.toNLBA.Next (H.start, 0, T) c ∧
    c.1 ∈ H.accept) (gw w ds) (gw_length w ds) _ (T0_eq H w ds)

/-- `H` halts from `T0 ds`. -/
theorem halt_iff (ds : Fin (w.length + 2) → Fin (k + 1)) :
    (∃ y : Config Γ σ w.length, ReflTransGen H.toNLBA.Next (H.start, 0, T0 H w ds) y ∧
      ∀ z, ¬ H.toNLBA.Next y z) ↔
    ∃ y, ReflTransGen H.toNLBA.Next (H.toNLBA.init (gw w ds)) y ∧ ∀ z, ¬ H.toNLBA.Next y z :=
  transport H (fun n T => ∃ y : Config Γ σ n, ReflTransGen H.toNLBA.Next (H.start, 0, T) y ∧
    ∀ z, ¬ H.toNLBA.Next y z) (gw w ds) (gw_length w ds) _ (T0_eq H w ds)

/-- Certificates as digit tracks. -/
theorem mem_proj_iff (V : Set (List (α × Fin (k + 1)))) :
    w ∈ Proj V ↔ ∃ ds : Fin (w.length + 2) → Fin (k + 1), gw w ds ∈ V := by
  constructor
  · rintro ⟨γ, hγ, hv⟩
    refine ⟨fun j => if h : 1 ≤ (j : ℕ) ∧ (j : ℕ) - 1 < γ.length then γ[(j : ℕ) - 1] else 0, ?_⟩
    convert hv using 1
    apply List.ext_getElem
    · simp [gw, hγ]
    · intro i h1 h2
      simp only [gw, List.getElem_ofFn, List.getElem_zip]
      have : i < γ.length := by simp [gw] at h1; omega
      simp [this]
  · rintro ⟨ds, hv⟩
    refine ⟨List.ofFn fun j : Fin w.length => ds ⟨(j : ℕ) + 1, by omega⟩, List.length_ofFn, ?_⟩
    convert hv using 1
    apply List.ext_getElem
    · simp [gw]
    · intro i h1 h2
      simp [gw]

end Tape

/-! ## Runs of `E H` -/

section Runs

variable (w : List α)

/-- One step of `E H`. -/
abbrev SE : Config (GC Γ k) (GS σ) w.length → Config (GC Γ k) (GS σ) w.length → Prop :=
  (E H).toNLBA.Next

variable {H w}

theorem next_eq {q q' : GS σ} {h h' : Fin (w.length + 2)} {T T' : Fin (w.length + 2) → GC Γ k}
    {c' : GC Γ k} {d : Dir} (hs : gstep H q (T h) = some (q', c', d))
    (hm : move h d = h') (hT : Function.update T h c' = T') : SE H w (q, h, T) (q', h', T') :=
  hm ▸ hT ▸ ⟨q', c', d, hs, rfl⟩

theorem next_to {q q' : GS σ} {h h' : Fin (w.length + 2)} {T : Fin (w.length + 2) → GC Γ k}
    {d : Dir} (hs : gstep H q (T h) = some (q', T h, d)) (hm : move h d = h') :
    SE H w (q, h, T) (q', h', T) :=
  next_eq hs hm (Function.update_eq_self _ _)

theorem stuck_acc (h : Fin (w.length + 2)) (T : Fin (w.length + 2) → GC Γ k) (y) :
    ¬ SE H w (.acc, h, T) y := by
  rintro ⟨q', g', d, hm, -⟩
  have hm' : gstep H .acc (T h) = some (q', g', d) := hm
  simp [gstep] at hm'

theorem stuck_rej (h : Fin (w.length + 2)) (T : Fin (w.length + 2) → GC Γ k) (y) :
    ¬ SE H w (.rej, h, T) y := by
  rintro ⟨q', g', d, hm, -⟩
  have hm' : gstep H .rej (T h) = some (q', g', d) := hm
  simp [gstep] at hm'

variable (ds : Fin (w.length + 2) → Fin (k + 1))

/-! ### Simulating `H` -/

theorem sim_step {q q' : σ} {h : Fin (w.length + 2)} {t : Fin (w.length + 2) → Γ} {g' : Γ}
    {d : Dir} (hq : q ∉ H.accept) (hs : H.step q (t h) = some (q', g', d)) :
    SE H w (.run q, h, rep H w ds t) (.run q', move h d, rep H w ds (Function.update t h g')) := by
  refine next_eq (c' := ⟨srcOf H w h, ds h, g', tagOf h⟩) ?_ rfl ?_
  · simp [gstep, hq, rep, hs]
  · rw [rep_update]; simp

theorem sim_run {q : σ} {h : Fin (w.length + 2)} {t : Fin (w.length + 2) → Γ}
    (hr : ReflTransGen (DetCompl.TT H) (H.start, 0, T0 H w ds) (q, h, t)) :
    ReflTransGen (SE H w) (.run H.start, 0, rep H w ds (T0 H w ds)) (.run q, h, rep H w ds t) := by
  generalize hy : ((q, h, t) : Config Γ σ w.length) = y at hr
  induction hr generalizing q h t with
  | refl => cases hy; exact .refl
  | tail _ hbc ih =>
    subst hy
    obtain ⟨⟨q', g', d, hm, he⟩, hna⟩ := hbc
    cases he
    exact (ih rfl).tail (sim_step ds hna hm)

/-- Reachable configurations, all non-accepting: steps out of non-accepting ones. -/
theorem tt_of {x y : Config Γ σ w.length} (hy : ReflTransGen H.toNLBA.Next x y)
    (hall : ∀ c, ReflTransGen H.toNLBA.Next x c → c.1 ∉ H.accept) :
    ReflTransGen (DetCompl.TT H) x y := by
  induction hy with
  | refl => exact .refl
  | tail hab hbc ih => exact ih.tail ⟨hbc, hall _ hab⟩

/-! ### The counter sweep -/

variable (H) in
open Classical in
/-- The tape during the sweep: the cells `< i` are fresh for the next digits. -/
noncomputable def tapeInc (t : Fin (w.length + 2) → Γ) (i : ℕ) :
    Fin (w.length + 2) → GC Γ k :=
  fun j => if (j : ℕ) < i then rep H w (incT ds) (T0 H w (incT ds)) j else rep H w ds t j

variable (t : Fin (w.length + 2) → Γ)

theorem goL_run : ∀ i (hi : i < w.length + 2),
    ReflTransGen (SE H w) (.goL, ⟨i, hi⟩, rep H w ds t) (.inc true, 0, rep H w ds t) := by
  intro i
  induction i with
  | zero =>
    intro hi
    refine .single (next_to (d := .stay) ?_ rfl)
    simp [gstep, rep, tagOf]
  | succ i ih =>
    intro hi
    refine .head (next_to (q' := .goL) (d := .left) ?_ (DetCompl.move_left_succ hi))
      (ih (by omega))
    simp only [gstep, rep, tagOf]
    split_ifs <;> simp_all

open Classical in
theorem inc_cell (i : ℕ) (hi : i < w.length + 2) :
    gstep H (.inc (decide (CarryTo ds i))) (tapeInc H ds t i ⟨i, hi⟩) =
      (if i = w.length + 1 then
        (if CarryTo ds (i + 1) then some (.rej, tapeInc H ds t (i + 1) ⟨i, hi⟩, .stay)
          else some (.back, tapeInc H ds t (i + 1) ⟨i, hi⟩, .stay))
      else some (.inc (decide (CarryTo ds (i + 1))), tapeInc H ds t (i + 1) ⟨i, hi⟩,
        .right)) := by
  have key := carryTo_succ ds hi
  have hd : (tapeInc H ds t i ⟨i, hi⟩).dg = ds ⟨i, hi⟩ := by simp [tapeInc, rep]
  have hcy : (decide (CarryTo ds i) && decide ((tapeInc H ds t i ⟨i, hi⟩).dg.val + 1 = k + 1)) =
      decide (CarryTo ds (i + 1)) := by
    rw [hd]
    by_cases h1 : CarryTo ds i <;> by_cases h2 : Digits.IsMax (ds ⟨i, hi⟩)
    · have : CarryTo ds (i + 1) := key.mpr ⟨h1, h2⟩
      simp only [Digits.IsMax] at h2
      simp [h1, h2, this]
    · have : ¬ CarryTo ds (i + 1) := fun h' => h2 (key.mp h').2
      simp only [Digits.IsMax] at h2
      simp [h1, this]
      omega
    · have : ¬ CarryTo ds (i + 1) := fun h' => h1 (key.mp h').1
      simp [h1, this]
    · have : ¬ CarryTo ds (i + 1) := fun h' => h1 (key.mp h').1
      simp [h1, this]
  have hnd : nd (decide (CarryTo ds i)) (ds ⟨i, hi⟩) = incT ds ⟨i, hi⟩ := by
    by_cases hc : CarryTo ds i <;> simp [nd, incT, hc]
  have hcell : GC.mk (tapeInc H ds t i ⟨i, hi⟩).src
      (nd (decide (CarryTo ds i)) (tapeInc H ds t i ⟨i, hi⟩).dg)
      ((tapeInc H ds t i ⟨i, hi⟩).src (nd (decide (CarryTo ds i)) (tapeInc H ds t i ⟨i, hi⟩).dg))
      (tapeInc H ds t i ⟨i, hi⟩).tag = tapeInc H ds t (i + 1) ⟨i, hi⟩ := by
    rw [hd, hnd]
    simp [tapeInc, rep, T0]
  have htag : (tapeInc H ds t i ⟨i, hi⟩).tag = tagOf (⟨i, hi⟩ : Fin (w.length + 2)) := by
    simp [tapeInc, rep]
  simp only [gstep, hcy, hcell]
  rw [htag]
  by_cases hl : i = w.length + 1
  · simp [tagOf, hl]
  · have : tagOf (⟨i, hi⟩ : Fin (w.length + 2)) ≠ .R := by
      rw [ne_eq, tag_R]; exact hl
    simp [this, hl]

theorem update_inc (i : ℕ) (hi : i < w.length + 2) :
    Function.update (tapeInc H ds t i) ⟨i, hi⟩ (tapeInc H ds t (i + 1) ⟨i, hi⟩) =
      tapeInc H ds t (i + 1) := by
  funext j
  rw [Function.update_apply]
  split_ifs with hj
  · rw [hj]
  · have : (j : ℕ) ≠ i := fun h' => hj (Fin.ext h')
    simp only [tapeInc]
    split_ifs <;> first | rfl | omega

open Classical in
theorem inc_run : ∀ i (hi : i < w.length + 2),
    ReflTransGen (SE H w) (.inc true, 0, rep H w ds t)
      (.inc (decide (CarryTo ds i)), ⟨i, hi⟩, tapeInc H ds t i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have : tapeInc H ds t 0 = rep H w ds t := by funext j; simp [tapeInc]
    rw [this]
    simp only [carryTo_zero, decide_true]
    exact .refl
  | succ i ih =>
    intro hi
    refine (ih (by omega)).tail
      (next_eq ?_ (DetCompl.move_right_lt _ hi) (update_inc ds t i _))
    rw [inc_cell]
    have : i ≠ w.length + 1 := by omega
    simp [this]

theorem back_run (T : Fin (w.length + 2) → GC Γ k) (hT : ∀ j, (T j).tag = tagOf j) :
    ∀ i (hi : i < w.length + 2),
      ReflTransGen (SE H w) (.back, ⟨i, hi⟩, T) (.run H.start, 0, T) := by
  intro i
  induction i with
  | zero =>
    intro hi
    exact .single (next_to (d := .stay) (by simp [gstep, hT, tagOf]) rfl)
  | succ i ih =>
    intro hi
    refine .head (next_to (q' := .back) (d := .left) ?_ (DetCompl.move_left_succ hi))
      (ih (by omega))
    have : tagOf (⟨i + 1, hi⟩ : Fin (w.length + 2)) ≠ .L := by rw [ne_eq, tag_L]; simp
    simp [gstep, hT, this]

/-- **After `H` halts without accepting:** count, and restart `H` on the next guess, or reject
on overflow. -/
theorem after_halt (h : Fin (w.length + 2)) :
    (¬ CarryTo ds (w.length + 2) → ReflTransGen (SE H w) (.goL, h, rep H w ds t)
      (.run H.start, 0, rep H w (incT ds) (T0 H w (incT ds)))) ∧
    (CarryTo ds (w.length + 2) →
      ∃ y, ReflTransGen (SE H w) (.goL, h, rep H w ds t) y ∧ y.1 = .rej) := by
  classical
  have h1 := (goL_run (H := H) ds t h.val h.isLt).trans
    (inc_run ds t (w.length + 1) (by omega))
  have hstep := inc_cell (H := H) ds t (w.length + 1) (by omega)
  simp only [↓reduceIte] at hstep
  have hmv : move (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) .stay =
    ⟨w.length + 1, by omega⟩ := rfl
  have hfull := update_inc (H := H) ds t (w.length + 1) (by omega)
  have hf' : tapeInc H ds t (w.length + 1 + 1) = rep H w (incT ds) (T0 H w (incT ds)) := by
    funext j; simp [tapeInc, j.isLt]
  rw [hf'] at hfull hstep
  constructor
  · intro hc
    have hc' : ¬ CarryTo ds (w.length + 1 + 1) := hc
    simp only [hc', ↓reduceIte] at hstep
    exact (h1.tail (next_eq hstep hmv hfull)).trans
      (back_run _ (fun j => rfl) (w.length + 1) (by omega))
  · intro hc
    have hc' : CarryTo ds (w.length + 1 + 1) := hc
    simp only [hc', ↓reduceIte] at hstep
    exact ⟨_, h1.tail (next_eq hstep hmv hfull), rfl⟩

/-! ### One guess -/

/-- `H` halts on every word. -/
def Halts (H : DLBA (α × Fin (k + 1)) Γ σ) : Prop :=
  ∀ u, ∃ y, ReflTransGen H.toNLBA.Next (H.toNLBA.init u) y ∧ ∀ z, ¬ H.toNLBA.Next y z

/-- **One guess:** accept if it is a certificate; otherwise reach the counting phase. -/
theorem one_guess (hH : Halts H) :
    (gw w ds ∈ H.accepts → ∃ y, ReflTransGen (SE H w)
      (.run H.start, 0, rep H w ds (T0 H w ds)) y ∧ y.1 = .acc) ∧
    (gw w ds ∉ H.accepts → ∃ h t, ReflTransGen (SE H w)
      (.run H.start, 0, rep H w ds (T0 H w ds)) (.goL, h, rep H w ds t)) := by
  constructor
  · intro ha
    obtain ⟨c, hc, hca⟩ := (acc_iff H w ds).mpr ha
    obtain ⟨⟨q, h, t⟩, hr, hq⟩ := DetCompl.first_acc H hc hca
    refine ⟨_, (sim_run ds hr).tail (next_to (d := .stay) ?_ rfl), rfl⟩
    simp [gstep, rep, hq]
  · intro hn
    obtain ⟨⟨q, h, t⟩, hy, hst⟩ := (halt_iff H w ds).mpr (hH _)
    have hall : ∀ c, ReflTransGen H.toNLBA.Next (H.start, 0, T0 H w ds) c → c.1 ∉ H.accept :=
      fun c hc ha => hn ((acc_iff H w ds).mp ⟨c, hc, ha⟩)
    have hq := hall _ hy
    have hnone : H.step q (t h) = none := by
      cases hs : H.step q (t h) with
      | none => rfl
      | some x =>
        obtain ⟨q', g', d⟩ := x
        exact absurd ⟨q', g', d, hs, rfl⟩ (hst _)
    refine ⟨h, t, (sim_run ds (tt_of hy hall)).tail (next_to (d := .stay) ?_ rfl)⟩
    simp [gstep, rep, hq, hnone]

/-! ### All guesses -/

/-- **The outcome of the search** from the digit track `ds`. -/
theorem reach_out (hH : Halts H) : ∀ m (ds : Fin (w.length + 2) → Fin (k + 1)),
    (k + 1) ^ (w.length + 2) - val ds = m →
    ((∃ ds', val ds ≤ val ds' ∧ gw w ds' ∈ H.accepts) →
      ∃ y, ReflTransGen (SE H w) (.run H.start, 0, rep H w ds (T0 H w ds)) y ∧ y.1 = .acc) ∧
    ((¬ ∃ ds', val ds ≤ val ds' ∧ gw w ds' ∈ H.accepts) →
      ∃ y, ReflTransGen (SE H w) (.run H.start, 0, rep H w ds (T0 H w ds)) y ∧ y.1 = .rej) := by
  intro m
  induction m with
  | zero =>
    intro ds hm
    have := (finFunctionFinEquiv ds).isLt
    simp only [val] at hm
    omega
  | succ m ih =>
    intro ds hm
    have hlt : val ds < (k + 1) ^ (w.length + 2) := by omega
    by_cases hg : gw w ds ∈ H.accepts
    · exact ⟨fun _ => (one_guess ds hH).1 hg,
        fun hn => absurd ⟨ds, le_rfl, hg⟩ hn⟩
    obtain ⟨h, t, hr⟩ := (one_guess ds hH).2 hg
    by_cases hc : CarryTo ds (w.length + 2)
    · rw [allMax_iff] at hc
      obtain ⟨y, hy, hyr⟩ := (after_halt ds t h).2 ((allMax_iff ds).mpr hc)
      refine ⟨?_, fun _ => ⟨y, hr.trans hy, hyr⟩⟩
      rintro ⟨ds', hle, hds'⟩
      have h2 := (finFunctionFinEquiv ds').isLt
      have heq : ds' = ds :=
        finFunctionFinEquiv.injective (Fin.ext (by simp only [val] at *; omega))
      exact absurd (heq ▸ hds') hg
    · have hr' := hr.trans ((after_halt ds t h).1 hc)
      have hv : val (incT ds) = val ds + 1 := by
        rw [val_incT, Nat.mod_eq_of_lt]
        rw [allMax_iff] at hc; omega
      have hih := ih (incT ds) (by omega)
      have hiff : (∃ ds', val ds ≤ val ds' ∧ gw w ds' ∈ H.accepts) ↔
          ∃ ds', val (incT ds) ≤ val ds' ∧ gw w ds' ∈ H.accepts := by
        constructor
        · rintro ⟨ds', hle, hds'⟩
          refine ⟨ds', ?_, hds'⟩
          rcases Nat.lt_or_ge (val ds) (val ds') with h1 | h1
          · omega
          · have heq : ds' = ds :=
              finFunctionFinEquiv.injective (Fin.ext (by simp only [val] at *; omega))
            exact absurd (heq ▸ hds') hg
        · rintro ⟨ds', hle, hds'⟩; exact ⟨ds', by omega, hds'⟩
      constructor
      · intro hex
        obtain ⟨y, hy, hya⟩ := hih.1 (hiff.mp hex)
        exact ⟨y, hr'.trans hy, hya⟩
      · intro hex
        obtain ⟨y, hy, hya⟩ := hih.2 (fun h' => hex (hiff.mpr h'))
        exact ⟨y, hr'.trans hy, hya⟩

end Runs

/-! ## The theorem -/

/-- **`E H` accepts the words with a certificate**, for any always-halting `H`. -/
theorem accepts_E (hH : Halts H) : (E H).accepts = Proj H.accepts := by
  ext w
  rw [mem_proj_iff]
  have hinit : (E H).toNLBA.init w =
      (.run H.start, 0, rep H w (fun _ => 0) (T0 H w (fun _ => 0))) := by
    simp only [NLBA.init, init_tape]; rfl
  have hv : val (fun _ : Fin (w.length + 2) => (0 : Fin (k + 1))) = 0 := val_zero (by omega)
  have hout := reach_out (H := H) (w := w) hH _ (fun _ => 0) rfl
  constructor
  · rintro ⟨y, hy, hya⟩
    by_contra hn
    obtain ⟨⟨q, h, T⟩, hz, hq⟩ := hout.2 (fun ⟨ds', _, h'⟩ => hn ⟨ds', h'⟩)
    change q = .rej at hq
    subst hq
    rw [hinit] at hy
    have hdet : ∀ x y z : Config (GC Γ k) (GS σ) w.length, SE H w x y → SE H w x z → y = z :=
      fun _ _ _ => (E H).next_unique
    have h1 := DetCompl.det_to_stuck hdet hy hz (fun u => stuck_rej h T u)
    obtain ⟨q', h', T'⟩ := y
    have hq' : q' = .acc := hya
    subst hq'
    rcases h1.cases_head with h' | ⟨b, hb, -⟩
    · simp at h'
    · exact stuck_acc _ _ _ hb
  · rintro ⟨ds, hds⟩
    obtain ⟨y, hy, hya⟩ := hout.1 ⟨ds, by rw [hv]; omega, hds⟩
    exact ⟨y, hinit ▸ hy, by rw [hya]; rfl⟩

/-- **DCSL is closed under certificates of linear length**: if `V` is decided by a DLBA, so is
`{w | ∃ γ, |γ| = |w| ∧ w.zip γ ∈ V}`. An LBA that guesses one symbol per cell and then
computes deterministically can be made deterministic. -/
theorem dcsl_proj {V : Set (List (α × Fin (k + 1)))} (hV : V ∈ DCSL (α × Fin (k + 1))) :
    Proj V ∈ DCSL α := by
  obtain ⟨Γ, σ, hΓ, hσ, D, rfl⟩ := hV
  have hH : Halts (DetCompl.compl (DetCompl.compl D)) := DetCompl.compl_halts _
  have hacc : (DetCompl.compl (DetCompl.compl D)).accepts = D.accepts := by
    rw [DetCompl.accepts_compl, DetCompl.accepts_compl, compl_compl]
  refine ⟨_, _, inferInstance, inferInstance, E (DetCompl.compl (DetCompl.compl D)), ?_⟩
  rw [accepts_E _ hH, hacc]

end Automata.LBA.Guess
