/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.Machine
import Mathlib.Tactic.DeriveFintype

/-!
# From LBAs to space-bounded machines: `CSL ⊆ NSPACE(n)` and `DCSL ⊆ DSPACE(n)`

This is the first **machine construction**: from an LBA `M` we build an offline
machine `M.toNTM` that uses exactly `n` work cells and accepts the same words.

An LBA works *in place* on its input. The offline machine has a read-only input
tape, so it first makes a writable copy:

```
  Phase 1 (copy):    move both heads right together, copying each input cell
                     onto the work tape, until the input head sees ⊣.
                     The work tape is now exactly the LBA's initial tape ⊢ w ⊣.
  Phase 2 (rewind):  move both heads left together until the input head sees ⊢.
                     (The input head tells us where the left end is. Reading the
                     work tape could not, because ⊢ may also appear in its middle.)
  Phase 3 (sim q):   run the LBA on the work tape, step by step, with the
                     input head parked on ⊢.
```

**Proof strategy.**

* *Completeness* (LBA accepts ⟹ machine accepts): follow the three phases
  (`reach_copy`, `reach_rewind`, `reach_sim`).
* *Soundness* (machine accepts ⟹ LBA accepts): every reachable configuration is
  either a copy configuration, a rewind configuration, or a *faithful image*
  `simConf d` of a configuration `d` reachable by the LBA (`good_of_reach`).
  Only the last kind can be accepting.

The phases 1 and 2 are *deterministic*: each of their configurations has exactly
one successor. We use `NTM.next_iff_of_step_eq_singleton` to prove it.

The converse inclusions (`NSPACE(n) ⊆ CSL`, `DSPACE(n) ⊆ DCSL`) need an LBA to
hold the input *and* the work tape on one tape (two "tracks"). They are the next
step of the foundation.
-/

namespace Automata.Space

open Automata.LBA

/-- The control phases of the simulating machine. -/
inductive Phase (σ : Type)
  | copy
  | rewind
  | sim (q : σ)
  deriving Fintype

variable {α Γ σ : Type}

/-- The tape symbol the LBA has on a cell whose input-tape content is `x`. -/
def copySym (M : NLBA α Γ σ) : InSym α → Γ
  | .lend => M.lmark
  | .sym a => M.embed a
  | .rend => M.rmark

/-- The LBA's initial tape is the input tape, translated cell by cell. -/
theorem initTape_eq (M : NLBA α Γ σ) (w : List α) (i : Fin (w.length + 2)) :
    M.initTape w i = copySym M (inputAt w i) := by
  unfold NLBA.initTape inputAt
  split_ifs <;> rfl

/-- **The simulating machine.** It uses the LBA's own tape alphabet. -/
def _root_.Automata.LBA.NLBA.toNTM (M : NLBA α Γ σ) : NTM α Γ (Phase σ) where
  blank := M.lmark
  wl := M.lmark
  wr := M.rmark
  step
    | .copy, x, g =>
        if x.isRend then {(.rewind, .stay, g, .stay)}
        else {(.copy, .right, copySym M x, .right)}
    | .rewind, x, g =>
        if x.isLend then {(.sim M.start, .stay, g, .stay)}
        else {(.rewind, .left, g, .left)}
    | .sim q, _, g => (fun m => (Phase.sim m.1, Dir.stay, m.2.1, m.2.2)) '' M.step q g
  start := .copy
  accept := Phase.sim '' M.accept

/-! ## Small facts about head moves and the machine's steps -/

theorem move_right_mk {m k : ℕ} (hk : k < m + 1) (h : k + 1 < m + 1) :
    move (⟨k, hk⟩ : Fin (m + 1)) .right = ⟨k + 1, h⟩ := by
  simp [move, h]

theorem move_left_mk {m k : ℕ} (hk : k + 1 < m + 1) (h : k < m + 1) :
    move (⟨k + 1, hk⟩ : Fin (m + 1)) .left = ⟨k, h⟩ := by
  simp [move]

theorem iff_of_eq_right {β : Type} {a b : β} (h : a = b) (x : β) : x = a ↔ x = b := by
  rw [h]

section Steps

variable (M : NLBA α Γ σ)

theorem step_copy {x : InSym α} (hx : x.isRend = false) (g : Γ) :
    M.toNTM.step .copy x g = {(.copy, .right, copySym M x, .right)} := by
  simp [NLBA.toNTM, hx]

theorem step_copy_rend {x : InSym α} (hx : x.isRend = true) (g : Γ) :
    M.toNTM.step .copy x g = {(.rewind, .stay, g, .stay)} := by
  simp [NLBA.toNTM, hx]

theorem step_rewind {x : InSym α} (hx : x.isLend = false) (g : Γ) :
    M.toNTM.step .rewind x g = {(.rewind, .left, g, .left)} := by
  simp [NLBA.toNTM, hx]

theorem step_rewind_lend {x : InSym α} (hx : x.isLend = true) (g : Γ) :
    M.toNTM.step .rewind x g = {(.sim M.start, .stay, g, .stay)} := by
  simp [NLBA.toNTM, hx]

end Steps

/-! ## The configurations of the three phases

Fix the LBA `M` and the input `w`; write `n = w.length`. The machine uses `n` work
cells, so its work tape has the same `n + 2` cells as the LBA's tape. -/

section Run

variable (M : NLBA α Γ σ) (w : List α)

/-- Work tape after copying the first `k` cells: cells `< k` hold the LBA's
initial tape, the others are still in their initial state. -/
def tapeK (k : ℕ) : Fin (w.length + 2) → Γ := fun j =>
  if (j : ℕ) < k then M.initTape w j else M.toNTM.workInit w.length j

/-- Phase 1, about to copy cell `k`. -/
def copyConf (k : ℕ) (hk : k < w.length + 2) :
    Space.Config Γ (Phase σ) w.length w.length :=
  ⟨.copy, ⟨k, hk⟩, ⟨k, hk⟩, tapeK M w k⟩

/-- Phase 2, both heads on cell `k`; the work tape is the LBA's initial tape. -/
def rewindConf (k : ℕ) (hk : k < w.length + 2) :
    Space.Config Γ (Phase σ) w.length w.length :=
  ⟨.rewind, ⟨k, hk⟩, ⟨k, hk⟩, M.initTape w⟩

/-- Phase 3: the image of the LBA configuration `d`. -/
def simConf (d : LBA.Config Γ σ w.length) : Space.Config Γ (Phase σ) w.length w.length :=
  ⟨.sim d.1, 0, d.2.1, d.2.2⟩

/-- The machine starts in `copyConf 0`. -/
theorem init_eq : M.toNTM.init w w.length = copyConf M w 0 (by omega) := by
  ext <;> simp [NTM.init, copyConf, tapeK, NLBA.toNTM]

/-- Copying cell `k` extends the copied prefix by one cell. -/
theorem update_tapeK (k : ℕ) (hk : k < w.length + 2) :
    Function.update (tapeK M w k) ⟨k, hk⟩ (M.initTape w ⟨k, hk⟩) = tapeK M w (k + 1) := by
  funext j
  by_cases hj : j = ⟨k, hk⟩
  · subst hj
    simp [tapeK]
  · rw [Function.update_of_ne hj]
    have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    simp only [tapeK]
    split_ifs <;> first | rfl | omega

/-- After copying cells `0 … n`, the work tape is the LBA's initial tape (the last
cell already holds `⊣`). -/
theorem tapeK_last : tapeK M w (w.length + 1) = M.initTape w := by
  funext j
  have hj := j.isLt
  simp only [tapeK]
  split_ifs with h
  · rfl
  · have hj' : (j : ℕ) = w.length + 1 := by omega
    simp [NTM.workInit, NLBA.toNTM, NLBA.initTape, hj']

/-! ### One step from each kind of configuration -/

/-- Phase 1, cell `k ≤ n`: copy it and move both heads right. -/
theorem next_copy {k : ℕ} (hk : k ≤ w.length) (c' : Space.Config Γ (Phase σ) w.length w.length) :
    M.toNTM.Next w (copyConf M w k (by omega)) c' ↔ c' = copyConf M w (k + 1) (by omega) := by
  have hr : (inputAt w ⟨k, by omega⟩).isRend = false :=
    Bool.eq_false_iff.mpr fun h => by have := (inputAt_isRend w _).mp h; simp at this; omega
  rw [NTM.next_iff_of_step_eq_singleton (c := copyConf M w k (by omega)) _ (step_copy M hr _)]
  refine iff_of_eq_right ?_ c'
  refine Space.Config.ext rfl ?_ ?_ ?_
  · exact move_right_mk _ (by omega)
  · exact move_right_mk _ (by omega)
  · change Function.update (tapeK M w k) ⟨k, _⟩ (copySym M (inputAt w ⟨k, _⟩)) = tapeK M w (k + 1)
    rw [← initTape_eq]
    exact update_tapeK M w k _

/-- Phase 1, cell `n + 1` (the input head sees `⊣`): switch to phase 2. -/
theorem next_copy_last (c' : Space.Config Γ (Phase σ) w.length w.length) :
    M.toNTM.Next w (copyConf M w (w.length + 1) (by omega)) c' ↔
      c' = rewindConf M w (w.length + 1) (by omega) := by
  have hr : (inputAt w ⟨w.length + 1, by omega⟩).isRend = true :=
    (inputAt_isRend w _).mpr rfl
  rw [NTM.next_iff_of_step_eq_singleton (c := copyConf M w (w.length + 1) (by omega)) _
    (step_copy_rend M hr _)]
  refine iff_of_eq_right ?_ c'
  refine Space.Config.ext rfl rfl rfl ?_
  change Function.update (tapeK M w (w.length + 1)) _ (tapeK M w (w.length + 1) _) = M.initTape w
  rw [Function.update_eq_self, tapeK_last]

/-- Phase 2, cell `k + 1`: move both heads left. -/
theorem next_rewind {k : ℕ} (hk : k + 1 ≤ w.length + 1)
    (c' : Space.Config Γ (Phase σ) w.length w.length) :
    M.toNTM.Next w (rewindConf M w (k + 1) (by omega)) c' ↔
      c' = rewindConf M w k (by omega) := by
  have hl : (inputAt w ⟨k + 1, by omega⟩).isLend = false :=
    Bool.eq_false_iff.mpr fun h => by have := (inputAt_isLend w _).mp h; simp at this
  rw [NTM.next_iff_of_step_eq_singleton (c := rewindConf M w (k + 1) (by omega)) _
    (step_rewind M hl _)]
  refine iff_of_eq_right ?_ c'
  refine Space.Config.ext rfl ?_ ?_ ?_
  · exact move_left_mk _ _
  · exact move_left_mk _ _
  · exact Function.update_eq_self _ _

/-- Phase 2, cell `0` (the input head sees `⊢`): start the simulation. -/
theorem next_rewind_zero (c' : Space.Config Γ (Phase σ) w.length w.length) :
    M.toNTM.Next w (rewindConf M w 0 (by omega)) c' ↔ c' = simConf w (M.init w) := by
  have hl : (inputAt w ⟨0, by omega⟩).isLend = true := (inputAt_isLend w _).mpr rfl
  rw [NTM.next_iff_of_step_eq_singleton (c := rewindConf M w 0 (by omega)) _
    (step_rewind_lend M hl _)]
  refine iff_of_eq_right ?_ c'
  refine Space.Config.ext rfl (Fin.ext rfl) (Fin.ext rfl) ?_
  exact Function.update_eq_self _ _

/-- Phase 3: the machine makes exactly the LBA's moves. -/
theorem next_sim (d : LBA.Config Γ σ w.length)
    (c' : Space.Config Γ (Phase σ) w.length w.length) :
    M.toNTM.Next w (simConf w d) c' ↔ ∃ d', M.Next d d' ∧ c' = simConf w d' := by
  constructor
  · rintro ⟨q', di, g, dw, hm, rfl⟩
    have hm' : (q', di, g, dw) ∈
        (fun m => (Phase.sim m.1, Dir.stay, m.2.1, m.2.2)) '' M.step d.1 (d.2.2 d.2.1) := hm
    obtain ⟨⟨q₀, g₀, d₀⟩, h₀, he⟩ := hm'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨(q₀, move d.2.1 d₀, Function.update d.2.2 d.2.1 g₀), ⟨q₀, g₀, d₀, h₀, rfl⟩, rfl⟩
  · rintro ⟨d', ⟨q₀, g₀, d₀, h₀, rfl⟩, rfl⟩
    exact ⟨.sim q₀, .stay, g₀, d₀, ⟨(q₀, g₀, d₀), h₀, rfl⟩, rfl⟩

/-! ### Completeness: the machine can follow the three phases -/

/-- Phase 1 reaches every copy configuration. -/
theorem reach_copy : ∀ k (hk : k ≤ w.length + 1),
    Relation.ReflTransGen (M.toNTM.Next w) (M.toNTM.init w w.length)
      (copyConf M w k (by omega)) := by
  intro k
  induction k with
  | zero => intro _; rw [init_eq]
  | succ k ih =>
    intro hk
    exact (ih (by omega)).tail ((next_copy M w (by omega) _).mpr rfl)

/-- Phase 2 reaches every rewind configuration. -/
theorem reach_rewind : ∀ j k (hk : k + j = w.length + 1),
    Relation.ReflTransGen (M.toNTM.Next w) (M.toNTM.init w w.length)
      (rewindConf M w k (by omega)) := by
  intro j
  induction j with
  | zero =>
    intro k hk
    obtain rfl : k = w.length + 1 := by omega
    exact (reach_copy M w _ le_rfl).tail ((next_copy_last M w _).mpr rfl)
  | succ j ih =>
    intro k hk
    exact (ih (k + 1) (by omega)).tail ((next_rewind M w (by omega) _).mpr rfl)

/-- Phase 3 follows every LBA run. -/
theorem reach_sim {d : LBA.Config Γ σ w.length}
    (hd : Relation.ReflTransGen M.Next (M.init w) d) :
    Relation.ReflTransGen (M.toNTM.Next w) (M.toNTM.init w w.length) (simConf w d) := by
  induction hd with
  | refl =>
    exact (reach_rewind M w (w.length + 1) 0 (by omega)).tail
      ((next_rewind_zero M w _).mpr rfl)
  | tail _ h ih => exact ih.tail ((next_sim M w _ _).mpr ⟨_, h, rfl⟩)

/-! ### Soundness: nothing else is reachable -/

/-- The three kinds of reachable configurations. -/
def Good (c : Space.Config Γ (Phase σ) w.length w.length) : Prop :=
  (∃ k, ∃ hk : k ≤ w.length + 1, c = copyConf M w k (by omega)) ∨
  (∃ k, ∃ hk : k ≤ w.length + 1, c = rewindConf M w k (by omega)) ∨
  (∃ d, Relation.ReflTransGen M.Next (M.init w) d ∧ c = simConf w d)

/-- **Invariant:** every reachable configuration is `Good`. -/
theorem good_of_reach {c : Space.Config Γ (Phase σ) w.length w.length}
    (h : Relation.ReflTransGen (M.toNTM.Next w) (M.toNTM.init w w.length) c) :
    Good M w c := by
  induction h with
  | refl => exact Or.inl ⟨0, by omega, init_eq M w⟩
  | tail _ hstep ih =>
    rcases ih with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨d, hd, rfl⟩
    · rcases Nat.lt_or_ge k (w.length + 1) with hlt | hge
      · exact Or.inl ⟨k + 1, by omega, (next_copy M w (by omega) _).mp hstep⟩
      · obtain rfl : k = w.length + 1 := by omega
        exact Or.inr (Or.inl ⟨w.length + 1, le_rfl, (next_copy_last M w _).mp hstep⟩)
    · cases k with
      | zero => exact Or.inr (Or.inr ⟨M.init w, .refl, (next_rewind_zero M w _).mp hstep⟩)
      | succ k => exact Or.inr (Or.inl ⟨k, by omega, (next_rewind M w hk _).mp hstep⟩)
    · obtain ⟨d', hd', rfl⟩ := (next_sim M w d _).mp hstep
      exact Or.inr (Or.inr ⟨d', hd.tail hd', rfl⟩)

end Run

/-! ## The main results -/

/-- **The simulating machine, with `n` work cells, accepts exactly the LBA's language.** -/
theorem _root_.Automata.LBA.NLBA.toNTM_lang (M : NLBA α Γ σ) :
    M.toNTM.lang (fun n => n) = M.accepts := by
  ext w
  constructor
  · rintro ⟨c, hc, q, hq, he⟩
    rcases good_of_reach M w hc with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨d, hd, rfl⟩
    · cases he
    · cases he
    · have hq' : d.1 = q := (Phase.sim.inj he).symm
      exact ⟨d, hd, hq' ▸ hq⟩
  · rintro ⟨d, hd, hacc⟩
    exact ⟨simConf w d, reach_sim M w hd, d.1, hacc, rfl⟩

/-- **`CSL ⊆ NSPACE(n)`**: every context-sensitive language is recognized by a
nondeterministic machine with `n` work cells. -/
theorem csl_subset_nspace (α : Type) : CSL α ⊆ NSPACE α (fun n => n) := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, rfl⟩
  exact ⟨Γ, Phase σ, hΓ, inferInstance, M.toNTM, M.toNTM_lang⟩

/-! ## The deterministic case -/

/-- The same machine for a DLBA. Phases 1 and 2 were already deterministic, and
phase 3 makes the DLBA's unique move. -/
def _root_.Automata.LBA.DLBA.toDTM (D : DLBA α Γ σ) : DTM α Γ (Phase σ) where
  blank := D.lmark
  wl := D.lmark
  wr := D.rmark
  step
    | .copy, x, g =>
        if x.isRend then some (.rewind, .stay, g, .stay)
        else some (.copy, .right, copySym D.toNLBA x, .right)
    | .rewind, x, g =>
        if x.isLend then some (.sim D.start, .stay, g, .stay)
        else some (.rewind, .left, g, .left)
    | .sim q, _, g => (D.step q g).map fun m => (Phase.sim m.1, Dir.stay, m.2.1, m.2.2)
  start := .copy
  accept := Phase.sim '' D.accept

/-- Viewed as a nondeterministic machine, `D.toDTM` is exactly the machine built
from `D` viewed as an NLBA. -/
theorem _root_.Automata.LBA.DLBA.toDTM_toNTM (D : DLBA α Γ σ) :
    D.toDTM.toNTM = D.toNLBA.toNTM := by
  unfold DTM.toNTM NLBA.toNTM
  congr 1
  funext q x g
  cases q with
  | copy =>
    simp only [DLBA.toDTM]
    split_ifs <;> ext y <;> simp [eq_comm]
  | rewind =>
    simp only [DLBA.toDTM, DLBA.toNLBA]
    split_ifs <;> ext y <;> simp [eq_comm]
  | sim q =>
    simp only [DLBA.toDTM, DLBA.toNLBA]
    ext y
    cases D.step q g <;> simp [eq_comm]

/-- **`DCSL ⊆ DSPACE(n)`**: every deterministic context-sensitive language is
recognized by a deterministic machine with `n` work cells. -/
theorem dcsl_subset_dspace (α : Type) : DCSL α ⊆ DSPACE α (fun n => n) := by
  rintro L ⟨Γ, σ, hΓ, hσ, D, rfl⟩
  refine ⟨Γ, Phase σ, hΓ, inferInstance, D.toDTM, ?_⟩
  change D.toDTM.toNTM.lang _ = D.toNLBA.accepts
  rw [D.toDTM_toNTM, D.toNLBA.toNTM_lang]

end Automata.Space
