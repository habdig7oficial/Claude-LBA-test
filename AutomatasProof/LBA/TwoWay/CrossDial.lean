/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.TwoWay.OneLimited
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# E1: runs as families of locally consistent crossing sequences

This file cuts the tape at **every** boundary at once. Boundary `i` lies between cells `i` and
`i + 1` (`i < L`, with `L = n + 1` the last cell). Each boundary gets a list `H i` of the states
in which the head crosses it. The crossings alternate in direction, and the first one goes right.

**Cell histories.** Cell `j` sees two lists: `lft H j` on its left (`[]` for `j = 0`) and `H j` on
its right. Its local system `CStep` tracks:
* two pointers into these lists;
* the cell's symbol;
* where the head is: `here q`, away to the left (`awayL`), away to the right (`awayR`), or
  accepted (`done`).

A move that leaves the cell must cross with the next listed state, and a move that comes back
must arrive with the next listed state. `CellOK j Cl Cr` says the cell has a history that uses up
both lists.

**Theorem (`accepts_iff_cells`).** `w ∈ M.accepts` iff some family `H` makes every cell consistent.
* `cells_of_run` projects a run with logged crossings (`XStep`) onto its cells.
* `accepts_of_cells` pastes local cell histories back into a run, by induction on the total length
  of the local histories.

Cutting the tape is the white-box structure of LBA configuration graphs: a step touches one cell,
and the cells interact only across boundaries. `CrossDial` turns it into a deterministic
procedure of recursion depth `log n`, instead of Savitch's `log 2^n`.
-/

namespace Automata.TwoWay

open Automata.LBA Relation

variable {α Γ σ : Type} (M : NLBA α Γ σ)

/-! ## Runs that log every boundary -/

/-- A run configuration with crossing logs: state, head, tape, and the list of crossing states for
every boundary. -/
abbrev XC (Γ σ : Type) : Type := σ × ℕ × (ℕ → Γ) × (ℕ → List σ)

/-- The log after a move from `p` to `p'` in state `q'`. -/
def logMove (H : ℕ → List σ) (p p' : ℕ) (q' : σ) : ℕ → List σ :=
  if p' = p + 1 then Function.update H p (H p ++ [q'])
  else if p' + 1 = p then Function.update H p' (H p' ++ [q'])
  else H

/-- One step, logging the crossing (if any). -/
def XStep (w : List α) (a b : XC Γ σ) : Prop :=
  ∃ g' d, (b.1, g', d) ∈ M.step a.1 (a.2.2.1 a.2.1) ∧
    b.2.1 = pmv (w.length + 1) a.2.1 d ∧
    b.2.2.1 = Function.update a.2.2.1 a.2.1 g' ∧
    b.2.2.2 = logMove a.2.2.2 a.2.1 b.2.1 b.1

/-- The start of a logged run. -/
def xinit (w : List α) : XC Γ σ := (M.start, 0, cell M w, fun _ => [])

theorem tstep_of_xstep {w : List α} {a b : XC Γ σ} (h : XStep M w a b) :
    TStep M w (a.1, a.2.1, a.2.2.1) (b.1, b.2.1, b.2.2.1) := by
  obtain ⟨g', d, hs, hp, ht, _⟩ := h
  exact ⟨g', d, hs, hp, ht⟩

/-- Every run can be logged. -/
theorem xrun_of_trun {w : List α} {c : TC Γ σ}
    (h : ReflTransGen (TStep M w) (M.start, 0, cell M w) c) :
    ∃ H, ReflTransGen (XStep M w) (xinit M w) (c.1, c.2.1, c.2.2, H) := by
  induction h with
  | refl => exact ⟨_, .refl⟩
  | @tail b c _ hs ih =>
    obtain ⟨H, hH⟩ := ih
    obtain ⟨g', d, h1, h2, h3⟩ := hs
    exact ⟨logMove H b.2.1 c.2.1 c.1, hH.tail ⟨g', d, h1, h2, h3, rfl⟩⟩

theorem trun_of_xrun {w : List α} {c : XC Γ σ}
    (h : ReflTransGen (XStep M w) (xinit M w) c) :
    ReflTransGen (TStep M w) (M.start, 0, cell M w) (c.1, c.2.1, c.2.2.1) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (tstep_of_xstep M hs)

/-! ## The local system of one cell -/

/-- Where the head is, as seen from one cell. -/
inductive Loc (σ : Type) where
  /-- On this cell, in state `q`. -/
  | here (q : σ)
  /-- Somewhere to the left. -/
  | awayL
  /-- Somewhere to the right. -/
  | awayR
  /-- Accepted while on this cell. -/
  | done
  deriving DecidableEq

/-- A cell's local configuration: pointers into the left and right lists, symbol, head. -/
abbrev LCfg (Γ σ : Type) : Type := ℕ × ℕ × Γ × Loc σ

/-- One step of cell `j` (last cell `L`) against boundary lists `Cl` (left) and `Cr` (right). -/
inductive CStep (L j : ℕ) (Cl Cr : List σ) : LCfg Γ σ → LCfg Γ σ → Prop
  /-- A move that stays on the cell. -/
  | stay {a b : ℕ} {g g' : Γ} {q q' : σ} {d : Dir} :
      (q', g', d) ∈ M.step q g → pmv L j d = j →
      CStep L j Cl Cr (a, b, g, .here q) (a, b, g', .here q')
  /-- A move across the left boundary, in the next listed state. -/
  | exitL {a b : ℕ} {g g' : Γ} {q q' : σ} {d : Dir} :
      (q', g', d) ∈ M.step q g → pmv L j d + 1 = j → Cl[a]? = some q' →
      CStep L j Cl Cr (a, b, g, .here q) (a + 1, b, g', .awayL)
  /-- A move across the right boundary, in the next listed state. -/
  | exitR {a b : ℕ} {g g' : Γ} {q q' : σ} {d : Dir} :
      (q', g', d) ∈ M.step q g → pmv L j d = j + 1 → Cr[b]? = some q' →
      CStep L j Cl Cr (a, b, g, .here q) (a, b + 1, g', .awayR)
  /-- The head comes back from the left, in the next listed state. -/
  | enterL {a b : ℕ} {g : Γ} {q : σ} :
      Cl[a]? = some q → CStep L j Cl Cr (a, b, g, .awayL) (a + 1, b, g, .here q)
  /-- The head comes back from the right, in the next listed state. -/
  | enterR {a b : ℕ} {g : Γ} {q : σ} :
      Cr[b]? = some q → CStep L j Cl Cr (a, b, g, .awayR) (a, b + 1, g, .here q)
  /-- Acceptance while on this cell. -/
  | acc {a b : ℕ} {g : Γ} {q : σ} :
      q ∈ M.accept → CStep L j Cl Cr (a, b, g, .here q) (a, b, g, .done)

/-- The head position as seen from cell `j`. -/
def locOf (p : ℕ) (q : σ) (j : ℕ) : Loc σ :=
  if p = j then .here q else if p < j then .awayL else .awayR

/-- The start of cell `j`, holding `g`. -/
def cinit (j : ℕ) (g : Γ) : LCfg Γ σ := (0, 0, g, locOf 0 M.start j)

/-- A final local configuration: both lists used up, and the head not left on the cell. -/
def CFinal (Cl Cr : List σ) (x : LCfg Γ σ) : Prop :=
  x.1 = Cl.length ∧ x.2.1 = Cr.length ∧ (∀ q, x.2.2.2 ≠ .here q)

/-- **Cell `j` is consistent with its boundary lists.** -/
def CellOK (w : List α) (j : ℕ) (Cl Cr : List σ) : Prop :=
  ∃ x, ReflTransGen (CStep M (w.length + 1) j Cl Cr) (cinit M j (cell M w j)) x ∧ CFinal Cl Cr x

/-- The list on the left of cell `j`. -/
def lft (H : ℕ → List σ) (j : ℕ) : List σ := if j = 0 then [] else H (j - 1)

/-! ## Longer lists keep every local step -/

theorem cstep_mono {L j : ℕ} {Cl Cr : List σ} (X Y : List σ) {x y : LCfg Γ σ}
    (h : CStep M L j Cl Cr x y) : CStep M L j (Cl ++ X) (Cr ++ Y) x y := by
  have hl : ∀ {a : ℕ} {q : σ}, Cl[a]? = some q → (Cl ++ X)[a]? = some q := fun h =>
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1).trans h
  have hr : ∀ {a : ℕ} {q : σ}, Cr[a]? = some q → (Cr ++ Y)[a]? = some q := fun h =>
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1).trans h
  cases h with
  | stay h1 h2 => exact .stay h1 h2
  | exitL h1 h2 h3 => exact .exitL h1 h2 (hl h3)
  | exitR h1 h2 h3 => exact .exitR h1 h2 (hr h3)
  | enterL h1 => exact .enterL (hl h1)
  | enterR h1 => exact .enterR (hr h1)
  | acc h1 => exact .acc h1

theorem crun_mono {L j : ℕ} {Cl Cr : List σ} (X Y : List σ) {x y : LCfg Γ σ}
    (h : ReflTransGen (CStep M L j Cl Cr) x y) :
    ReflTransGen (CStep M L j (Cl ++ X) (Cr ++ Y)) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (cstep_mono M X Y hs)

theorem pmv_cases {lim i : ℕ} (d : Dir) (h : i ≤ lim) :
    pmv lim i d = i ∨ pmv lim i d = i + 1 ∨ pmv lim i d + 1 = i := by
  cases d with
  | left => simp only [pmv]; omega
  | stay => simp [pmv]
  | right => simp only [pmv]; omega

/-! ## Projection: a logged run gives consistent cells -/

/-- The projection invariant: every cell's local run reaches the local view of the current
configuration, against the current logs. -/
def PInv (w : List α) (c : XC Γ σ) : Prop :=
  c.2.1 ≤ w.length + 1 ∧ ∀ j ≤ w.length + 1,
    ReflTransGen (CStep M (w.length + 1) j (lft c.2.2.2 j) (c.2.2.2 j)) (cinit M j (cell M w j))
      ((lft c.2.2.2 j).length, (c.2.2.2 j).length, c.2.2.1 j, locOf c.2.1 c.1 j)

theorem pinv_init (w : List α) : PInv M w (xinit M w) := by
  refine ⟨by simp [xinit], fun j _ => ?_⟩
  simp only [xinit, lft]
  split_ifs <;> exact .refl

theorem lft_update_ne {H : ℕ → List σ} {i j : ℕ} (h : j ≠ i + 1) (X : List σ) :
    lft (Function.update H i X) j = lft H j := by
  unfold lft
  split_ifs with h0
  · rfl
  · exact Function.update_of_ne (by omega) _ _

theorem lft_update_succ (H : ℕ → List σ) (i : ℕ) (X : List σ) :
    lft (Function.update H i X) (i + 1) = X := by
  simp [lft]

theorem pinv_step {w : List α} {a b : XC Γ σ} (hI : PInv M w a) (hs : XStep M w a b) :
    PInv M w b := by
  obtain ⟨hp, hc⟩ := hI
  obtain ⟨q, p, t, H⟩ := a
  obtain ⟨q', p', t', H'⟩ := b
  obtain ⟨g', d, hst, hp', ht', hH'⟩ := hs
  dsimp only at hst hp' ht' hH' hp hc ⊢
  set L := w.length + 1
  have hnear := pmv_cases (lim := L) (i := p) d hp
  have hp'L : p' ≤ L := hp' ▸ pmv_le d hp
  subst ht' hH'
  refine ⟨hp'L, fun j hj => ?_⟩
  dsimp only
  rcases hnear with h0 | h1 | h2
  · -- the head stays
    have e : p' = p := hp' ▸ h0
    subst e
    have hl : logMove H p' p' q' = H := by simp [logMove]
    rw [hl]
    by_cases hjp : j = p'
    · subst hjp
      refine (hc j hj).tail ?_
      simp only [locOf, ite_true, Function.update_self]
      exact .stay hst h0
    · rw [Function.update_of_ne hjp]
      have : locOf p' q' j = locOf p' q j := by simp [locOf, Ne.symm hjp]
      rw [this]; exact hc j hj
  · -- the head moves right: boundary p
    have e : p' = p + 1 := hp' ▸ h1
    subst e
    have hl : logMove H p (p + 1) q' = Function.update H p (H p ++ [q']) := by simp [logMove]
    rw [hl]
    by_cases hjp : j = p
    · subst hjp
      have h := crun_mono M [] [q'] (hc j hj)
      rw [List.append_nil] at h
      rw [lft_update_ne (by omega), Function.update_self, Function.update_self]
      refine h.tail ?_
      simp only [locOf, ite_true, show ¬ (j + 1 = j) from by omega,
        show ¬ (j + 1 < j) from by omega, ite_false, List.length_append, List.length_singleton]
      exact .exitR hst h1 (by simp)
    by_cases hjp1 : j = p + 1
    · subst hjp1
      have h := crun_mono M [q'] [] (hc (p + 1) hj)
      rw [List.append_nil] at h
      rw [lft_update_succ, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hlp : lft H (p + 1) = H p := by simp [lft]
      rw [hlp] at h
      refine h.tail ?_
      simp only [locOf, ite_true, show ¬ (p = p + 1) from by omega, show p < p + 1 from by omega,
        ite_false, ite_true, List.length_append, List.length_singleton]
      exact .enterL (by simp)
    · rw [lft_update_ne hjp1, Function.update_of_ne hjp, Function.update_of_ne hjp]
      have : locOf (p + 1) q' j = locOf p q j := by
        simp only [locOf]; split_ifs <;> first | rfl | omega
      rw [this]; exact hc j hj
  · -- the head moves left: boundary p - 1
    have hp1 : 1 ≤ p := by omega
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have e : p' = k := by omega
    subst e
    have hl : logMove H (p' + 1) p' q' = Function.update H p' (H p' ++ [q']) := by
      unfold logMove; split_ifs <;> first | omega | rfl
    rw [hl]
    by_cases hjp : j = p' + 1
    · subst hjp
      have h := crun_mono M [q'] [] (hc (p' + 1) hj)
      rw [List.append_nil] at h
      rw [lft_update_succ, Function.update_of_ne (by omega), Function.update_self]
      have hlp : lft H (p' + 1) = H p' := by simp [lft]
      rw [hlp] at h
      refine h.tail ?_
      simp only [locOf, ite_true, show ¬ (p' = p' + 1) from by omega,
        show p' < p' + 1 from by omega, ite_false, ite_true, List.length_append,
        List.length_singleton]
      exact .exitL hst (by omega) (by simp)
    by_cases hjp1 : j = p'
    · subst hjp1
      have h := crun_mono M [] [q'] (hc j hj)
      rw [List.append_nil] at h
      rw [lft_update_ne (by omega), Function.update_self, Function.update_of_ne (by omega)]
      refine h.tail ?_
      simp only [locOf, ite_true, show ¬ (j + 1 = j) from by omega,
        show ¬ (j + 1 < j) from by omega, ite_false, List.length_append, List.length_singleton]
      exact .enterR (by simp)
    · rw [lft_update_ne (by omega), Function.update_of_ne hjp1, Function.update_of_ne hjp]
      have : locOf p' q' j = locOf (p' + 1) q j := by
        simp only [locOf]; split_ifs <;> first | rfl | omega
      rw [this]; exact hc j hj

/-- **Projection.** The logs of an accepting run make every cell consistent. -/
theorem cells_of_run {w : List α} {c : XC Γ σ} (h : ReflTransGen (XStep M w) (xinit M w) c)
    (hacc : c.1 ∈ M.accept) : ∀ j ≤ w.length + 1, CellOK M w j (lft c.2.2.2 j) (c.2.2.2 j) := by
  have hI : PInv M w c := by
    clear hacc
    induction h with
    | refl => exact pinv_init M w
    | tail _ hs ih => exact pinv_step M ih hs
  intro j hj
  by_cases hjp : c.2.1 = j
  · have r := hI.2 j hj
    rw [show locOf c.2.1 c.1 j = .here c.1 from by simp [locOf, hjp]] at r
    exact ⟨_, r.tail (.acc hacc), rfl, rfl, fun _ h => by cases h⟩
  · refine ⟨_, hI.2 j hj, rfl, rfl, fun q h => ?_⟩
    simp only [locOf, hjp, ite_false] at h
    split_ifs at h

/-! ## Pasting: consistent cells give a run -/

/-- Exactly `n` steps. -/
inductive NSteps {β : Type*} (R : β → β → Prop) : ℕ → β → β → Prop
  /-- No step. -/
  | refl (a : β) : NSteps R 0 a a
  /-- One step, then `n` more. -/
  | head {n : ℕ} {a b c : β} : R a b → NSteps R n b c → NSteps R (n + 1) a c

theorem nsteps_of_rtg {β : Type*} {R : β → β → Prop} {a b : β} (h : ReflTransGen R a b) :
    ∃ n, NSteps R n a b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | head hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .head hs hn⟩

theorem nsteps_inv {β : Type*} {R : β → β → Prop} {n : ℕ} {a b : β} (h : NSteps R n a b) :
    (n = 0 ∧ a = b) ∨ ∃ k c, n = k + 1 ∧ R a c ∧ NSteps R k c b := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | head hs hr => exact Or.inr ⟨_, _, rfl, hs, hr⟩

variable {M} in
/-- The steps available to a cell holding the head. -/
theorem cstep_here {L j : ℕ} {Cl Cr : List σ} {a b : ℕ} {g : Γ} {q : σ} {y : LCfg Γ σ}
    (h : CStep M L j Cl Cr (a, b, g, .here q) y) :
    (∃ q' g' d, (q', g', d) ∈ M.step q g ∧ pmv L j d = j ∧ y = (a, b, g', .here q')) ∨
    (∃ q' g' d, (q', g', d) ∈ M.step q g ∧ pmv L j d + 1 = j ∧ Cl[a]? = some q' ∧
      y = (a + 1, b, g', .awayL)) ∨
    (∃ q' g' d, (q', g', d) ∈ M.step q g ∧ pmv L j d = j + 1 ∧ Cr[b]? = some q' ∧
      y = (a, b + 1, g', .awayR)) ∨
    (q ∈ M.accept) := by
  generalize hx : ((a, b, g, .here q) : LCfg Γ σ) = x at h
  cases h with
  | stay h1 h2 => simp only [Prod.mk.injEq, Loc.here.injEq] at hx; obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
                  exact Or.inl ⟨_, _, _, h1, h2, rfl⟩
  | exitL h1 h2 h3 => simp only [Prod.mk.injEq, Loc.here.injEq] at hx
                      obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
                      exact Or.inr (Or.inl ⟨_, _, _, h1, h2, h3, rfl⟩)
  | exitR h1 h2 h3 => simp only [Prod.mk.injEq, Loc.here.injEq] at hx
                      obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
                      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, h1, h2, h3, rfl⟩))
  | enterL _ => simp at hx
  | enterR _ => simp at hx
  | acc h1 => simp only [Prod.mk.injEq, Loc.here.injEq] at hx
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
              exact Or.inr (Or.inr (Or.inr h1))

variable {M} in
theorem cstep_awayL {L j : ℕ} {Cl Cr : List σ} {a b : ℕ} {g : Γ} {y : LCfg Γ σ}
    (h : CStep M L j Cl Cr (a, b, g, .awayL) y) :
    ∃ q, Cl[a]? = some q ∧ y = (a + 1, b, g, .here q) := by
  generalize hx : ((a, b, g, .awayL) : LCfg Γ σ) = x at h
  cases h with
  | enterL h1 =>
    simp only [Prod.mk.injEq] at hx; obtain ⟨rfl, rfl, rfl, -⟩ := hx; exact ⟨_, h1, rfl⟩
  | _ => simp at hx

variable {M} in
theorem cstep_awayR {L j : ℕ} {Cl Cr : List σ} {a b : ℕ} {g : Γ} {y : LCfg Γ σ}
    (h : CStep M L j Cl Cr (a, b, g, .awayR) y) :
    ∃ q, Cr[b]? = some q ∧ y = (a, b + 1, g, .here q) := by
  generalize hx : ((a, b, g, .awayR) : LCfg Γ σ) = x at h
  cases h with
  | enterR h1 =>
    simp only [Prod.mk.injEq] at hx; obtain ⟨rfl, rfl, rfl, -⟩ := hx; exact ⟨_, h1, rfl⟩
  | _ => simp at hx

/-- The left pointer of cell `j`, from the per-boundary counts `K`. -/
def lp (K : ℕ → ℕ) (j : ℕ) : ℕ := if j = 0 then 0 else K (j - 1)

/-- Cell `j`'s local view of a global configuration. -/
def view (K : ℕ → ℕ) (t : ℕ → Γ) (p : ℕ) (q : σ) (j : ℕ) : LCfg Γ σ :=
  (lp K j, K j, t j, locOf p q j)

theorem lp_update_ne {K : ℕ → ℕ} {i j : ℕ} (h : j ≠ i + 1) (v : ℕ) :
    lp (Function.update K i v) j = lp K j := by
  unfold lp; split_ifs with h0
  · rfl
  · exact Function.update_of_ne (by omega) _ _

theorem sum_lt_of {L p : ℕ} (hp : p ≤ L) {m m' : ℕ → ℕ} (hle : ∀ j ≤ L, m' j ≤ m j)
    (hlt : m' p < m p) : ∑ j ∈ Finset.range (L + 1), m' j < ∑ j ∈ Finset.range (L + 1), m j :=
  Finset.sum_lt_sum (fun j hj => hle j (by simpa [Nat.lt_succ_iff] using hj))
    ⟨p, by simpa [Nat.lt_succ_iff] using hp, hlt⟩

/-- **Pasting.** Local histories of all cells, against one family of boundary lists, glue into an
accepting run. The induction is on the total remaining length of the local histories. -/
theorem accepts_of_cells {w : List α} (H : ℕ → List σ)
    (hok : ∀ j ≤ w.length + 1, CellOK M w j (lft H j) (H j)) : w ∈ M.accepts := by
  set L := w.length + 1 with hL
  choose x hx hfin using hok
  have hn : ∀ j (hj : j ≤ L), ∃ n, NSteps (CStep M L j (lft H j) (H j)) n
      (cinit M j (cell M w j)) (x j hj) := fun j hj => nsteps_of_rtg (hx j hj)
  choose m hm using hn
  -- extend the choices to all `j`
  let X : ℕ → LCfg Γ σ := fun j => if hj : j ≤ L then x j hj else (0, 0, cell M w j, .done)
  let m0 : ℕ → ℕ := fun j => if hj : j ≤ L then m j hj else 0
  suffices key : ∀ S (q : σ) (p : ℕ) (t : ℕ → Γ) (K mm : ℕ → ℕ),
      ∑ j ∈ Finset.range (L + 1), mm j = S → p ≤ L →
      ReflTransGen (TStep M w) (M.start, 0, cell M w) (q, p, t) →
      (∀ j ≤ L, NSteps (CStep M L j (lft H j) (H j)) (mm j) (view K t p q j) (X j)) →
      w ∈ M.accepts by
    refine key _ M.start 0 (cell M w) (fun _ => 0) m0 rfl (by omega) .refl fun j hj => ?_
    have e1 : view (fun _ => 0) (cell M w) 0 M.start j = cinit M j (cell M w j) := by
      simp only [view, cinit, lp]; split_ifs <;> rfl
    simp only [e1, X, m0, hj, ↓reduceDIte]
    exact hm j hj
  have hXfin : ∀ j (hj : j ≤ L), CFinal (lft H j) (H j) (X j) := fun j hj => by
    simp only [X, hj, ↓reduceDIte]; exact hfin j hj
  intro S
  induction S using Nat.strong_induction_on with
  | _ S ih =>
  intro q p t K mm hS hp hrun hloc
  have hvp : view K t p q p = (lp K p, K p, t p, .here q) := by simp [view, locOf]
  have hNp := hloc p hp
  rw [hvp] at hNp
  rcases nsteps_inv hNp with ⟨-, he⟩ | ⟨k, y, hk, hs, hrest⟩
  · exact absurd (congrArg (fun z : LCfg Γ σ => z.2.2.2) he) (by
      simpa using fun h => (hXfin p hp).2.2 q h.symm)
  rcases cstep_here hs with ⟨q', g', d, hst, h0, rfl⟩ | ⟨q', g', d, hst, h2, hlook, rfl⟩ |
    ⟨q', g', d, hst, h1, hlook, rfl⟩ | hacc
  · -- a move inside the cell
    refine ih _ ?_ q' p (Function.update t p g') K (Function.update mm p k) rfl hp
      (hrun.tail ⟨g', d, hst, h0.symm, rfl⟩) fun j hj => ?_
    · rw [← hS]
      exact sum_lt_of hp (fun j _ => by by_cases h : j = p <;> simp [h, hk])
        (by simp [hk])
    by_cases hjp : j = p
    · subst hjp; simpa [view, locOf] using hrest
    · have hv : view K (Function.update t p g') p q' j = view K t p q j := by
        simp [view, locOf, hjp, Ne.symm hjp]
      rw [hv, Function.update_of_ne hjp]; exact hloc j hj
  · -- a move to the left, across boundary `p - 1`
    obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
    have hlpi : lp K (i + 1) = K i := by simp [lp]
    have hlfi : lft H (i + 1) = H i := by simp [lft]
    rw [hlpi, hlfi] at hlook
    have hNi := hloc i (by omega)
    have hvi : view K t (i + 1) q i = (lp K i, K i, t i, .awayR) := by simp [view, locOf]
    rw [hvi] at hNi
    rcases nsteps_inv hNi with ⟨-, he⟩ | ⟨k', y', hk', hs', hrest'⟩
    · have := (hXfin i (by omega)).2.1
      rw [← he] at this
      simp only at this
      have := (List.getElem?_eq_some_iff.mp hlook).1
      omega
    obtain ⟨q2, hq2, rfl⟩ := cstep_awayR hs'
    rw [hlook] at hq2
    cases hq2
    have hpi : pmv L (i + 1) d = i := by omega
    refine ih _ ?_ q' i (Function.update t (i + 1) g') (Function.update K i (K i + 1))
      (Function.update (Function.update mm (i + 1) k) i k') rfl (by omega)
      (hrun.tail ⟨g', d, hst, hpi.symm, rfl⟩) fun j hj => ?_
    · rw [← hS]
      refine sum_lt_of hp (fun j _ => ?_) (by simp [hk])
      by_cases h1 : j = i
      · subst h1; simp [hk']
      · by_cases h2 : j = i + 1
        · subst h2; simp [hk]
        · simp [h1, h2]
    by_cases hj1 : j = i + 1
    · subst hj1
      rw [Function.update_of_ne (by omega), Function.update_self]
      have hv : view (Function.update K i (K i + 1)) (Function.update t (i + 1) g') i q' (i + 1) =
          (K i + 1, K (i + 1), g', .awayL) := by
        simp [view, locOf, lp]
      rw [hv, hlfi]
      rwa [hlfi] at hrest
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have hv : view (Function.update K j (K j + 1)) (Function.update t (j + 1) g') j q' j =
          (lp K j, K j + 1, t j, .here q') := by
        simp only [view, locOf, ite_true, Function.update_self,
          Function.update_of_ne (show j ≠ j + 1 by omega)]
        rw [lp_update_ne (by omega)]
      rw [hv]; exact hrest'
    · rw [Function.update_of_ne hji, Function.update_of_ne hj1]
      have hv : view (Function.update K i (K i + 1)) (Function.update t (i + 1) g') i q' j =
          view K t (i + 1) q j := by
        simp only [view, Function.update_of_ne hji, Function.update_of_ne hj1]
        rw [lp_update_ne hj1]
        congr 3
        simp only [locOf]; split_ifs <;> first | rfl | omega
      rw [hv]; exact hloc j hj
  · -- a move to the right, across boundary `p`
    have hp1 : p + 1 ≤ L := h1 ▸ pmv_le d hp
    have hNi := hloc (p + 1) hp1
    have hvi : view K t p q (p + 1) = (K p, K (p + 1), t (p + 1), .awayL) := by
      simp [view, locOf, lp]
    have hlfi : lft H (p + 1) = H p := by simp [lft]
    rw [hvi, hlfi] at hNi
    rcases nsteps_inv hNi with ⟨-, he⟩ | ⟨k', y', hk', hs', hrest'⟩
    · have := (hXfin (p + 1) hp1).1
      rw [← he, hlfi] at this
      simp only at this
      have := (List.getElem?_eq_some_iff.mp hlook).1
      omega
    obtain ⟨q2, hq2, rfl⟩ := cstep_awayL hs'
    rw [hlook] at hq2
    cases hq2
    refine ih _ ?_ q' (p + 1) (Function.update t p g') (Function.update K p (K p + 1))
      (Function.update (Function.update mm p k) (p + 1) k') rfl hp1
      (hrun.tail ⟨g', d, hst, h1.symm, rfl⟩) fun j hj => ?_
    · rw [← hS]
      refine sum_lt_of hp (fun j _ => ?_) (by simp [hk])
      by_cases h1 : j = p + 1
      · subst h1; simp [hk']
      · by_cases h2 : j = p
        · subst h2; simp [hk]
        · simp [h1, h2]
    by_cases hjp : j = p
    · subst hjp
      rw [Function.update_of_ne (by omega), Function.update_self]
      have hv : view (Function.update K j (K j + 1)) (Function.update t j g') (j + 1) q' j =
          (lp K j, K j + 1, g', .awayR) := by
        simp only [view, locOf, Function.update_self, show ¬ (j + 1 = j) from by omega,
          show ¬ (j + 1 < j) from by omega, ite_false]
        rw [lp_update_ne (by omega)]
      rw [hv]; exact hrest
    by_cases hj1 : j = p + 1
    · subst hj1
      rw [Function.update_self]
      have hv : view (Function.update K p (K p + 1)) (Function.update t p g') (p + 1) q' (p + 1) =
          (K p + 1, K (p + 1), t (p + 1), .here q') := by
        simp [view, locOf, lp]
      rw [hv, hlfi]; exact hrest'
    · rw [Function.update_of_ne hj1, Function.update_of_ne hjp]
      have hv : view (Function.update K p (K p + 1)) (Function.update t p g') (p + 1) q' j =
          view K t p q j := by
        simp only [view, Function.update_of_ne hjp]
        rw [lp_update_ne hj1]
        congr 3
        simp only [locOf]; split_ifs <;> first | rfl | omega
      rw [hv]; exact hloc j hj
  · -- acceptance on the current cell
    exact accepts_of_tsys M w hrun hacc

/-- **Runs are exactly families of locally consistent crossing sequences.** -/
theorem accepts_iff_cells (w : List α) :
    w ∈ M.accepts ↔ ∃ H : ℕ → List σ, ∀ j ≤ w.length + 1, CellOK M w j (lft H j) (H j) := by
  constructor
  · intro h
    obtain ⟨c, hc, hacc⟩ := tsys_of_accepts (M := M) h
    obtain ⟨H, hH⟩ := xrun_of_trun M hc
    exact ⟨H, cells_of_run M hH hacc⟩
  · rintro ⟨H, hH⟩
    exact accepts_of_cells M H hH

end Automata.TwoWay
