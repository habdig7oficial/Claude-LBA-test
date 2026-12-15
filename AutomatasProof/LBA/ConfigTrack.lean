/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# LBA configurations written on a track

To count configurations with a pass machine, a configuration `(q, h, t)` of an LBA on
an input of length `n` is written on a **track** of `n + 2` cells:
```
   cell i  ↦  (t i, some q)   if i = h   (the head, carrying the state)
   cell i  ↦  (t i, none)     otherwise
```
This file shows that the two questions the counting algorithm asks can be answered by
**one left-to-right pass** with finite memory:

* `edge_iff`: track `b` encodes a successor of the configuration on track `a` iff both
  tracks have exactly one head and a **local window condition** holds at every cell
  (looking only at cells `i - 1`, `i`, `i + 1`);
* `edgeFold_iff`, `accFold_iff`: the corresponding folds over the cells compute these
  answers exactly.
-/

namespace Automata.LBA.Track

variable {α Γ σ : Type} (M : NLBA α Γ σ) {n : ℕ}

/-- The track of a configuration. -/
def enc (c : Config Γ σ n) : Fin (n + 2) → Γ × Option σ := fun i =>
  (c.2.2 i, if i = c.2.1 then some c.1 else none)

/-- `b` encodes a successor of the configuration encoded by `a`. -/
def EdgeT (a b : Fin (n + 2) → Γ × Option σ) : Prop :=
  ∃ c c', a = enc c ∧ b = enc c' ∧ M.Next c c'

/-- `a` encodes an accepting configuration. -/
def AccT (a : Fin (n + 2) → Γ × Option σ) : Prop := ∃ c, a = enc c ∧ c.1 ∈ M.accept

/-- Exactly one cell carries a head. -/
def One (a : Fin (n + 2) → Γ × Option σ) : Prop :=
  ∃ h q, (a h).2 = some q ∧ ∀ i, i ≠ h → (a i).2 = none

theorem enc_injective : Function.Injective (enc (Γ := Γ) (σ := σ) (n := n)) := by
  rintro ⟨q, h, t⟩ ⟨q', h', t'⟩ he
  have h1 := congrFun he h
  have h2 := congrFun he h'
  simp only [enc, ↓reduceIte] at h1 h2
  by_cases hh : h = h'
  · subst hh
    simp only [Prod.mk.injEq, ↓reduceIte, Option.some.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    have ht : t = t' := funext fun i => (Prod.mk.inj (congrFun he i)).1
    subst ht
    rfl
  · simp [hh] at h1

theorem one_enc (c : Config Γ σ n) : One (enc c) :=
  ⟨c.2.1, c.1, by simp [enc], fun i hi => by simp [enc, hi]⟩

/-- A track with exactly one head encodes a configuration. -/
theorem eq_enc_of_one {a : Fin (n + 2) → Γ × Option σ} {h : Fin (n + 2)} {q : σ}
    (hh : (a h).2 = some q) (ho : ∀ i, i ≠ h → (a i).2 = none) :
    a = enc (q, h, fun i => (a i).1) := by
  funext i
  by_cases hi : i = h
  · subst hi; simp [enc, ← hh]
  · simp [enc, hi, ← ho i hi]

/-! ## The local window condition -/

/-- The cell a head move lands on, given the neighbours (`none` beyond the tape). -/
def pick {D : Type} (d : Dir) (bp : Option D) (bc : D) (bn : Option D) : D :=
  match d with
  | .left => bp.getD bc
  | .stay => bc
  | .right => bn.getD bc

/-- **The window condition at a cell.** Where `a` has no head, the tape symbol is
copied. Where `a` has its head (state `q`, symbol `γ`), the machine made a move
`(q', γ', d) ∈ step q γ`: `b` holds `γ'` here and its head, in state `q'`, is on the cell
reached by `d`. -/
def EvalW (ac : Γ × Option σ) (bp : Option (Γ × Option σ)) (bc : Γ × Option σ)
    (bn : Option (Γ × Option σ)) : Prop :=
  match ac.2 with
  | none => bc.1 = ac.1
  | some q => ∃ q' d, (q', bc.1, d) ∈ M.step q ac.1 ∧ (pick d bp bc bn).2 = some q'

/-- The left neighbour of cell `i` (`none` at cell `0`). -/
def prevB {D : Type} (b : Fin (n + 2) → D) (i : Fin (n + 2)) : Option D :=
  if h : 0 < (i : ℕ) then some (b ⟨i - 1, by omega⟩) else none

/-- The right neighbour of cell `i` (`none` at the last cell). -/
def nextB {D : Type} (b : Fin (n + 2) → D) (i : Fin (n + 2)) : Option D :=
  if h : (i : ℕ) + 1 < n + 2 then some (b ⟨i + 1, h⟩) else none

/-- `pick` finds exactly the cell that the (clamped) head move reaches. -/
theorem pick_eq {D : Type} (b : Fin (n + 2) → D) (i : Fin (n + 2)) (d : Dir) :
    pick d (prevB b i) (b i) (nextB b i) = b (move i d) := by
  cases d with
  | left =>
    simp only [pick, prevB, move]
    split_ifs with h
    · rfl
    · have : (i : ℕ) = 0 := by omega
      simp only [Option.getD_none]
      congr 1; ext; simp [this]
  | stay => rfl
  | right =>
    simp only [pick, nextB, move]
    split_ifs with h <;> rfl

/-- **The local characterization of a step.** -/
theorem edge_iff (a b : Fin (n + 2) → Γ × Option σ) :
    EdgeT M a b ↔ One a ∧ One b ∧ ∀ i, EvalW M (a i) (prevB b i) (b i) (nextB b i) := by
  constructor
  · rintro ⟨⟨q, h, t⟩, c', rfl, rfl, q', g', d, hm, rfl⟩
    refine ⟨one_enc _, one_enc _, fun i => ?_⟩
    by_cases hi : i = h
    · subst hi
      have hac : (enc (q, i, t) i).2 = some q := by simp [enc]
      unfold EvalW
      rw [hac]
      refine ⟨q', d, ?_, ?_⟩
      · simpa [enc] using hm
      · rw [pick_eq]
        simp [enc]
    · simp [EvalW, enc, hi]
  · rintro ⟨⟨h, q, hh, ho⟩, ⟨h', q'', hh', ho'⟩, hw⟩
    have ha := eq_enc_of_one hh ho
    have hwh := hw h
    simp only [EvalW, hh] at hwh
    obtain ⟨q', d, hm, hp⟩ := hwh
    rw [pick_eq] at hp
    -- the head of `b` is where the move lands
    have hpos : move h d = h' := by
      by_contra hne
      rw [ho' _ hne] at hp
      simp at hp
    subst hpos
    rw [hh'] at hp
    obtain rfl : q'' = q' := Option.some.inj hp
    have hb := eq_enc_of_one hh' ho'
    refine ⟨_, _, ha, hb, q'', (b h).1, d, ?_, ?_⟩
    · simpa using hm
    · refine Prod.ext rfl (Prod.ext rfl ?_)
      funext i
      by_cases hi : i = h
      · subst hi; simp
      · have := hw i
        simp only [EvalW, ho i hi] at this
        simp [Function.update_of_ne hi, this]

/-- **The local characterization of acceptance.** -/
theorem acc_iff (a : Fin (n + 2) → Γ × Option σ) :
    AccT M a ↔ One a ∧ ∃ i q, (a i).2 = some q ∧ q ∈ M.accept := by
  constructor
  · rintro ⟨c, rfl, hc⟩
    exact ⟨one_enc c, c.2.1, c.1, by simp [enc], hc⟩
  · rintro ⟨⟨h, q, hh, ho⟩, i, q', hi, hq'⟩
    have : i = h := by
      by_contra hne
      rw [ho i hne] at hi
      simp at hi
    subst this
    rw [hh] at hi
    cases hi
    exact ⟨_, eq_enc_of_one hh ho, hq'⟩

/-! ## Folds over the cells -/

/-- A left-to-right fold over the cells: the state after the first `k` cells. -/
def scan {X S : Type} (F : S → X → S) (s₀ : S) (xs : Fin (n + 2) → X) : ℕ → S
  | 0 => s₀
  | k + 1 => if h : k < n + 2 then F (scan F s₀ xs k) (xs ⟨k, h⟩) else scan F s₀ xs k

theorem scan_succ {X S : Type} (F : S → X → S) (s₀ : S) (xs : Fin (n + 2) → X) {k : ℕ}
    (h : k < n + 2) : scan F s₀ xs (k + 1) = F (scan F s₀ xs k) (xs ⟨k, h⟩) := by
  simp [scan, h]

/-- Counting cells with a property, up to `2`. -/
def cntStep {X : Type} (P : X → Bool) (s : Fin 3) (x : X) : Fin 3 :=
  if P x then (if s = 0 then 1 else 2) else s

/-- `min 2 (number of cells < k with P)`. -/
theorem scan_cnt {X : Type} (P : X → Bool) (xs : Fin (n + 2) → X) :
    ∀ k ≤ n + 2, ((scan (cntStep P) 0 xs k : Fin 3) : ℕ) =
      min 2 (Finset.univ.filter (fun i : Fin (n + 2) => (i : ℕ) < k ∧ P (xs i))).card := by
  intro k
  induction k with
  | zero => intro _; simp [scan]
  | succ k ih =>
    intro hk
    have hkm : k < n + 2 := by omega
    rw [scan_succ _ _ _ hkm]
    have hset : Finset.univ.filter (fun i : Fin (n + 2) => (i : ℕ) < k + 1 ∧ P (xs i)) =
        Finset.univ.filter (fun i : Fin (n + 2) => (i : ℕ) < k ∧ P (xs i)) ∪
          (if P (xs ⟨k, hkm⟩) then {⟨k, hkm⟩} else ∅) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with hp
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hpi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact Or.inl ⟨h, hpi⟩
          · exact Or.inr (Fin.ext h)
        · rintro (⟨hi, hpi⟩ | rfl)
          · exact ⟨by omega, hpi⟩
          · exact ⟨by simp, hp⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨hi, hpi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact ⟨h, hpi⟩
          · obtain rfl : i = ⟨k, hkm⟩ := Fin.ext h
            exact absurd hpi hp
        · rintro ⟨hi, hpi⟩; exact ⟨by omega, hpi⟩
    rw [hset]
    have ih := ih (by omega)
    split_ifs with hp
    · rw [Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_singleton_right]; simp)]
      simp only [Finset.card_singleton]
      simp only [cntStep, hp, ↓reduceIte]
      split_ifs with h0
      · have h0' : ((scan (cntStep P) 0 xs k : Fin 3) : ℕ) = 0 := by rw [h0]; rfl
        rw [h0'] at ih
        change 1 = _
        omega
      · have : ((scan (cntStep P) 0 xs k : Fin 3) : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
        change 2 = _
        omega
    · simp [cntStep, hp, ih]

/-- "Exactly one cell has `P`", read off the counter. -/
theorem cnt_one_iff {X : Type} (P : X → Bool) (xs : Fin (n + 2) → X) :
    scan (cntStep P) 0 xs (n + 2) = 1 ↔ ∃ h, P (xs h) ∧ ∀ i, i ≠ h → ¬ P (xs i) := by
  have := scan_cnt P xs (n + 2) le_rfl
  simp only [Fin.isLt, true_and] at this
  rw [Fin.ext_iff, this]
  constructor
  · intro h1
    have hc : (Finset.univ.filter (fun i : Fin (n + 2) => P (xs i))).card = 1 := by
      have : ((1 : Fin 3) : ℕ) = 1 := rfl
      omega
    obtain ⟨h, hh⟩ := Finset.card_eq_one.mp hc
    have hm : h ∈ Finset.univ.filter (fun i : Fin (n + 2) => P (xs i)) := by rw [hh]; simp
    refine ⟨h, (Finset.mem_filter.mp hm).2, fun i hi hp => hi ?_⟩
    have : i ∈ Finset.univ.filter (fun i : Fin (n + 2) => P (xs i)) := by simp [hp]
    rw [hh] at this
    simpa using this
  · rintro ⟨h, hp, hu⟩
    have : Finset.univ.filter (fun i : Fin (n + 2) => P (xs i)) = {h} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hi => by by_contra hne; exact hu i hne hi, fun hi => hi ▸ hp⟩
    rw [this]
    simp

/-- "Some cell has `P`". -/
def anyStep {X : Type} (P : X → Bool) (s : Bool) (x : X) : Bool := s || P x

theorem scan_any {X : Type} (P : X → Bool) (xs : Fin (n + 2) → X) :
    ∀ k ≤ n + 2, (scan (anyStep P) false xs k = true ↔
      ∃ i : Fin (n + 2), (i : ℕ) < k ∧ P (xs i) = true) := by
  intro k
  induction k with
  | zero => intro _; simp [scan]
  | succ k ih =>
    intro hk
    have hkm : k < n + 2 := by omega
    rw [scan_succ _ _ _ hkm, anyStep, Bool.or_eq_true, ih (by omega)]
    constructor
    · rintro (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, by omega, hp⟩
      · exact ⟨⟨k, hkm⟩, by simp, hp⟩
    · rintro ⟨i, hi, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact Or.inl ⟨i, h, hp⟩
      · obtain rfl : i = ⟨k, hkm⟩ := Fin.ext h
        exact Or.inr hp

/-- **Projecting a fold**: a component that only depends on itself is its own fold. -/
theorem scan_proj {X Y S S' : Type} (F : S → X → S) (F' : S' → Y → S') (π : S → S')
    (p : X → Y) (h : ∀ s x, π (F s x) = F' (π s) (p x)) (s₀ : S) (xs : Fin (n + 2) → X) :
    ∀ k, π (scan F s₀ xs k) = scan F' (π s₀) (fun i => p (xs i)) k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < n + 2
    · rw [scan_succ _ _ _ hk, scan_succ _ _ _ hk, h, ih]
    · simp only [scan, hk, dite_false]
      exact ih

/-! ## Checking a window condition in one pass

The window at cell `i` needs cell `i + 1`, which a left-to-right pass has not read yet.
So the fold checks the window of cell `i - 1` when it reads cell `i`, keeping the two
previous cells in its state, and `winOk` checks the last window at the end. -/

section Window

variable {A Bt : Type} (W : A → Option Bt → Bt → Option Bt → Bool)

/-- One step of the window check: state = (all windows so far fine, previous cell,
the `b`-part of the cell before it). -/
def winStep : Bool × Option (A × Bt) × Option Bt → A × Bt → Bool × Option (A × Bt) × Option Bt
  | (ok, none, p0), y => (ok, some y, p0)
  | (ok, some (a', b'), p0), (a, b) => (ok && W a' p0 b' (some b), some (a, b), some b')

/-- The final verdict: also check the window of the last cell. -/
def winOk : Bool × Option (A × Bt) × Option Bt → Bool
  | (ok, none, _) => ok
  | (ok, some (a', b'), p0) => ok && W a' p0 b' none

theorem scan_win (ys : Fin (n + 2) → A × Bt) :
    winOk W (scan (winStep W) (true, none, none) ys (n + 2)) = true ↔
      ∀ i, W (ys i).1 (prevB (fun j => (ys j).2) i) (ys i).2
        (nextB (fun j => (ys j).2) i) = true := by
  set b := fun j => (ys j).2 with hb
  have inv : ∀ k (hk : k < n + 2), ∃ ok, scan (winStep W) (true, none, none) ys (k + 1) =
      (ok, some (ys ⟨k, hk⟩), prevB b ⟨k, hk⟩) ∧
      (ok = true ↔ ∀ i : Fin (n + 2), (i : ℕ) < k →
        W (ys i).1 (prevB b i) (ys i).2 (nextB b i) = true) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨true, ?_, ?_⟩
      · rw [scan_succ _ _ _ hk]
        simp [scan, winStep, prevB]
      · simp
    | succ k ih =>
      intro hk
      obtain ⟨ok, hs, hok⟩ := ih (by omega)
      have hn : nextB b ⟨k, by omega⟩ = some (b ⟨k + 1, hk⟩) := by simp [nextB, hk]
      have hp : prevB b ⟨k + 1, hk⟩ = some (b ⟨k, by omega⟩) := by simp [prevB]
      refine ⟨ok && W (ys ⟨k, by omega⟩).1 (prevB b ⟨k, by omega⟩) (ys ⟨k, by omega⟩).2
        (some (b ⟨k + 1, hk⟩)), ?_, ?_⟩
      · rw [scan_succ _ _ _ hk, hs, hp]
        rfl
      · rw [Bool.and_eq_true, hok, ← hn]
        constructor
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact h1 i h
          · rw [show i = ⟨k, by omega⟩ from Fin.ext h]
            exact h2
        · intro h
          exact ⟨fun i hi => h i (by omega), h _ (by simp)⟩
  obtain ⟨ok, hs, hok⟩ := inv (n + 1) (by omega)
  have hn : nextB b ⟨n + 1, by omega⟩ = none := by simp [nextB]
  rw [hs]
  simp only [winOk, Bool.and_eq_true, hok]
  rw [← hn]
  constructor
  · rintro ⟨h1, h2⟩ i
    by_cases hi : (i : ℕ) < n + 1
    · exact h1 i hi
    · rw [show i = ⟨n + 1, by omega⟩ from Fin.ext (by simp; omega)]
      exact h2
  · intro h
    exact ⟨fun i _ => h i, h _⟩

end Window

/-! ## The edge and acceptance checkers -/

/-- Does this cell carry the head? -/
def isHead (d : Γ × Option σ) : Bool := d.2.isSome

open Classical in
/-- The window condition as a `Bool`. -/
noncomputable def evalB (ac : Γ × Option σ) (bp : Option (Γ × Option σ)) (bc : Γ × Option σ)
    (bn : Option (Γ × Option σ)) : Bool :=
  decide (EvalW M ac bp bc bn)

/-- State of the edge checker: two head counters and the window check. -/
abbrev EdSt (Γ σ : Type) : Type :=
  Fin 3 × Fin 3 × (Bool × Option ((Γ × Option σ) × (Γ × Option σ)) × Option (Γ × Option σ))

/-- One step of the edge checker, reading a cell of `a` and a cell of `b`. -/
noncomputable def edStep (s : EdSt Γ σ) (y : (Γ × Option σ) × (Γ × Option σ)) : EdSt Γ σ :=
  (cntStep isHead s.1 y.1, cntStep isHead s.2.1 y.2, winStep (evalB M) s.2.2 y)

/-- The edge checker's initial state. -/
def edInit : EdSt Γ σ := (0, 0, true, none, none)

/-- The edge checker's verdict. -/
noncomputable def edOk (s : EdSt Γ σ) : Bool :=
  decide (s.1 = 1) && decide (s.2.1 = 1) && winOk (evalB M) s.2.2

theorem one_iff (a : Fin (n + 2) → Γ × Option σ) :
    One a ↔ scan (cntStep isHead) 0 a (n + 2) = 1 := by
  rw [cnt_one_iff]
  constructor
  · rintro ⟨h, q, hh, ho⟩
    exact ⟨h, by simp [isHead, hh], fun i hi => by simp [isHead, ho i hi]⟩
  · rintro ⟨h, hh, ho⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hh
    exact ⟨h, q, hq, fun i hi => by simpa [isHead] using ho i hi⟩

/-- **The edge checker decides `EdgeT`.** -/
theorem scan_ed (a b : Fin (n + 2) → Γ × Option σ) :
    edOk M (scan (edStep M) edInit (fun i => (a i, b i)) (n + 2)) = true ↔ EdgeT M a b := by
  have h1 := scan_proj (edStep M) (cntStep isHead) (fun s => s.1) (fun y => y.1)
    (fun _ _ => rfl) edInit (fun i => (a i, b i)) (n + 2)
  have h2 := scan_proj (edStep M) (cntStep isHead) (fun s => s.2.1) (fun y => y.2)
    (fun _ _ => rfl) edInit (fun i => (a i, b i)) (n + 2)
  have h3 := scan_proj (edStep M) (winStep (evalB M)) (fun s => s.2.2) id
    (fun _ _ => rfl) edInit (fun i => (a i, b i)) (n + 2)
  simp only at h1 h2 h3
  rw [edge_iff, one_iff, one_iff, edOk, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, h1, h2, h3]
  simp only [edInit, id]
  rw [scan_win]
  simp only [evalB, decide_eq_true_eq]
  exact and_assoc

open Classical in
/-- Does this cell carry the head in an accepting state? -/
noncomputable def accB (d : Γ × Option σ) : Bool :=
  match d.2 with
  | some q => decide (q ∈ M.accept)
  | none => false

/-- One step of the acceptance checker. -/
noncomputable def acStep (s : Fin 3 × Bool) (d : Γ × Option σ) : Fin 3 × Bool :=
  (cntStep isHead s.1 d, anyStep (accB M) s.2 d)

/-- The acceptance checker's verdict. -/
def acOk (s : Fin 3 × Bool) : Bool := decide (s.1 = 1) && s.2

/-- **The acceptance checker decides `AccT`.** -/
theorem scan_ac (a : Fin (n + 2) → Γ × Option σ) :
    acOk (scan (acStep M) (0, false) a (n + 2)) = true ↔ AccT M a := by
  have h1 := scan_proj (acStep M) (cntStep isHead) (fun s => s.1) id
    (fun _ _ => rfl) (0, false) a (n + 2)
  have h2 := scan_proj (acStep M) (anyStep (accB M)) (fun s => s.2) id
    (fun _ _ => rfl) (0, false) a (n + 2)
  simp only [id] at h1 h2
  rw [acc_iff, one_iff, acOk, Bool.and_eq_true, decide_eq_true_eq, h1, h2,
    scan_any _ _ _ le_rfl]
  have : ∀ d : Γ × Option σ, accB M d = true ↔ ∃ q, d.2 = some q ∧ q ∈ M.accept := by
    intro d
    rcases d with ⟨g, _ | q⟩ <;> simp [accB]
  simp only [Fin.is_lt, true_and, this]

end Automata.LBA.Track
