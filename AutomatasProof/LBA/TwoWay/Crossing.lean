/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.TwoWay.ReadOnly
import Mathlib.Data.Set.Finite.List

/-!
# A3 and B3: crossing sequences (Hennie's theorem)

Cut the tape `⊢ u v ⊣` between `u` and `v`. Every time the head crosses this boundary, the
machine is in some state. The list of these states is the **crossing sequence** at the
boundary. An NLBA is **`k`-crossing-bounded** (`CrossBounded M k`) if every accepted word
`u ++ v` has an accepting run whose crossing sequence at the `u | v` boundary has length at
most `k`. Unlike the read-only machines of `ReadOnly.lean`, such a machine may **write**.

**Theorem (Hennie 1965; Trakhtenbrot).** A crossing-bounded NLBA with finitely many states
accepts a regular language (`cb_regular`). Every regular language has a deterministic
`1`-crossing-bounded LBA (`dfaLBA_cb`). So for crossing-bounded machines the LBA problem is
solved:

  `CBCSL α = CBDCSL α = regular languages` (`cbcsl_eq_cbdcsl`, `cbcsl_eq_regular`).

## The proof: cut and paste

* A run on `⊢ u v ⊣` splits into a **left run** (`LS`) on `⊢ u` and a **right run** (`RS`)
  on `v ⊣`. Each side records the same history of crossing states and, while the head is on
  the other side, simply waits. The two runs are free to guess the states in which the head
  comes back.
* **Projection** (`finv_step`): a real run projects to a left run and a right run with the
  same history.
* **Pasting** (`paste`): a left run and a right run with the same history, in complementary
  modes, glue back into a real run.
* So `u ++ v` is accepted iff some history `h` with `|h| ≤ k` is realizable on the left and on
  the right (`cb_split`). The left half is `summK u`, a set of short histories: finite data.
  Myhill–Nerode finishes the proof.

Tapes are functions `ℕ → Γ` here. Left positions are `0 … |u|`. Right position `k` means
`|u| + 1 + k`.
-/

namespace Automata.TwoWay

open Automata.LBA

variable {α Γ σ : Type} (M : NLBA α Γ σ)

/-! ## The machine with a tape over `ℕ` -/

/-- Configurations with an `ℕ`-indexed tape. -/
abbrev TC (Γ σ : Type) : Type := σ × ℕ × (ℕ → Γ)

/-- One step, with the tape over `ℕ`. -/
def TStep (w : List α) (a b : TC Γ σ) : Prop :=
  ∃ g' d, (b.1, g', d) ∈ M.step a.1 (a.2.2 a.2.1) ∧ b.2.1 = pmv (w.length + 1) a.2.1 d ∧
    b.2.2 = Function.update a.2.2 a.2.1 g'

/-- Runs of the `ℕ`-tape machine are runs of `M`. -/
theorem accepts_of_tsys (w : List α) {c : TC Γ σ}
    (h : Relation.ReflTransGen (TStep M w) (M.start, 0, cell M w) c)
    (hacc : c.1 ∈ M.accept) : w ∈ M.accepts := by
  have key : ∀ c, Relation.ReflTransGen (TStep M w) (M.start, 0, cell M w) c →
      ∃ h : c.2.1 < w.length + 2,
        Relation.ReflTransGen M.Next (M.init w) (c.1, ⟨c.2.1, h⟩, fun j => c.2.2 j) := by
    intro c hc
    induction hc with
    | refl =>
      refine ⟨by simp, ?_⟩
      have ht : (fun j : Fin (w.length + 2) => cell M w j) = M.initTape w :=
        funext fun j => (initTape_eq M w j).symm
      dsimp only
      rw [ht, show (⟨0, by omega⟩ : Fin (w.length + 2)) = 0 from Fin.ext (by simp)]
      exact .refl
    | @tail b c _ hn ih =>
      obtain ⟨h, hr⟩ := ih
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
  obtain ⟨_, hr⟩ := key c h
  exact ⟨_, hr, hacc⟩

/-! ## Runs with a crossing history -/

/-- The whole run, recording the state after every crossing of the `u | v` boundary. -/
abbrev FC (Γ σ : Type) : Type := σ × ℕ × (ℕ → Γ) × List σ

/-- One step of the whole run, with its crossing history. -/
def FStep (u v : List α) (a b : FC Γ σ) : Prop :=
  ∃ g' d, (b.1, g', d) ∈ M.step a.1 (a.2.2.1 a.2.1) ∧
    b.2.1 = pmv ((u ++ v).length + 1) a.2.1 d ∧
    b.2.2.1 = Function.update a.2.2.1 a.2.1 g' ∧
    b.2.2.2 = if (a.2.1 ≤ u.length ↔ b.2.1 ≤ u.length) then a.2.2.2 else a.2.2.2 ++ [b.1]

/-- **`k`-crossing-bounded**: every accepted `u ++ v` has an accepting run that crosses the
`u | v` boundary at most `k` times. -/
def CrossBounded (k : ℕ) : Prop :=
  ∀ u v : List α, u ++ v ∈ M.accepts →
    ∃ c, Relation.ReflTransGen (FStep M u v) (M.start, 0, cell M (u ++ v), []) c ∧
      c.1 ∈ M.accept ∧ c.2.2.2.length ≤ k

/-- Half-run configurations: the head on this side at `(q, i)` (`some`) or away (`none`), this
side's tape, and the crossing history. -/
abbrev LC (Γ σ : Type) : Type := Option (σ × ℕ) × (ℕ → Γ) × List σ

/-- **Left runs** on `⊢ u`. -/
inductive LS (u : List α) : LC Γ σ → LC Γ σ → Prop
  | inside {q i t h q' g' d} : i ≤ u.length → (q', g', d) ∈ M.step q (t i) →
      pmv (u.length + 1) i d ≤ u.length →
      LS u (some (q, i), t, h) (some (q', pmv (u.length + 1) i d), Function.update t i g', h)
  | exit {q t h q' g'} : (q', g', Dir.right) ∈ M.step q (t u.length) →
      LS u (some (q, u.length), t, h) (none, Function.update t u.length g', h ++ [q'])
  | enter {t h} (p : σ) : LS u (none, t, h) (some (p, u.length), t, h ++ [p])

/-- **Right runs** on `v ⊣`. -/
inductive RS (v : List α) : LC Γ σ → LC Γ σ → Prop
  | inside {q k t h q' g' d} : (q', g', d) ∈ M.step q (t k) → ¬ (k = 0 ∧ d = .left) →
      RS v (some (q, k), t, h) (some (q', pmv v.length k d), Function.update t k g', h)
  | exit {q t h p g'} : (p, g', Dir.left) ∈ M.step q (t 0) →
      RS v (some (q, 0), t, h) (none, Function.update t 0 g', h ++ [p])
  | enter {t h} (q : σ) : RS v (none, t, h) (some (q, 0), t, h ++ [q])

/-- The left run starts with the head at `⊢`. -/
def lstart (u : List α) : LC Γ σ := (some (M.start, 0), cell M u, [])

/-- The right run starts with the head away. -/
def rstart (v : List α) : LC Γ σ := (none, rcell M v, [])

/-- Short histories. -/
abbrev Hist (σ : Type) (k : ℕ) : Type := {h : List σ // h.length ≤ k}

instance [Finite σ] (k : ℕ) : Finite (Hist σ k) := (List.finite_length_le σ k).to_subtype

/-- **The summary of `⊢ u`**: the short histories the left part can realize, ending inside
in an accepting state (`true`) or away (`false`). -/
def summK (k : ℕ) (u : List α) : Set (Hist σ k × Bool) :=
  {x | ∃ c, Relation.ReflTransGen (LS M u) (lstart M u) c ∧ c.2.2 = x.1.val ∧
    (x.2 = true → ∃ q i, c.1 = some (q, i) ∧ q ∈ M.accept) ∧ (x.2 = false → c.1 = none)}

/-- **Acceptance from a summary and the right part.** -/
def AccK (k : ℕ) (s : Set (Hist σ k × Bool)) (v : List α) : Prop :=
  ∃ x ∈ s, ∃ c, Relation.ReflTransGen (RS M v) (rstart M v) c ∧ c.2.2 = x.1.val ∧
    (x.2 = true → c.1 = none) ∧ (x.2 = false → ∃ q j, c.1 = some (q, j) ∧ q ∈ M.accept)

/-! ## Pasting -/

/-- The whole tape from its two halves. -/
def merge (u : List α) (tl tr : ℕ → Γ) : ℕ → Γ :=
  fun i => if i ≤ u.length then tl i else tr (i - (u.length + 1))

section Merge

variable {u : List α} {tl tr : ℕ → Γ}

theorem merge_le {i : ℕ} (h : i ≤ u.length) : merge u tl tr i = tl i := by
  simp [merge, h]

theorem merge_gt (k : ℕ) : merge u tl tr (u.length + 1 + k) = tr k := by
  have h : ¬ u.length + 1 + k ≤ u.length := by omega
  simp only [merge, h, ↓reduceIte, Nat.add_sub_cancel_left]

theorem merge_upd_l {i : ℕ} (h : i ≤ u.length) (g : Γ) :
    merge u (Function.update tl i g) tr = Function.update (merge u tl tr) i g := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [merge, h]
  · rw [Function.update_of_ne hj]
    unfold merge
    split_ifs
    · rw [Function.update_of_ne hj]
    · rfl

theorem merge_upd_r (k : ℕ) (g : Γ) :
    merge u tl (Function.update tr k g) =
      Function.update (merge u tl tr) (u.length + 1 + k) g := by
  funext j
  by_cases hj : j = u.length + 1 + k
  · subst hj
    rw [merge_gt, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj]
    unfold merge
    split_ifs
    · rfl
    · rw [Function.update_of_ne (by omega)]

theorem merge_start (v : List α) : merge u (cell M u) (rcell M v) = cell M (u ++ v) := by
  funext i
  unfold merge
  split_ifs with h
  · exact (cell_left M v h).symm
  · conv_rhs => rw [show i = u.length + 1 + (i - (u.length + 1)) by omega]
    rw [cell_right]

end Merge

variable {M}

theorem rs_start {v : List α} {c : LC Γ σ} (hc : Relation.ReflTransGen (RS M v) (rstart M v) c)
    (h1 : c.1 = none) (h2 : c.2.2 = []) : c = rstart M v := by
  rcases Relation.ReflTransGen.cases_tail hc with h | ⟨b, -, hs⟩
  · exact h
  · cases hs <;> simp at h1 h2

/-- **Pasting.** A left run and a right run with the same history, in complementary modes,
glue into a run of the `ℕ`-tape machine. -/
theorem paste {u v : List α} {cl : LC Γ σ}
    (hl : Relation.ReflTransGen (LS M u) (lstart M u) cl) :
    ∀ cr : LC Γ σ, Relation.ReflTransGen (RS M v) (rstart M v) cr → cl.2.2 = cr.2.2 →
      (∀ q i, cl.1 = some (q, i) → cr.1 = none →
        Relation.ReflTransGen (TStep M (u ++ v)) (M.start, 0, cell M (u ++ v))
          (q, i, merge u cl.2.1 cr.2.1)) ∧
      (∀ q k, cl.1 = none → cr.1 = some (q, k) →
        Relation.ReflTransGen (TStep M (u ++ v)) (M.start, 0, cell M (u ++ v))
          (q, u.length + 1 + k, merge u cl.2.1 cr.2.1)) := by
  induction hl with
  | refl =>
    intro cr hcr hh
    refine ⟨fun q i he hn => ?_, fun q k he _ => (by cases he)⟩
    cases he
    have := rs_start hcr hn hh.symm
    subst this
    change Relation.ReflTransGen _ _ (M.start, 0, merge u (cell M u) (rcell M v))
    rw [merge_start]
  | @tail c₁ c₂ _ hs ih =>
    cases hs with
    | @inside q i t h q' g' d hi hst hle =>
      intro cr hcr hh
      refine ⟨fun q0 i0 he hn => ?_, fun _ _ he _ => (by cases he)⟩
      cases he
      have h0 := (ih cr hcr hh).1 q i rfl hn
      refine h0.tail ⟨g', d, ?_, ?_, ?_⟩
      · dsimp only
        rw [merge_le hi]
        exact hst
      · exact pmv_lim d (by omega) (by rw [List.length_append]; omega)
      · exact merge_upd_l hi g'
    | @exit q t h q' g' hst =>
      intro cr hcr hh
      refine ⟨fun _ _ he _ => (by cases he), fun q0 k0 _ hn => ?_⟩
      -- rewind the right run to the moment the head entered it
      have key : ∀ cr, Relation.ReflTransGen (RS M v) (rstart M v) cr →
          cr.2.2 = h ++ [q'] → ∀ q0 k0, cr.1 = some (q0, k0) →
          Relation.ReflTransGen (TStep M (u ++ v)) (M.start, 0, cell M (u ++ v))
            (q0, u.length + 1 + k0, merge u (Function.update t u.length g') cr.2.1) := by
        intro cr hcr
        induction hcr with
        | refl => intro hh; simp [rstart] at hh
        | @tail r₁ r₂ hr₁ hs' ih' =>
          cases hs' with
          | @inside q1 k1 t1 h1 q1' g1 d1 hst1 hn1 =>
            intro hh q0 k0 he
            cases he
            have h0 := ih' hh q1 k1 rfl
            refine h0.tail ⟨g1, d1, ?_, ?_, ?_⟩
            · dsimp only
              rw [merge_gt]
              exact hst1
            · dsimp only
              rw [List.length_append]
              cases d1 with
              | left =>
                have : k1 ≠ 0 := fun e => hn1 ⟨e, rfl⟩
                simp only [pmv]
                omega
              | stay => rfl
              | right =>
                simp only [pmv]
                omega
            · exact merge_upd_r k1 g1
          | exit _ => intro _ _ _ he; cases he
          | @enter t1 h1 q1 =>
            intro hh q0 k0 he
            cases he
            obtain ⟨rfl, hq⟩ := List.append_inj' hh rfl
            obtain rfl := List.singleton_inj.mp hq
            have h0 := (ih (none, t1, h1) hr₁ rfl).1 q u.length rfl rfl
            refine h0.tail ⟨g', .right, ?_, ?_, ?_⟩
            · dsimp only
              rw [merge_le le_rfl]
              exact hst
            · simp only [pmv, List.length_append]
              omega
            · exact merge_upd_l le_rfl g'
      exact key cr hcr hh.symm q0 k0 hn
    | @enter t h p =>
      intro cr hcr hh
      refine ⟨fun q0 i0 he hn => ?_, fun _ _ he _ => (by cases he)⟩
      cases he
      rcases Relation.ReflTransGen.cases_tail hcr with he | ⟨r, hr, hs'⟩
      · subst he
        simp [rstart] at hh
      · cases hs' with
        | inside _ _ => cases hn
        | enter _ => cases hn
        | @exit q1 t1 h1 p1 g1 hst1 =>
          obtain ⟨rfl, hq⟩ := List.append_inj' hh.symm rfl
          obtain rfl := List.singleton_inj.mp hq
          have h0 := (ih _ hr rfl).2 q1 0 rfl rfl
          refine h0.tail ⟨g1, .left, ?_, ?_, ?_⟩
          · dsimp only
            rw [merge_gt]
            exact hst1
          · simp only [pmv]
            omega
          · exact merge_upd_r 0 g1

/-! ## Projection -/

/-- The left part's view of a whole configuration. -/
def mL (u : List α) (c : FC Γ σ) : Option (σ × ℕ) :=
  if c.2.1 ≤ u.length then some (c.1, c.2.1) else none

/-- The right part's view of a whole configuration. -/
def mR (u : List α) (c : FC Γ σ) : Option (σ × ℕ) :=
  if c.2.1 ≤ u.length then none else some (c.1, c.2.1 - (u.length + 1))

/-- **Projection invariant**: the run projects to a left run and a right run with the same
history. -/
def FInv (M : NLBA α Γ σ) (u v : List α) (c : FC Γ σ) : Prop :=
  (∃ tl, (∀ j ≤ u.length, tl j = c.2.2.1 j) ∧
      Relation.ReflTransGen (LS M u) (lstart M u) (mL u c, tl, c.2.2.2)) ∧
    Relation.ReflTransGen (RS M v) (rstart M v)
      (mR u c, fun k => c.2.2.1 (u.length + 1 + k), c.2.2.2)

theorem finv_init (u v : List α) : FInv M u v (M.start, 0, cell M (u ++ v), []) := by
  refine ⟨⟨cell M u, fun j hj => (cell_left M v hj).symm, ?_⟩, ?_⟩
  · simp only [mL, Nat.zero_le, ↓reduceIte]
    exact .refl
  · simp only [mR, Nat.zero_le, ↓reduceIte]
    have : (fun k => cell M (u ++ v) (u.length + 1 + k)) = rcell M v :=
      funext fun k => cell_right M u v k
    rw [this]
    exact .refl

theorem finv_step {u v : List α} {a b : FC Γ σ} (hI : FInv M u v a)
    (hF : FStep M u v a b) : FInv M u v b := by
  obtain ⟨q, i, t, h⟩ := a
  obtain ⟨q', i', t', h'⟩ := b
  unfold FInv at hI ⊢
  obtain ⟨⟨tl, hag, hl⟩, hr⟩ := hI
  obtain ⟨g', d, hst, hp, ht, hh⟩ := hF
  dsimp only at hag hl hr hst hp ht hh ⊢
  subst ht
  rw [List.length_append] at hp
  by_cases hi : i ≤ u.length
  · by_cases hi' : i' ≤ u.length
    · -- a step inside the left part
      have hiff : (i ≤ u.length ↔ i' ≤ u.length) := ⟨fun _ => hi', fun _ => hi⟩
      simp only [hiff, iff_self, ↓reduceIte] at hh
      subst hh
      have hpe : i' = pmv (u.length + 1) i d := by
        rw [hp]
        exact pmv_lim d (by omega) (by omega)
      simp only [mL, mR, hi, hi', ↓reduceIte] at hl hr ⊢
      refine ⟨⟨Function.update tl i g', fun j hj => ?_, ?_⟩, ?_⟩
      · by_cases hji : j = i
        · subst hji
          simp
        · rw [Function.update_of_ne hji, Function.update_of_ne hji]
          exact hag j hj
      · rw [hpe]
        exact hl.tail (.inside hi (by rw [hag i hi]; exact hst) (by omega))
      · have : (fun k => Function.update t i g' (u.length + 1 + k)) =
            fun k => t (u.length + 1 + k) :=
          funext fun k => Function.update_of_ne (by omega) _ _
        rw [this]
        exact hr
    · -- crossing to the right
      have hiff : ¬ (i ≤ u.length ↔ i' ≤ u.length) := fun e => hi' (e.mp hi)
      simp only [hiff, ↓reduceIte] at hh
      subst hh
      cases d with
      | left => simp only [pmv] at hp; omega
      | stay => simp only [pmv] at hp; omega
      | right =>
        simp only [pmv] at hp
        have hiu : i = u.length := by omega
        have hiu' : i' = u.length + 1 := by omega
        subst hiu hiu'
        simp only [mL, mR, le_refl, ↓reduceIte, show ¬ u.length + 1 ≤ u.length by omega,
          Nat.sub_self] at hl hr ⊢
        refine ⟨⟨Function.update tl u.length g', fun j hj => ?_, ?_⟩, ?_⟩
        · by_cases hji : j = u.length
          · subst hji
            simp
          · rw [Function.update_of_ne hji, Function.update_of_ne hji]
            exact hag j hj
        · exact hl.tail (.exit (by rw [hag _ le_rfl]; exact hst))
        · have : (fun k => Function.update t u.length g' (u.length + 1 + k)) =
              fun k => t (u.length + 1 + k) :=
            funext fun k => Function.update_of_ne (by omega) _ _
          rw [this]
          exact hr.tail (.enter q')
  · have hk : i = u.length + 1 + (i - (u.length + 1)) := by omega
    by_cases hi' : i' ≤ u.length
    · -- crossing to the left
      have hiff : ¬ (i ≤ u.length ↔ i' ≤ u.length) := fun e => hi (e.mpr hi')
      simp only [hiff, ↓reduceIte] at hh
      subst hh
      cases d with
      | stay => simp only [pmv] at hp; omega
      | right => simp only [pmv] at hp; omega
      | left =>
        simp only [pmv] at hp
        have hiu : i = u.length + 1 := by omega
        have hiu' : i' = u.length := by omega
        subst hiu hiu'
        simp only [mL, mR, le_refl, ↓reduceIte, show ¬ u.length + 1 ≤ u.length by omega,
          Nat.sub_self] at hl hr ⊢
        refine ⟨⟨tl, fun j hj => ?_, hl.tail (.enter q')⟩, ?_⟩
        · rw [Function.update_of_ne (by omega)]
          exact hag j hj
        · have : (fun k => Function.update t (u.length + 1) g' (u.length + 1 + k)) =
              Function.update (fun k => t (u.length + 1 + k)) 0 g' := by
            funext k
            by_cases hk0 : k = 0
            · subst hk0
              simp
            · rw [Function.update_of_ne (by omega), Function.update_of_ne hk0]
          rw [this]
          exact hr.tail (.exit (by rw [Nat.add_zero]; exact hst))
    · -- a step inside the right part
      have hiff : (i ≤ u.length ↔ i' ≤ u.length) :=
        ⟨fun e => absurd e hi, fun e => absurd e hi'⟩
      simp only [hiff, iff_self, ↓reduceIte] at hh
      subst hh
      simp only [mL, mR, hi, hi', ↓reduceIte] at hl hr ⊢
      refine ⟨⟨tl, fun j hj => ?_, hl⟩, ?_⟩
      · rw [Function.update_of_ne (by omega)]
        exact hag j hj
      · have : (fun k => Function.update t i g' (u.length + 1 + k)) =
            Function.update (fun k => t (u.length + 1 + k)) (i - (u.length + 1)) g' := by
          funext k
          by_cases hk0 : k = i - (u.length + 1)
          · subst hk0
            rw [← hk]
            simp
          · rw [Function.update_of_ne (by omega), Function.update_of_ne hk0]
        rw [this]
        have hpos : i' - (u.length + 1) = pmv v.length (i - (u.length + 1)) d := by
          cases d <;> simp only [pmv] at hp ⊢ <;> omega
        rw [hpos]
        refine hr.tail (.inside ?_ ?_)
        · rw [← hk]
          exact hst
        · rintro ⟨h0, rfl⟩
          simp only [pmv] at hp
          omega

/-! ## The theorem -/

/-- **Acceptance depends only on the summary of the prefix.** -/
theorem cb_split {k : ℕ} (hk : CrossBounded M k) (u v : List α) :
    u ++ v ∈ M.accepts ↔ AccK M k (summK M k u) v := by
  constructor
  · intro hw
    obtain ⟨c, hc, hacc, hlen⟩ := hk u v hw
    have key : ∀ c, Relation.ReflTransGen (FStep M u v) (M.start, 0, cell M (u ++ v), []) c →
        FInv M u v c := by
      intro c hc
      induction hc with
      | refl => exact finv_init u v
      | tail _ hn ih => exact finv_step ih hn
    obtain ⟨⟨tl, -, hl⟩, hr⟩ := key c hc
    by_cases hi : c.2.1 ≤ u.length
    · simp only [mL, mR, hi, ↓reduceIte] at hl hr
      exact ⟨(⟨c.2.2.2, hlen⟩, true),
        ⟨_, hl, rfl, fun _ => ⟨c.1, c.2.1, rfl, hacc⟩, fun e => (by cases e)⟩,
        _, hr, rfl, fun _ => rfl, fun e => (by cases e)⟩
    · simp only [mL, mR, hi, ↓reduceIte] at hl hr
      exact ⟨(⟨c.2.2.2, hlen⟩, false),
        ⟨_, hl, rfl, fun e => (by cases e), fun _ => rfl⟩,
        _, hr, rfl, fun e => (by cases e), fun _ => ⟨c.1, _, rfl, hacc⟩⟩
  · rintro ⟨⟨⟨h, hh⟩, f⟩, ⟨cl, hl, hcl, hf1, hf0⟩, cr, hr, hcr, hg1, hg0⟩
    dsimp only at hcl hcr hf1 hf0 hg1 hg0
    cases f with
    | true =>
      obtain ⟨q, i, he, hacc⟩ := hf1 rfl
      exact accepts_of_tsys M _
        ((paste hl cr hr (hcl.trans hcr.symm)).1 q i he (hg1 rfl)) hacc
    | false =>
      obtain ⟨q, j, he, hacc⟩ := hg0 rfl
      exact accepts_of_tsys M _
        ((paste hl cr hr (hcl.trans hcr.symm)).2 q j (hf0 rfl) he) hacc

/-- **Hennie's theorem: a crossing-bounded NLBA with finitely many states accepts a regular
language.** -/
theorem cb_regular [Finite σ] {k : ℕ} (hk : CrossBounded M k) : IsDFALanguage M.accepts :=
  regular_of_finite_index (summK M k) fun u u' h v => by
    rw [cb_split hk, cb_split hk, h]

/-! ## The one-sweep DLBA crosses every boundary once -/

section Sweep

variable {τ : Type} (D : DFA α τ)

/-- The crossing history of the sweep after reaching position `j + 1`. -/
noncomputable def hcross (u w : List α) (j : ℕ) : List (Option τ × Bool) :=
  if j + 1 ≤ u.length then [] else [(some (D.evalFrom D.start (w.take u.length)), false)]

theorem sweep_run (u v : List α) :
    ∀ j ≤ (u ++ v).length,
      Relation.ReflTransGen (FStep (dfaLBA D).toNLBA u v)
        ((none, false), 0, cell (dfaLBA D).toNLBA (u ++ v), [])
        ((some (D.evalFrom D.start ((u ++ v).take j)), false), j + 1,
          cell (dfaLBA D).toNLBA (u ++ v), hcross D u (u ++ v) j)
  | 0, _ => by
    refine .single ⟨none, .right, ?_, ?_, ?_, ?_⟩
    · change (dfaLBA D).step (none, false) (cell (dfaLBA D).toNLBA (u ++ v) 0) =
        some ((some (D.evalFrom D.start ((u ++ v).take 0)), false), none, .right)
      rw [cell_zero, step_init, List.take_zero]
      rfl
    · simp only [pmv]
      omega
    · dsimp only
      rw [show (none : Option (τ → τ)) = cell (dfaLBA D).toNLBA (u ++ v) 0 from rfl,
        Function.update_eq_self]
    · dsimp only
      unfold hcross
      by_cases hu : 0 + 1 ≤ u.length
      · simp [hu]
      · have h0 : u.length = 0 := by omega
        simp [h0]
  | j + 1, hj => by
    refine (sweep_run u v j (by omega)).tail
      ⟨some fun s => D.step s (u ++ v)[j], .right, ?_, ?_, ?_, ?_⟩
    · change (dfaLBA D).step (some (D.evalFrom D.start ((u ++ v).take j)), false)
          (cell (dfaLBA D).toNLBA (u ++ v) (j + 1)) =
        some ((some (D.evalFrom D.start ((u ++ v).take (j + 1))), false),
          some fun s => D.step s (u ++ v)[j], .right)
      rw [cell_lt D (u ++ v) j (by omega), step_run, evalFrom_take_succ D _ _ j (by omega)]
    · simp only [pmv]
      omega
    · dsimp only
      rw [← cell_lt D (u ++ v) j (by omega), Function.update_eq_self]
    · dsimp only
      unfold hcross
      by_cases h1 : j + 1 + 1 ≤ u.length
      · simp [h1, show j + 1 ≤ u.length by omega]
      · by_cases h2 : j + 1 ≤ u.length
        · have : j + 1 = u.length := by omega
          simp [this]
        · simp [h1, h2]

/-- **The one-sweep DLBA of a DFA is `1`-crossing-bounded.** -/
theorem dfaLBA_cb : CrossBounded (dfaLBA D).toNLBA 1 := by
  intro u v hw
  have hw' : D.eval (u ++ v) ∈ D.accept := by
    have := (Set.ext_iff.mp (dfaLBA_accepts D) (u ++ v)).mp hw
    exact this
  have hr := sweep_run D u v (u ++ v).length le_rfl
  rw [List.take_length] at hr
  refine ⟨((some (D.eval (u ++ v)), true), (u ++ v).length + 1,
      cell (dfaLBA D).toNLBA (u ++ v), hcross D u (u ++ v) (u ++ v).length),
    hr.tail ⟨none, .stay, ?_, rfl, ?_, ?_⟩, rfl, ?_⟩
  · change (dfaLBA D).step (some (D.eval (u ++ v)), false)
        (cell (dfaLBA D).toNLBA (u ++ v) ((u ++ v).length + 1)) =
      some ((some (D.eval (u ++ v)), true), none, .stay)
    rw [cell_end, step_end_acc D _ hw']
  · dsimp only
    rw [show (none : Option (τ → τ)) = cell (dfaLBA D).toNLBA (u ++ v) ((u ++ v).length + 1)
      from (cell_end D _).symm, Function.update_eq_self]
  · simp
  · dsimp only
    unfold hcross
    split_ifs <;> simp

end Sweep

/-! ## The classes -/

/-- Languages of crossing-bounded NLBAs. -/
def CBCSL (α : Type) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA α Γ σ) (k : ℕ),
    CrossBounded M k ∧ M.accepts = L}

/-- Languages of crossing-bounded DLBAs. -/
def CBDCSL (α : Type) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : DLBA α Γ σ) (k : ℕ),
    CrossBounded M.toNLBA k ∧ M.accepts = L}

theorem cbcsl_regular {L : Set (List α)} (h : L ∈ CBCSL α) : IsDFALanguage L := by
  obtain ⟨Γ, σ, _, _, M, k, hk, rfl⟩ := h
  exact cb_regular hk

theorem regular_cbdcsl {L : Set (List α)} (h : IsDFALanguage L) : L ∈ CBDCSL α := by
  obtain ⟨τ, _, D, rfl⟩ := h
  exact ⟨_, _, Fintype.ofFinite _, Fintype.ofFinite _, dfaLBA D, 1, dfaLBA_cb D,
    dfaLBA_accepts D⟩

theorem cbdcsl_subset_cbcsl : CBDCSL α ⊆ CBCSL α := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, k, hk, h⟩
  exact ⟨Γ, σ, hΓ, hσ, M.toNLBA, k, hk, h⟩

/-- **The LBA problem for crossing-bounded machines: determinism = nondeterminism.** -/
theorem cbcsl_eq_cbdcsl : CBCSL α = CBDCSL α :=
  Set.Subset.antisymm (fun _ h => regular_cbdcsl (cbcsl_regular h)) cbdcsl_subset_cbcsl

/-- **… and both are exactly the regular languages.** -/
theorem cbcsl_eq_regular : CBCSL α = {L | IsDFALanguage L} :=
  Set.Subset.antisymm (fun _ h => cbcsl_regular h)
    (fun _ h => cbdcsl_subset_cbcsl (regular_cbdcsl h))

/-- Crossing-bounded nondeterministic LBAs stay inside `DCSL`. -/
theorem cbcsl_subset_dcsl : CBCSL α ⊆ DCSL α := by
  intro L h
  rw [cbcsl_eq_cbdcsl] at h
  obtain ⟨Γ, σ, hΓ, hσ, M, -, -, h⟩ := h
  exact ⟨Γ, σ, hΓ, hσ, M, h⟩

end Automata.TwoWay
