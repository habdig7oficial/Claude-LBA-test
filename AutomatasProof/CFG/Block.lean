/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Basic

/-!
# M1 (part 1): walks on frozen blocks and their summaries

A deterministic two-way machine (`δ`, accepting states `acc`) walking on a read-only block `w`
of cells. Positions: cells `1 … |w|`; `0` and `|w| + 1` are the two exits. The walk stops in
accepting states. Its **outcomes** (`Out`) are: leaving to the left (`L q`), leaving to the
right (`R q`), or reaching an accepting state (`A`).

The **summary** `sm w` records the outcomes when entering from either side. Summaries form a
finite type, and the key fact (`cong`) is that the summary of `u ++ v`, and the outcomes of
walks started at the boundary of `u ++ v`, depend only on `sm u` and `sm v`. The proof
(`alt_B`, `alt_C`) describes a walk on `u ++ v` as alternating walks on `u` and `v` (`Alt`).
This is Shepherdson's argument, used here for the frozen blocks of two-limited automata.

Consequently any word with the right summary can stand for a block (`rep`), and walks and
concatenations can be computed from summaries alone (`wk_sm`, `cat_sm`).
-/

namespace Automata.CFG.Block

open Relation Automata.LBA

variable {σ Γ : Type} (δ : σ → Γ → Option (σ × Γ × Dir)) (acc : Set σ)

/-- The position after a move. -/
def dmv (i : ℕ) : Dir → ℕ
  | .left => i - 1
  | .stay => i
  | .right => i + 1

/-- **One step of the walk** on the block `w`, from a cell, in a non-accepting state. -/
def WStep (w : List Γ) (a b : σ × ℕ) : Prop :=
  1 ≤ a.2 ∧ a.1 ∉ acc ∧
    ∃ c g d, w[a.2 - 1]? = some c ∧ δ a.1 c = some (b.1, g, d) ∧ b.2 = dmv a.2 d

/-- Outcomes of a walk. -/
inductive Ev (σ : Type)
  | L (q : σ)
  | R (q : σ)
  | A

/-- The outcome predicate. -/
def OutP (w : List Γ) (c : σ × ℕ) : Ev σ → Prop
  | .L q => q ∉ acc ∧ ReflTransGen (WStep δ acc w) c (q, 0)
  | .R q => q ∉ acc ∧ ReflTransGen (WStep δ acc w) c (q, w.length + 1)
  | .A => ∃ c', ReflTransGen (WStep δ acc w) c c' ∧ c'.1 ∈ acc

/-- **The outcomes of the walk** on `w` from `c`. -/
def Out (w : List Γ) (c : σ × ℕ) : Set (Ev σ) := {o | OutP δ acc w c o}

/-- Summaries: the outcomes when entering from the left (`false`) or the right (`true`). -/
abbrev Sm (σ : Type) : Type := Bool × σ → Set (Ev σ)

/-- **The summary of a block.** -/
def sm (w : List Γ) : Sm σ := fun x => Out δ acc w (x.2, if x.1 then w.length else 1)

/-- Nodes of the alternation: an outcome of a walk on the left part or on the right part. -/
inductive Node (σ : Type)
  | B (x : Ev σ)
  | C (x : Ev σ)

/-- **Alternation of walks** on `u` (summary `sU`) and `v` (summary `sV`): from a node, the
final outcome on `u ++ v`. -/
inductive Alt (sU sV : Sm σ) : Node σ → Ev σ → Prop
  | bL (q : σ) : Alt sU sV (.B (.L q)) (.L q)
  | bA : Alt sU sV (.B .A) .A
  | cR (q : σ) : Alt sU sV (.C (.R q)) (.R q)
  | cA : Alt sU sV (.C .A) .A
  | bR (q : σ) (x : Ev σ) (o : Ev σ) : x ∈ sV (false, q) → Alt sU sV (.C x) o →
      Alt sU sV (.B (.R q)) o
  | cL (q : σ) (x : Ev σ) (o : Ev σ) : x ∈ sU (true, q) → Alt sU sV (.B x) o →
      Alt sU sV (.C (.L q)) o

variable {δ acc}

theorem alt_BA {sU sV : Sm σ} {o : Ev σ} (h : Alt sU sV (.B .A) o) : o = .A := by
  cases h; rfl

theorem alt_CA {sU sV : Sm σ} {o : Ev σ} (h : Alt sU sV (.C .A) o) : o = .A := by
  cases h; rfl

/-- From an accepting state the walk does not move. -/
theorem rtg_acc {w : List Γ} {q : σ} {i : ℕ} (hq : q ∈ acc) {c : σ × ℕ}
    (h : ReflTransGen (WStep δ acc w) (q, i) c) : c = (q, i) := by
  rcases h.cases_head with h | ⟨_, hs, -⟩
  · exact h.symm
  · exact absurd hq hs.2.1

theorem out_acc {w : List Γ} {q : σ} {i : ℕ} (hq : q ∈ acc) {x : Ev σ}
    (hx : x ∈ Out δ acc w (q, i)) : x = .A := by
  cases x with
  | L q' =>
    obtain ⟨hq', h⟩ := hx
    cases rtg_acc hq h; exact absurd hq hq'
  | R q' =>
    obtain ⟨hq', h⟩ := hx
    cases rtg_acc hq h; exact absurd hq hq'
  | A => rfl

/-! ## Lifting walks on the parts to walks on `u ++ v` -/

theorem step_B {u : List Γ} (v : List Γ) {a b : σ × ℕ} (h : WStep δ acc u a b) :
    WStep δ acc (u ++ v) a b := by
  obtain ⟨h1, h2, c, g, d, hc, hs, hb⟩ := h
  have hlt : a.2 - 1 < u.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hc
    simp at hc
  exact ⟨h1, h2, c, g, d, by rw [List.getElem?_append_left hlt]; exact hc, hs, hb⟩

theorem step_C (u : List Γ) {v : List Γ} {q q' : σ} {j j' : ℕ}
    (h : WStep δ acc v (q, j) (q', j')) :
    WStep δ acc (u ++ v) (q, u.length + j) (q', u.length + j') := by
  obtain ⟨h1, h2, c, g, d, hc, hs, hb⟩ := h
  refine ⟨by simp only; omega, h2, c, g, d, ?_, hs, ?_⟩
  · simp only at hc ⊢
    rw [List.getElem?_append_right (by omega), show u.length + j - 1 - u.length = j - 1 by omega]
    exact hc
  · simp only at hb ⊢
    cases d <;> simp only [dmv] at hb ⊢ <;> omega

theorem rtg_B {u : List Γ} (v : List Γ) {a b : σ × ℕ}
    (h : ReflTransGen (WStep δ acc u) a b) : ReflTransGen (WStep δ acc (u ++ v)) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (step_B v hs)

theorem rtg_C (u : List Γ) {v : List Γ} {q q' : σ} {j j' : ℕ}
    (h : ReflTransGen (WStep δ acc v) (q, j) (q', j')) :
    ReflTransGen (WStep δ acc (u ++ v)) (q, u.length + j) (q', u.length + j') := by
  generalize ha : ((q, j) : σ × ℕ) = a at h
  generalize hb : ((q', j') : σ × ℕ) = b at h
  induction h generalizing q' j' with
  | refl => cases ha; cases hb; exact .refl
  | @tail x y _ hs ih =>
    subst hb
    exact (ih rfl).tail (step_C u hs)

/-- Splitting a step on `u ++ v` that starts in `u`. -/
theorem inv_B {u v : List Γ} {a b : σ × ℕ} (h : WStep δ acc (u ++ v) a b) (ha : a.2 ≤ u.length) :
    WStep δ acc u a b := by
  obtain ⟨h1, h2, c, g, d, hc, hs, hb⟩ := h
  exact ⟨h1, h2, c, g, d, by rw [List.getElem?_append_left (by omega)] at hc; exact hc, hs, hb⟩

/-- Splitting a step on `u ++ v` that starts in `v`. -/
theorem inv_C {u v : List Γ} {a b : σ × ℕ} (h : WStep δ acc (u ++ v) a b)
    (ha : u.length < a.2) :
    WStep δ acc v (a.1, a.2 - u.length) (b.1, b.2 - u.length) ∧ u.length ≤ b.2 := by
  obtain ⟨h1, h2, c, g, d, hc, hs, hb⟩ := h
  rw [List.getElem?_append_right (by omega)] at hc
  refine ⟨⟨by simp only; omega, h2, c, g, d, ?_, hs, ?_⟩, ?_⟩
  · simp only
    rw [show a.2 - u.length - 1 = a.2 - 1 - u.length by omega]
    exact hc
  · simp only
    cases d <;> simp only [dmv] at hb ⊢ <;> omega
  · cases d <;> simp only [dmv] at hb <;> omega

/-! ## Alternations are walks -/

variable (δ acc) in
/-- The configuration of `u ++ v` that a node stands for is reachable from `c`. -/
def Reach (u v : List Γ) (c : σ × ℕ) : Node σ → Prop
  | .B (.L q) => q ∉ acc ∧ ReflTransGen (WStep δ acc (u ++ v)) c (q, 0)
  | .B (.R q) => q ∉ acc ∧ ReflTransGen (WStep δ acc (u ++ v)) c (q, u.length + 1)
  | .C (.L q) => q ∉ acc ∧ ReflTransGen (WStep δ acc (u ++ v)) c (q, u.length)
  | .C (.R q) => q ∉ acc ∧
      ReflTransGen (WStep δ acc (u ++ v)) c (q, u.length + (v.length + 1))
  | .B .A => ∃ c', ReflTransGen (WStep δ acc (u ++ v)) c c' ∧ c'.1 ∈ acc
  | .C .A => ∃ c', ReflTransGen (WStep δ acc (u ++ v)) c c' ∧ c'.1 ∈ acc

theorem reach_B {u v : List Γ} {c d : σ × ℕ} (hcd : ReflTransGen (WStep δ acc (u ++ v)) c d)
    {x : Ev σ} (hx : x ∈ Out δ acc u d) : Reach δ acc u v c (.B x) := by
  cases x with
  | L q => exact ⟨hx.1, hcd.trans (rtg_B v hx.2)⟩
  | R q => exact ⟨hx.1, hcd.trans (rtg_B v hx.2)⟩
  | A =>
    obtain ⟨c', h, hc'⟩ := hx
    exact ⟨c', hcd.trans (rtg_B v h), hc'⟩

theorem reach_C {u v : List Γ} {c : σ × ℕ} {q : σ} {j : ℕ}
    (hcd : ReflTransGen (WStep δ acc (u ++ v)) c (q, u.length + j))
    {x : Ev σ} (hx : x ∈ Out δ acc v (q, j)) : Reach δ acc u v c (.C x) := by
  cases x with
  | L q' => exact ⟨hx.1, by simpa using hcd.trans (rtg_C u hx.2)⟩
  | R q' => exact ⟨hx.1, hcd.trans (rtg_C u hx.2)⟩
  | A =>
    obtain ⟨c', h, hc'⟩ := hx
    exact ⟨(c'.1, u.length + c'.2), hcd.trans (rtg_C u h), hc'⟩

theorem alt_sound {u v : List Γ} {n : Node σ} {o : Ev σ} (h : Alt (sm δ acc u) (sm δ acc v) n o) :
    ∀ {c}, Reach δ acc u v c n → o ∈ Out δ acc (u ++ v) c := by
  induction h with
  | bL q => intro c hc; exact hc
  | bA => intro c hc; exact hc
  | cR q =>
    intro c hc
    refine ⟨hc.1, ?_⟩
    rw [List.length_append, Nat.add_assoc]
    exact hc.2
  | cA => intro c hc; exact hc
  | bR q x o hx _ ih =>
    intro c hc
    exact ih (reach_C (j := 1) hc.2 hx)
  | cL q x o hx _ ih =>
    intro c hc
    exact ih (reach_B hc.2 hx)

/-! ## Walks are alternations -/

section Inv

variable (u v : List Γ) (T : Set (Ev σ))

variable (δ acc) in
/-- Every outcome of `u` from `e` leads only to targets. -/
def LinkB (e : σ × ℕ) : Prop :=
  ∀ x ∈ Out δ acc u e, ∀ o, Alt (sm δ acc u) (sm δ acc v) (.B x) o → o ∈ T

variable (δ acc) in
/-- Every outcome of `v` from `e` leads only to targets. -/
def LinkC (e : σ × ℕ) : Prop :=
  ∀ y ∈ Out δ acc v e, ∀ o, Alt (sm δ acc u) (sm δ acc v) (.C y) o → o ∈ T

variable (δ acc) in
/-- The invariant of a walk on `u ++ v`. -/
def WInv (c : σ × ℕ) : Prop :=
  (c.2 ≤ u.length ∧ ∃ e, ReflTransGen (WStep δ acc u) e c ∧ LinkB δ acc u v T e) ∨
    (u.length < c.2 ∧ ∃ e, ReflTransGen (WStep δ acc v) e (c.1, c.2 - u.length) ∧
      LinkC δ acc u v T e)

variable {u v T}

theorem cross_R {e : σ × ℕ} {q : σ} (h : ReflTransGen (WStep δ acc u) e (q, u.length + 1))
    (hl : LinkB δ acc u v T e) : LinkC δ acc u v T (q, 1) := by
  intro y hy o ho
  by_cases hq : q ∈ acc
  · cases out_acc hq hy
    cases alt_CA ho
    exact hl .A ⟨_, h, hq⟩ .A .bA
  · exact hl (.R q) ⟨hq, h⟩ o (.bR q y o hy ho)

theorem cross_L {e : σ × ℕ} {q : σ} (h : ReflTransGen (WStep δ acc v) e (q, 0))
    (hl : LinkC δ acc u v T e) : LinkB δ acc u v T (q, u.length) := by
  intro x hx o ho
  by_cases hq : q ∈ acc
  · cases out_acc hq hx
    cases alt_BA ho
    exact hl .A ⟨_, h, hq⟩ .A .cA
  · exact hl (.L q) ⟨hq, h⟩ o (.cL q x o hx ho)

theorem winv_step {c c' : σ × ℕ} (hi : WInv δ acc u v T c) (hs : WStep δ acc (u ++ v) c c') :
    WInv δ acc u v T c' := by
  rcases hi with ⟨hc, e, he, hl⟩ | ⟨hc, e, he, hl⟩
  · have hu := inv_B hs hc
    by_cases hc' : c'.2 ≤ u.length
    · exact Or.inl ⟨hc', e, he.tail hu, hl⟩
    · have : c'.2 = u.length + 1 := by
        obtain ⟨-, -, _, _, d, -, -, hb⟩ := hu
        cases d <;> simp only [dmv] at hb <;> omega
      obtain ⟨q', j'⟩ := c'
      simp only at this
      subst this
      refine Or.inr ⟨by simp only; omega, (q', 1), ?_, cross_R (he.tail hu) hl⟩
      simp only [Nat.add_sub_cancel_left]
      exact .refl
  · obtain ⟨hv, hle⟩ := inv_C hs hc
    by_cases hc' : u.length < c'.2
    · exact Or.inr ⟨hc', e, he.tail hv, hl⟩
    · obtain ⟨q', j'⟩ := c'
      simp only at hc' hle hv
      have : j' = u.length := by omega
      subst this
      simp only [Nat.sub_self] at hv
      exact Or.inl ⟨le_refl _, (q', u.length), .refl, cross_L (he.tail hv) hl⟩

theorem winv_rtg {c c' : σ × ℕ} (hi : WInv δ acc u v T c)
    (h : ReflTransGen (WStep δ acc (u ++ v)) c c') : WInv δ acc u v T c' := by
  induction h with
  | refl => exact hi
  | tail _ hs ih => exact winv_step ih hs

theorem winv_out {c : σ × ℕ} (hi : WInv δ acc u v T c) : Out δ acc (u ++ v) c ⊆ T := by
  intro o ho
  cases o with
  | L q =>
    obtain ⟨hq, h⟩ := ho
    rcases winv_rtg hi h with ⟨-, e, he, hl⟩ | ⟨h0, -⟩
    · exact hl (.L q) ⟨hq, he⟩ _ (.bL q)
    · simp at h0
  | R q =>
    obtain ⟨hq, h⟩ := ho
    rcases winv_rtg hi h with ⟨h0, -⟩ | ⟨-, e, he, hl⟩
    · simp only [List.length_append] at h0; omega
    · refine hl (.R q) ⟨hq, ?_⟩ _ (.cR q)
      simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using he
  | A =>
    obtain ⟨c', h, hc'⟩ := ho
    rcases winv_rtg hi h with ⟨-, e, he, hl⟩ | ⟨-, e, he, hl⟩
    · exact hl .A ⟨c', he, hc'⟩ _ .bA
    · exact hl .A ⟨_, he, hc'⟩ _ .cA

end Inv

/-- **A walk on `u ++ v` started in `u`** (or at its right exit). -/
theorem alt_B {u v : List Γ} {q : σ} {i : ℕ} (hi : i ≤ u.length + 1) :
    Out δ acc (u ++ v) (q, i) =
      {o | ∃ x ∈ Out δ acc u (q, i), Alt (sm δ acc u) (sm δ acc v) (.B x) o} := by
  ext o
  constructor
  · intro ho
    refine winv_out ?_ ho
    rcases Nat.lt_or_ge u.length i with h | h
    · have hi' : i = u.length + 1 := by omega
      subst hi'
      refine Or.inr ⟨h, (q, 1), by simpa using ReflTransGen.refl, ?_⟩
      exact cross_R .refl fun x hx o ho => ⟨x, hx, ho⟩
    · exact Or.inl ⟨h, (q, i), .refl, fun x hx o ho => ⟨x, hx, ho⟩⟩
  · rintro ⟨x, hx, ho⟩
    exact alt_sound ho (reach_B .refl hx)

/-- **A walk on `u ++ v` started in `v`** (or at its left exit). -/
theorem alt_C {u v : List Γ} {q : σ} {j : ℕ} (hj : j ≤ v.length + 1) :
    Out δ acc (u ++ v) (q, u.length + j) =
      {o | ∃ y ∈ Out δ acc v (q, j), Alt (sm δ acc u) (sm δ acc v) (.C y) o} := by
  ext o
  constructor
  · intro ho
    refine winv_out ?_ ho
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      refine Or.inl ⟨by simp, (q, u.length), by simpa using ReflTransGen.refl, ?_⟩
      exact cross_L .refl fun y hy o ho => ⟨y, hy, ho⟩
    · refine Or.inr ⟨by simp only; omega, (q, j), by simpa using ReflTransGen.refl, ?_⟩
      exact fun y hy o ho => ⟨y, hy, ho⟩
  · rintro ⟨y, hy, ho⟩
    exact alt_sound ho (reach_C .refl hy)

/-! ## Summaries determine everything -/

/-- **Shepherdson's congruence.** -/
theorem cong {u u' v v' : List Γ} (hu : sm δ acc u = sm δ acc u') (hv : sm δ acc v = sm δ acc v') :
    sm δ acc (u ++ v) = sm δ acc (u' ++ v') ∧ ∀ q : σ, ∀ j ≤ 1,
      Out δ acc (u ++ v) (q, u.length + j) = Out δ acc (u' ++ v') (q, u'.length + j) := by
  have eB : ∀ {u v : List Γ} (q : σ), Out δ acc (u ++ v) (q, 1) =
      {o | ∃ x ∈ sm δ acc u (false, q), Alt (sm δ acc u) (sm δ acc v) (.B x) o} :=
    fun q => alt_B (by omega)
  have eC : ∀ {u v : List Γ} (q : σ), Out δ acc (u ++ v) (q, (u ++ v).length) =
      {o | ∃ y ∈ sm δ acc v (true, q), Alt (sm δ acc u) (sm δ acc v) (.C y) o} := by
    intro u v q
    rw [List.length_append]
    exact alt_C (by omega)
  refine ⟨?_, fun q j hj => ?_⟩
  · funext ⟨b, q⟩
    cases b
    · change Out δ acc (u ++ v) (q, 1) = Out δ acc (u' ++ v') (q, 1)
      rw [eB, eB, hu, hv]
    · change Out δ acc (u ++ v) (q, (u ++ v).length) = Out δ acc (u' ++ v') (q, (u' ++ v').length)
      rw [eC, eC, hu, hv]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [Nat.add_zero, Nat.add_zero, alt_B (by omega), alt_B (by omega)]
      change {o | ∃ x ∈ sm δ acc u (true, q), _} = {o | ∃ x ∈ sm δ acc u' (true, q), _}
      rw [hu, hv]
    · rw [alt_C (by omega), alt_C (by omega)]
      change {o | ∃ y ∈ sm δ acc v (false, q), _} = {o | ∃ y ∈ sm δ acc v' (false, q), _}
      rw [hu, hv]

variable (δ acc)

open Classical in
/-- A word with a given summary. -/
noncomputable def rep (s : Sm σ) : List Γ :=
  if h : ∃ w : List Γ, sm δ acc w = s then h.choose else []

/-- The summary of a concatenation, from the summaries. -/
noncomputable def cat (s t : Sm σ) : Sm σ := sm δ acc (rep δ acc s ++ rep δ acc t)

/-- The outcomes of a walk started at the boundary (`j = 0`: on the last cell of the left
part; `j = 1`: on the first cell of the right part), from the summaries. -/
noncomputable def wk (s t : Sm σ) (j : ℕ) (q : σ) : Set (Ev σ) :=
  Out δ acc (rep δ acc s ++ rep δ acc t) (q, (rep δ acc s).length + j)

variable {δ acc}

theorem sm_rep (w : List Γ) : sm δ acc (rep δ acc (sm δ acc w)) = sm δ acc w := by
  have h : ∃ w' : List Γ, sm δ acc w' = sm δ acc w := ⟨w, rfl⟩
  rw [rep, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

theorem cat_sm (u v : List Γ) : cat δ acc (sm δ acc u) (sm δ acc v) = sm δ acc (u ++ v) :=
  (cong (sm_rep u) (sm_rep v)).1

theorem wk_sm (u v : List Γ) {j : ℕ} (hj : j ≤ 1) (q : σ) :
    wk δ acc (sm δ acc u) (sm δ acc v) j q = Out δ acc (u ++ v) (q, u.length + j) :=
  (cong (sm_rep u) (sm_rep v)).2 q j hj

end Automata.CFG.Block
