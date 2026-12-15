/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Example

/-!
# The DLBA for `aⁿbⁿcⁿ` is correct

`AutomatasProof/LBA/Example.lean` built the machine `abcM` and ran it on a few words. Here
we prove that it accepts **exactly** `Labc = {aⁿbⁿcⁿ | n ≥ 0}` (`abcM_accepts`), so this
classic non-context-free language is deterministic context-sensitive (`labc_dcsl`).

* **Soundness** (`Inv`, `inv_step`): an invariant holds along every run.
  - The form check (`ra`, `rb`, `rc`): the input read so far is sorted, `a ≤ b ≤ c`.
  - After the check the input is `aᵖ b^q cʳ`, and the tape is `Tab p q r i i i`: the first
    `i` cells of each of the three regions are crossed off.
  - In the middle of a round the head has passed only cells that cannot stop it.
  - When the machine accepts, every cell is crossed off. That forces `i = p = q = r`.
* **Completeness** (`phase1`, `round`, `final`): for `aⁿbⁿcⁿ` the accepting run is built
  explicitly, step by step.
-/

namespace Automata.LBA

/-! ## Moving the head, and runs of a DLBA -/

theorem mvR {m : ℕ} (i : Fin (m + 1)) (h : (i : ℕ) + 1 < m + 1) :
    ((move i .right : Fin (m + 1)) : ℕ) = i + 1 := by
  simp only [move, h, ↓reduceDIte]

theorem mvL {m : ℕ} (i : Fin (m + 1)) : ((move i .left : Fin (m + 1)) : ℕ) = i - 1 := rfl

theorem mvR' {m : ℕ} (i j : Fin (m + 1)) (h : (j : ℕ) = i + 1) : move i .right = j :=
  Fin.ext (by rw [mvR _ (by have := j.isLt; omega)]; exact h.symm)

theorem mvL' {m : ℕ} (i j : Fin (m + 1)) (h : (j : ℕ) + 1 = i) : move i .left = j :=
  Fin.ext (by rw [mvL]; omega)

namespace DLBA

variable {α Γ σ : Type} (M : DLBA α Γ σ)

/-- A step that writes back the symbol it reads. -/
theorem step_same {n : ℕ} {q q' : σ} {h h' : Fin (n + 2)} {T : Fin (n + 2) → Γ} {d : Dir}
    (hs : M.step q (T h) = some (q', T h, d)) (hh : move h d = h') :
    M.toNLBA.Next (q, h, T) (q', h', T) := by
  subst hh
  refine ⟨q', T h, d, hs, ?_⟩
  rw [Function.update_eq_self]

/-- A step that writes `g'`. -/
theorem step_to {n : ℕ} {q q' : σ} {h h' : Fin (n + 2)} {T T' : Fin (n + 2) → Γ} {g' : Γ}
    {d : Dir} (hs : M.step q (T h) = some (q', g', d)) (hh : move h d = h')
    (hT : Function.update T h g' = T') : M.toNLBA.Next (q, h, T) (q', h', T') := by
  subst hh hT
  exact ⟨q', g', d, hs, rfl⟩

/-- **Scanning right** over cells that do not stop the machine. -/
theorem scan_right {n : ℕ} (q : σ) (T : Fin (n + 2) → Γ) :
    ∀ (m : ℕ) (i j : Fin (n + 2)), (j : ℕ) = i + m →
      (∀ k : Fin (n + 2), (i : ℕ) ≤ k → (k : ℕ) < j →
        M.step q (T k) = some (q, T k, .right)) →
      Relation.ReflTransGen M.toNLBA.Next (q, i, T) (q, j, T)
  | 0, i, j, hj, _ => by
    have : i = j := Fin.ext (by omega)
    subst this
    exact .refl
  | m + 1, i, j, hj, H => by
    have hj' : (j : ℕ) - 1 < n + 2 := by omega
    refine (scan_right q T m i ⟨j - 1, hj'⟩ (by simp only; omega)
      (fun k h1 h2 => H k h1 (by simp only at h2; omega))).tail ?_
    exact M.step_same (H _ (by simp only; omega) (by simp only; omega))
      (mvR' _ _ (by simp only; omega))

/-- **Scanning left** over cells that do not stop the machine. -/
theorem scan_left {n : ℕ} (q : σ) (T : Fin (n + 2) → Γ) :
    ∀ (m : ℕ) (i j : Fin (n + 2)), (i : ℕ) = j + m →
      (∀ k : Fin (n + 2), (j : ℕ) < k → (k : ℕ) ≤ i →
        M.step q (T k) = some (q, T k, .left)) →
      Relation.ReflTransGen M.toNLBA.Next (q, i, T) (q, j, T)
  | 0, i, j, hi, _ => by
    have : i = j := Fin.ext (by omega)
    subst this
    exact .refl
  | m + 1, i, j, hi, H => by
    refine Relation.ReflTransGen.head
      (M.step_same (h' := ⟨i - 1, by omega⟩) (H i (by omega) le_rfl)
        (mvL' _ _ (by simp only; omega)))
      (scan_left q T m ⟨i - 1, by omega⟩ j (by simp only; omega)
        (fun k h1 h2 => H k h1 (by simp only at h2; omega)))

end DLBA

namespace ABC

open St
open Tape (x lm rm)

/-- Arithmetic on cells given by their coordinates. -/
macro "vo" : tactic => `(tactic| first | omega | (simp only [Fin.val_mk] at * <;> omega))

/-! ## The language -/

/-- `aᵖ b^q cʳ`. -/
def abc (p q r : ℕ) : List Letter :=
  List.replicate p .a ++ List.replicate q .b ++ List.replicate r .c

/-- **The language `{aⁿbⁿcⁿ | n ≥ 0}`.** -/
def Labc : Set (List Letter) := {w | ∃ n, w = abc n n n}

theorem abc_length (p q r : ℕ) : (abc p q r).length = p + q + r := by
  simp [abc, Nat.add_assoc]

theorem abc_get (p q r j : ℕ) (hj : j < (abc p q r).length) :
    (abc p q r)[j] = if j < p then .a else if j < p + q then .b else .c := by
  simp only [abc, List.getElem_append, List.length_append, List.length_replicate,
    List.getElem_replicate]
  split_ifs <;> first | rfl | omega

/-- The order `a < b < c` (and `3` for every other symbol). -/
def ordT : Tape → ℕ
  | .a => 0
  | .b => 1
  | .c => 2
  | _ => 3

/-- **A sorted word has the form `aᵖ b^q cʳ`.** -/
theorem sorted_abc : ∀ w : List Letter,
    (∀ j k (_ : j < k) (hk : k < w.length), ordT (embed w[j]) ≤ ordT (embed w[k])) →
    ∃ p q r, w = abc p q r
  | [], _ => ⟨0, 0, 0, rfl⟩
  | l :: w, H => by
    obtain ⟨p, q, r, hw⟩ := sorted_abc w (fun j k hj hk => by
      have := H (j + 1) (k + 1) (by omega) (by simp; omega)
      simpa using this)
    have hd : ∀ k (hk : k < w.length), ordT (embed l) ≤ ordT (embed w[k]) := fun k hk => by
      have := H 0 (k + 1) (by omega) (by simp; omega)
      simpa using this
    subst hw
    have hl := abc_length p q r
    cases l with
    | a => exact ⟨p + 1, q, r, by simp [abc, List.replicate_succ]⟩
    | b =>
      have hp : p = 0 := by
        by_contra hp
        have := hd 0 (by omega)
        rw [abc_get] at this
        split_ifs at this <;> first | omega | exact absurd this (by decide)
      subst hp
      exact ⟨0, q + 1, r, by simp [abc, List.replicate_succ]⟩
    | c =>
      have hpq : p + q = 0 := by
        by_contra hpq
        have := hd 0 (by omega)
        rw [abc_get] at this
        split_ifs at this <;> first | omega | exact absurd this (by decide)
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      exact ⟨0, 0, r + 1, by simp [abc, List.replicate_succ]⟩

/-! ## The tapes -/

/-- The initial tape. -/
abbrev T0 (w : List Letter) : Fin (w.length + 2) → Tape := abcM.toNLBA.initTape w

theorem t0_val (w : List Letter) (k : Fin (w.length + 2)) :
    T0 w k = if (k : ℕ) = 0 then lm else
      if h : (k : ℕ) - 1 < w.length then embed w[(k : ℕ) - 1] else rm := rfl

theorem embed_ne (l : Letter) : embed l ≠ lm ∧ embed l ≠ rm ∧ ordT (embed l) ≤ 2 := by
  cases l <;> decide

theorem t0_rm (w : List Letter) (k : Fin (w.length + 2)) :
    T0 w k = rm ↔ (k : ℕ) = w.length + 1 := by
  have := k.isLt
  rw [t0_val]
  split_ifs with h0 h1
  · simp only [false_iff]; omega
  · simp only [(embed_ne _).2.1, false_iff]; omega
  · simp only [true_iff]; omega

theorem t0_lm (w : List Letter) (k : Fin (w.length + 2)) : T0 w k = lm ↔ (k : ℕ) = 0 := by
  rw [t0_val]
  split_ifs with h0 h1
  · simp only [h0]
  · simp only [(embed_ne _).1, false_iff]; omega
  · simp only [false_iff]; omega

theorem t0_get (w : List Letter) (j : ℕ) (hj : j < w.length) :
    T0 w ⟨j + 1, by omega⟩ = embed w[j] := by
  rw [t0_val]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hj, ↓reduceDIte]

/-- **The tape during the crossing rounds**: the input is `aᵖ b^q cʳ`, and the first
`ia`, `ib`, `ic` cells of the three regions are crossed off. -/
def Tab (N p q r ia ib ic : ℕ) (k : Fin (N + 2)) : Tape :=
  if (k : ℕ) = 0 then lm
  else if (k : ℕ) ≤ p then (if (k : ℕ) ≤ ia then x else .a)
  else if (k : ℕ) ≤ p + q then (if (k : ℕ) ≤ p + ib then x else .b)
  else if (k : ℕ) ≤ p + q + r then (if (k : ℕ) ≤ p + q + ic then x else .c)
  else rm

/-- The tape for input `aⁿbⁿcⁿ`. -/
abbrev TT (n ia ib ic : ℕ) : Fin ((abc n n n).length + 2) → Tape :=
  Tab (abc n n n).length n n n ia ib ic

/-- Evaluate `Tab` at a cell given by its coordinates, and close the goal. -/
macro "tab" : tactic =>
  `(tactic| (simp only [TT, Tab, Fin.val_mk] at *; (try split_ifs) <;>
    first | rfl | contradiction | omega))

section TabLemmas

variable {N p q r ia ib ic : ℕ} {k : Fin (N + 2)}

theorem tab_a : Tab N p q r ia ib ic k = .a ↔ ia < (k : ℕ) ∧ (k : ℕ) ≤ p := by
  unfold Tab
  split_ifs <;> simp only [false_iff, true_iff] <;> omega

theorem tab_b : Tab N p q r ia ib ic k = .b ↔ p + ib < (k : ℕ) ∧ (k : ℕ) ≤ p + q := by
  unfold Tab
  split_ifs <;> simp only [false_iff, true_iff] <;> omega

theorem tab_c :
    Tab N p q r ia ib ic k = .c ↔ p + q + ic < (k : ℕ) ∧ (k : ℕ) ≤ p + q + r := by
  unfold Tab
  split_ifs <;> simp only [false_iff, true_iff] <;> omega

theorem tab_rm : Tab N p q r ia ib ic k = rm ↔ p + q + r < (k : ℕ) := by
  unfold Tab
  split_ifs <;> simp only [false_iff, true_iff] <;> omega

theorem tab_lm : Tab N p q r ia ib ic k = lm ↔ (k : ℕ) = 0 := by
  unfold Tab
  split_ifs <;> simp only [false_iff, true_iff] <;> omega

end TabLemmas

theorem tab_upd {N p q r ia ib ic ia' ib' ic' : ℕ} (h : Fin (N + 2))
    (H : ∀ k : Fin (N + 2), (k : ℕ) ≠ h →
      Tab N p q r ia ib ic k = Tab N p q r ia' ib' ic' k)
    (Hh : Tab N p q r ia' ib' ic' h = x) :
    Function.update (Tab N p q r ia ib ic) h x = Tab N p q r ia' ib' ic' := by
  funext k
  by_cases hk : k = h
  · subst hk; simp [Hh]
  · rw [Function.update_of_ne hk, H k (fun e => hk (Fin.ext e))]

/-- Crossing off the next `a`. -/
theorem upd_a {N p q r ia ib ic : ℕ} (h : Fin (N + 2)) (hh : (h : ℕ) = ia + 1) (hp : ia < p) :
    Function.update (Tab N p q r ia ib ic) h x = Tab N p q r (ia + 1) ib ic :=
  tab_upd h (fun k hk => by unfold Tab; split_ifs <;> first | rfl | omega)
    (by unfold Tab; split_ifs <;> first | rfl | omega)

/-- Crossing off the next `b`. -/
theorem upd_b {N p q r ia ib ic : ℕ} (h : Fin (N + 2)) (hh : (h : ℕ) = p + ib + 1)
    (hq : ib < q) :
    Function.update (Tab N p q r ia ib ic) h x = Tab N p q r ia (ib + 1) ic :=
  tab_upd h (fun k hk => by unfold Tab; split_ifs <;> first | rfl | omega)
    (by unfold Tab; split_ifs <;> first | rfl | omega)

/-- Crossing off the next `c`. -/
theorem upd_c {N p q r ia ib ic : ℕ} (h : Fin (N + 2)) (hh : (h : ℕ) = p + q + ic + 1)
    (hr : ic < r) :
    Function.update (Tab N p q r ia ib ic) h x = Tab N p q r ia ib (ic + 1) :=
  tab_upd h (fun k hk => by unfold Tab; split_ifs <;> first | rfl | omega)
    (by unfold Tab; split_ifs <;> first | rfl | omega)

/-- After the form check, the tape is `Tab` with nothing crossed off. -/
theorem init_tab (p q r : ℕ) : T0 (abc p q r) = Tab _ p q r 0 0 0 := by
  funext k
  have hl := abc_length p q r
  have hk := k.isLt
  rw [t0_val]
  unfold Tab
  by_cases h0 : (k : ℕ) = 0
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : (k : ℕ) - 1 < (abc p q r).length
    · simp only [h0, h1, ↓reduceIte, ↓reduceDIte, abc_get]
      split_ifs <;> first | rfl | omega
    · simp only [h0, h1, ↓reduceIte, ↓reduceDIte]
      split_ifs <;> first | rfl | omega

theorem upd_self {N : ℕ} {T : Fin (N + 2) → Tape} {h : Fin (N + 2)} {s : Tape}
    (hT : T h = s) : Function.update T h s = T := by
  rw [← hT, Function.update_eq_self]

/-- Moving right past one more cell with property `P`. -/
theorem ext_pref {N : ℕ} {T : Fin (N + 2) → Tape} {h : Fin (N + 2)} {P : Tape → Prop}
    (H : ∀ k : Fin (N + 2), 1 ≤ (k : ℕ) → (k : ℕ) < h → P (T k)) (hP : P (T h))
    (hlt : (h : ℕ) + 1 < N + 2) :
    ∀ k : Fin (N + 2), 1 ≤ (k : ℕ) → (k : ℕ) < ((move h .right : Fin (N + 2)) : ℕ) →
      P (T k) := by
  intro k h1 h2
  rw [mvR _ hlt] at h2
  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
  · exact H k h1 h3
  · rw [show k = h from Fin.ext h3]; exact hP

/-! ## Soundness: the invariant -/

/-- The invariant of the form check: the input is sorted below the head, with every letter
at most `r`. -/
def P1 (w : List Letter) (T : Fin (w.length + 2) → Tape) (h r : ℕ) : Prop :=
  T = T0 w ∧
    (∀ j k : Fin (w.length + 2), 1 ≤ (j : ℕ) → (j : ℕ) < k → (k : ℕ) < h →
      ordT (T j) ≤ ordT (T k)) ∧
    ∀ k : Fin (w.length + 2), 1 ≤ (k : ℕ) → (k : ℕ) < h → ordT (T k) ≤ r

/-- **The invariant of `abcM`'s runs.** -/
def Inv (w : List Letter) : St → Fin (w.length + 2) → (Fin (w.length + 2) → Tape) → Prop
  | ra, h, T => P1 w T h 0
  | rb, h, T => P1 w T h 1
  | rc, h, T => P1 w T h 2
  | back, _, T => T = T0 w ∧ ∃ p q r, w = abc p q r
  | s0, h, T => ∃ p q r i, w = abc p q r ∧ i ≤ p ∧ i ≤ q ∧ i ≤ r ∧
      T = Tab _ p q r i i i ∧ 1 ≤ (h : ℕ) ∧
      ∀ k : Fin (w.length + 2), 1 ≤ (k : ℕ) → (k : ℕ) < h → T k = x
  | s1, h, T => ∃ p q r i, w = abc p q r ∧ i < p ∧ i ≤ q ∧ i ≤ r ∧
      T = Tab _ p q r (i + 1) i i ∧ 1 ≤ (h : ℕ) ∧
      ∀ k : Fin (w.length + 2), 1 ≤ (k : ℕ) → (k : ℕ) < h → T k ≠ .b
  | s2, h, T => ∃ p q r i, w = abc p q r ∧ i < p ∧ i < q ∧ i ≤ r ∧
      T = Tab _ p q r (i + 1) (i + 1) i ∧ 1 ≤ (h : ℕ) ∧
      ∀ k : Fin (w.length + 2), 1 ≤ (k : ℕ) → (k : ℕ) < h → T k ≠ .c
  | s3, _, T => ∃ p q r i, w = abc p q r ∧ i ≤ p ∧ i ≤ q ∧ i ≤ r ∧
      T = Tab _ p q r i i i
  | acc, _, _ => w ∈ Labc

theorem p1_letter {w : List Letter} {T : Fin (w.length + 2) → Tape} {h : Fin (w.length + 2)}
    {r : ℕ} {s : Tape} (H : P1 w T h r) (hT : T h = s) (hr : r ≤ ordT s) (hs : ordT s ≤ 2) :
    P1 w (Function.update T h s) ((move h .right : Fin (w.length + 2)) : ℕ) (ordT s) := by
  obtain ⟨h0, hsort, hb⟩ := H
  have hne : (h : ℕ) ≠ w.length + 1 := by
    intro e
    have : T h = rm := by rw [h0]; exact (t0_rm w h).mpr e
    rw [this] at hT
    subst hT
    exact absurd hs (by decide)
  have := h.isLt
  rw [upd_self hT, mvR _ (by omega)]
  refine ⟨h0, fun j k h1 h2 h3 => ?_, fun k h1 h2 => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h4 | h4
    · exact hsort j k h1 h2 h4
    · rw [show k = h from Fin.ext h4, hT]; exact (hb j h1 (by omega)).trans hr
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h4 | h4
    · exact (hb k h1 h4).trans hr
    · rw [show k = h from Fin.ext h4, hT]

theorem p1_lm {w : List Letter} {T : Fin (w.length + 2) → Tape} {h : Fin (w.length + 2)}
    {r : ℕ} (H : P1 w T h r) (hT : T h = lm) :
    P1 w (Function.update T h lm) ((move h .right : Fin (w.length + 2)) : ℕ) r := by
  obtain ⟨h0, -, -⟩ := H
  have hh : (h : ℕ) = 0 := by rw [← t0_lm, ← h0]; exact hT
  rw [upd_self hT, mvR _ (by omega)]
  exact ⟨h0, fun j k h1 h2 h3 => by omega, fun k h1 h2 => by omega⟩

theorem p1_rm {w : List Letter} {T : Fin (w.length + 2) → Tape} {h : Fin (w.length + 2)}
    {r : ℕ} (H : P1 w T h r) (hT : T h = rm) :
    Function.update T h rm = T0 w ∧ ∃ p q r, w = abc p q r := by
  obtain ⟨h0, hsort, -⟩ := H
  have hh : (h : ℕ) = w.length + 1 := by rw [← t0_rm, ← h0]; exact hT
  refine ⟨by rw [upd_self hT]; exact h0, sorted_abc w fun j k hjk hk => ?_⟩
  have := hsort ⟨j + 1, by omega⟩ ⟨k + 1, by omega⟩ (by vo) (by vo) (by vo)
  rwa [h0, t0_get, t0_get] at this

theorem inv_init (w : List Letter) : Inv w ra 0 (T0 w) :=
  ⟨rfl, fun j k _ _ h3 => by simp at h3, fun k _ h2 => by simp at h2⟩

/-- **Every step preserves the invariant.** -/
theorem inv_step {w : List Letter} {q q' : St} {h h' : Fin (w.length + 2)}
    {T T' : Fin (w.length + 2) → Tape} (hi : Inv w q h T)
    (hn : abcM.toNLBA.Next (q, h, T) (q', h', T')) : Inv w q' h' T' := by
  obtain ⟨q'', g', d, hs, he⟩ := hn
  change step q (T h) = some (q'', g', d) at hs
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hlt := h.isLt
  generalize hT : T h = s at hs
  cases q with
  | ra =>
    have H : P1 w T h 0 := hi
    cases s <;> cases hs
    · exact p1_letter H hT le_rfl (by decide)
    · exact p1_letter H hT (by decide) (by decide)
    · exact p1_letter H hT (by decide) (by decide)
    · exact p1_lm H hT
    · exact p1_rm H hT
  | rb =>
    have H : P1 w T h 1 := hi
    cases s <;> cases hs
    · exact p1_letter H hT le_rfl (by decide)
    · exact p1_letter H hT (by decide) (by decide)
    · exact p1_rm H hT
  | rc =>
    have H : P1 w T h 2 := hi
    cases s <;> cases hs
    · exact p1_letter H hT le_rfl (by decide)
    · exact p1_rm H hT
  | back =>
    obtain ⟨hT0, p, q, r, hw⟩ := hi
    cases s <;> cases hs
    all_goals try exact ⟨by rw [upd_self hT]; exact hT0, p, q, r, hw⟩
    -- `⊢`: start the first round
    subst hw
    have hh : (h : ℕ) = 0 := by rw [← t0_lm, ← hT0]; exact hT
    have hm : ((move h .right : Fin _) : ℕ) = 1 := by rw [mvR _ (by omega)]; omega
    refine ⟨p, q, r, 0, rfl, by omega, by omega, by omega, ?_, by omega, fun k h1 h2 => ?_⟩
    · rw [upd_self hT, hT0, init_tab]
    · omega
  | s0 =>
    obtain ⟨p, q, r, i, rfl, hip, hiq, hir, rfl, h1, hx⟩ := hi
    have hl := abc_length p q r
    cases s <;> cases hs
    · -- an `a`: cross it off
      rw [tab_a] at hT
      have hhi : (h : ℕ) = i + 1 := by
        by_contra hne
        have h2 := hx ⟨i + 1, by omega⟩ (by vo) (by vo)
        have h3 : Tab (abc p q r).length p q r i i i ⟨i + 1, by omega⟩ = .a := by
          rw [tab_a]; constructor <;> vo
        rw [h2] at h3
        cases h3
      have hu := upd_a (p := p) (q := q) (r := r) (ia := i) (ib := i) (ic := i) h hhi (by omega)
      have hm : ((move h .right : Fin _) : ℕ) = i + 2 := by rw [mvR _ (by omega)]; omega
      refine ⟨p, q, r, i, rfl, by omega, hiq, hir, hu, by omega, fun k h1 h2 => ?_⟩
      rw [hu, Ne, tab_b]
      omega
    · -- a crossed cell: keep going
      have hne : ¬ p + q + r < (h : ℕ) := fun hc => by
        rw [tab_rm.mpr hc] at hT; cases hT
      rw [upd_self hT]
      exact ⟨p, q, r, i, rfl, hip, hiq, hir, rfl, by rw [mvR _ (by omega)]; omega,
        ext_pref (P := fun s => s = x) hx hT (by omega)⟩
    · -- `⊣`: everything is crossed off, so all counts agree
      have hh : p + q + r < (h : ℕ) := tab_rm.mp hT
      have ep : i = p := by
        by_contra hne
        have h2 := hx ⟨i + 1, by omega⟩ (by vo) (by vo)
        have h3 : Tab (abc p q r).length p q r i i i ⟨i + 1, by omega⟩ = .a := by
          rw [tab_a]; constructor <;> vo
        rw [h2] at h3
        cases h3
      have eq : i = q := by
        by_contra hne
        have h2 := hx ⟨p + i + 1, by omega⟩ (by vo) (by vo)
        have h3 : Tab (abc p q r).length p q r i i i ⟨p + i + 1, by omega⟩ = .b := by
          rw [tab_b]; constructor <;> vo
        rw [h2] at h3
        cases h3
      have er : i = r := by
        by_contra hne
        have h2 := hx ⟨p + q + i + 1, by omega⟩ (by vo) (by vo)
        have h3 : Tab (abc p q r).length p q r i i i ⟨p + q + i + 1, by omega⟩ = .c := by
          rw [tab_c]; constructor <;> vo
        rw [h2] at h3
        cases h3
      subst ep eq er
      exact ⟨i, rfl⟩
  | s1 =>
    obtain ⟨p, q, r, i, rfl, hip, hiq, hir, rfl, h1, hb⟩ := hi
    have hl := abc_length p q r
    cases s <;> cases hs
    · -- an `a`: keep going
      have := tab_a.mp hT
      rw [upd_self hT]
      exact ⟨p, q, r, i, rfl, hip, hiq, hir, rfl, by rw [mvR _ (by omega)]; omega,
        ext_pref (P := fun s => s ≠ .b) hb (by rw [hT]; decide) (by omega)⟩
    · -- the first `b`: cross it off
      rw [tab_b] at hT
      have hhb : (h : ℕ) = p + i + 1 := by
        by_contra hne
        have h2 := hb ⟨p + i + 1, by omega⟩ (by vo) (by vo)
        exact h2 ((by rw [tab_b]; constructor <;> vo))
      have hu := upd_b (p := p) (q := q) (r := r) (ia := i + 1) (ib := i) (ic := i) h hhb (by omega)
      have hm : ((move h .right : Fin _) : ℕ) = p + i + 2 := by rw [mvR _ (by omega)]; omega
      refine ⟨p, q, r, i, rfl, hip, by omega, hir, hu, by omega, fun k h1 h2 => ?_⟩
      rw [hu, Ne, tab_c]
      omega
    · -- a crossed cell: keep going
      have hne : ¬ p + q + r < (h : ℕ) := fun hc => by
        rw [tab_rm.mpr hc] at hT; cases hT
      rw [upd_self hT]
      exact ⟨p, q, r, i, rfl, hip, hiq, hir, rfl, by rw [mvR _ (by omega)]; omega,
        ext_pref (P := fun s => s ≠ .b) hb (by rw [hT]; decide) (by omega)⟩
  | s2 =>
    obtain ⟨p, q, r, i, rfl, hip, hiq, hir, rfl, h1, hc⟩ := hi
    have hl := abc_length p q r
    cases s <;> cases hs
    · -- a `b`: keep going
      have := tab_b.mp hT
      rw [upd_self hT]
      exact ⟨p, q, r, i, rfl, hip, hiq, hir, rfl, by rw [mvR _ (by omega)]; omega,
        ext_pref (P := fun s => s ≠ .c) hc (by rw [hT]; decide) (by omega)⟩
    · -- the first `c`: cross it off
      rw [tab_c] at hT
      have hhc : (h : ℕ) = p + q + i + 1 := by
        by_contra hne
        have h2 := hc ⟨p + q + i + 1, by omega⟩ (by vo) (by vo)
        exact h2 ((by rw [tab_c]; constructor <;> vo))
      have hu :=
        upd_c (p := p) (q := q) (r := r) (ia := i + 1) (ib := i + 1) (ic := i) h hhc (by omega)
      exact ⟨p, q, r, i + 1, rfl, by omega, by omega, by omega, hu⟩
    · -- a crossed cell: keep going
      have hne : ¬ p + q + r < (h : ℕ) := fun hc => by
        rw [tab_rm.mpr hc] at hT; cases hT
      rw [upd_self hT]
      exact ⟨p, q, r, i, rfl, hip, hiq, hir, rfl, by rw [mvR _ (by omega)]; omega,
        ext_pref (P := fun s => s ≠ .c) hc (by rw [hT]; decide) (by omega)⟩
  | s3 =>
    obtain ⟨p, q, r, i, rfl, hip, hiq, hir, rfl⟩ := hi
    have hl := abc_length p q r
    cases s <;> cases hs
    all_goals try exact ⟨p, q, r, i, rfl, hip, hiq, hir, upd_self hT⟩
    -- `⊢`: start the next round
    have hh : (h : ℕ) = 0 := tab_lm.mp hT
    have hm : ((move h .right : Fin _) : ℕ) = 1 := by rw [mvR _ (by omega)]; omega
    exact ⟨p, q, r, i, rfl, hip, hiq, hir, upd_self hT, by omega, fun k h1 h2 => by omega⟩
  | acc => cases s <;> cases hs

theorem inv_reach {w : List Letter} {c : Config Tape St w.length}
    (hr : Relation.ReflTransGen abcM.toNLBA.Next (abcM.toNLBA.init w) c) :
    Inv w c.1 c.2.1 c.2.2 := by
  induction hr with
  | refl => exact inv_init w
  | tail _ hn ih => exact inv_step ih hn

/-- **Soundness**: `abcM` accepts only words `aⁿbⁿcⁿ`. -/
theorem sound {w : List Letter} (h : w ∈ abcM.accepts) : w ∈ Labc := by
  obtain ⟨c, hr, hc⟩ := h
  have hi := inv_reach hr
  obtain ⟨q, h, T⟩ := c
  have : q = acc := hc
  subst this
  exact hi

/-! ## Completeness: the accepting run on `aⁿbⁿcⁿ` -/

theorem init_eq (n : ℕ) :
    abcM.toNLBA.init (abc n n n) = (ra, ⟨0, by omega⟩, TT n 0 0 0) := by
  rw [NLBA.init, show abcM.toNLBA.initTape (abc n n n) = TT n 0 0 0 from init_tab n n n]
  rfl

/-- The form check, then back to `⊢`. -/
theorem phase1 (n : ℕ) (hn : 1 ≤ n) :
    Relation.ReflTransGen abcM.toNLBA.Next
      (ra, (⟨0, by omega⟩ : Fin ((abc n n n).length + 2)), TT n 0 0 0)
      (s0, ⟨1, by omega⟩, TT n 0 0 0) := by
  have hl := abc_length n n n
  have c1 : abcM.toNLBA.Next (ra, ⟨0, by omega⟩, TT n 0 0 0)
      (ra, ⟨1, by omega⟩, TT n 0 0 0) := abcM.step_same (by tab) (mvR' _ _ rfl)
  have c2 := abcM.scan_right ra (TT n 0 0 0) n ⟨1, by omega⟩ ⟨n + 1, by omega⟩ (by vo)
    (fun k _ _ => by tab)
  have c3 : abcM.toNLBA.Next (ra, ⟨n + 1, by omega⟩, TT n 0 0 0)
      (rb, ⟨n + 2, by omega⟩, TT n 0 0 0) := abcM.step_same (by tab) (mvR' _ _ rfl)
  have c4 := abcM.scan_right rb (TT n 0 0 0) (n - 1) ⟨n + 2, by omega⟩
    ⟨n + n + 1, by omega⟩ (by vo) (fun k _ _ => by tab)
  have c5 : abcM.toNLBA.Next (rb, ⟨n + n + 1, by omega⟩, TT n 0 0 0)
      (rc, ⟨n + n + 2, by omega⟩, TT n 0 0 0) := abcM.step_same (by tab) (mvR' _ _ rfl)
  have c6 := abcM.scan_right rc (TT n 0 0 0) (n - 1) ⟨n + n + 2, by omega⟩
    ⟨n + n + n + 1, by omega⟩ (by vo) (fun k _ _ => by tab)
  have c7 : abcM.toNLBA.Next (rc, ⟨n + n + n + 1, by omega⟩, TT n 0 0 0)
      (back, ⟨n + n + n, by omega⟩, TT n 0 0 0) := abcM.step_same (by tab) (mvL' _ _ rfl)
  have c8 := abcM.scan_left back (TT n 0 0 0) (n + n + n) ⟨n + n + n, by omega⟩
    ⟨0, by omega⟩ (by vo) (fun k _ _ => by tab)
  have c9 : abcM.toNLBA.Next (back, ⟨0, by omega⟩, TT n 0 0 0)
      (s0, ⟨1, by omega⟩, TT n 0 0 0) := abcM.step_same (by tab) (mvR' _ _ rfl)
  exact ((((((Relation.ReflTransGen.single c1).trans c2).tail c3).trans c4).tail c5).trans
    c6 |>.tail c7 |>.trans c8 |>.tail c9)

/-- **One round**: cross off one `a`, one `b` and one `c`, then go back to `⊢`. -/
theorem round (n i : ℕ) (hi : i < n) :
    Relation.ReflTransGen abcM.toNLBA.Next
      (s0, (⟨1, by omega⟩ : Fin ((abc n n n).length + 2)), TT n i i i)
      (s0, ⟨1, by omega⟩, TT n (i + 1) (i + 1) (i + 1)) := by
  have hl := abc_length n n n
  have c1 := abcM.scan_right s0 (TT n i i i) i ⟨1, by omega⟩ ⟨i + 1, by omega⟩ (by vo)
    (fun k _ _ => by tab)
  have c2 : abcM.toNLBA.Next (s0, ⟨i + 1, by omega⟩, TT n i i i)
      (s1, ⟨i + 2, by omega⟩, TT n (i + 1) i i) :=
    abcM.step_to (by tab) (mvR' _ _ rfl) (upd_a _ rfl (by omega))
  have c3 := abcM.scan_right s1 (TT n (i + 1) i i) (n - 1) ⟨i + 2, by omega⟩
    ⟨n + i + 1, by omega⟩ (by vo) (fun k _ _ => by tab)
  have c4 : abcM.toNLBA.Next (s1, ⟨n + i + 1, by omega⟩, TT n (i + 1) i i)
      (s2, ⟨n + i + 2, by omega⟩, TT n (i + 1) (i + 1) i) :=
    abcM.step_to (by tab) (mvR' _ _ rfl) (upd_b _ rfl (by omega))
  have c5 := abcM.scan_right s2 (TT n (i + 1) (i + 1) i) (n - 1) ⟨n + i + 2, by omega⟩
    ⟨n + n + i + 1, by omega⟩ (by vo) (fun k _ _ => by tab)
  have c6 : abcM.toNLBA.Next (s2, ⟨n + n + i + 1, by omega⟩, TT n (i + 1) (i + 1) i)
      (s3, ⟨n + n + i + 2, by omega⟩, TT n (i + 1) (i + 1) (i + 1)) :=
    abcM.step_to (by tab) (mvR' _ _ rfl) (upd_c _ rfl (by omega))
  have c7 := abcM.scan_left s3 (TT n (i + 1) (i + 1) (i + 1)) (n + n + i + 2)
    ⟨n + n + i + 2, by omega⟩ ⟨0, by omega⟩ (by vo) (fun k _ _ => by tab)
  have c8 : abcM.toNLBA.Next (s3, ⟨0, by omega⟩, TT n (i + 1) (i + 1) (i + 1))
      (s0, ⟨1, by omega⟩, TT n (i + 1) (i + 1) (i + 1)) :=
    abcM.step_same (by tab) (mvR' _ _ rfl)
  exact (((((c1.tail c2).trans c3).tail c4).trans c5).tail c6 |>.trans c7 |>.tail c8)

/-- Everything is crossed off: scan to `⊣` and accept. -/
theorem final (n : ℕ) :
    Relation.ReflTransGen abcM.toNLBA.Next
      (s0, (⟨1, by omega⟩ : Fin ((abc n n n).length + 2)), TT n n n n)
      (acc, ⟨n + n + n + 1, by have := abc_length n n n; omega⟩, TT n n n n) := by
  have hl := abc_length n n n
  exact (abcM.scan_right s0 (TT n n n n) (n + n + n) ⟨1, by omega⟩
    ⟨n + n + n + 1, by omega⟩ (by vo) (fun k _ _ => by tab)).tail
    (abcM.step_same (by tab) rfl)

/-- **Completeness**: `abcM` accepts every word `aⁿbⁿcⁿ`. -/
theorem complete {w : List Letter} (h : w ∈ Labc) : w ∈ abcM.accepts := by
  obtain ⟨n, rfl⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact accepts_nil
  · have hl := abc_length n n n
    have rounds : ∀ i ≤ n, Relation.ReflTransGen abcM.toNLBA.Next
        (s0, (⟨1, by omega⟩ : Fin ((abc n n n).length + 2)), TT n 0 0 0)
        (s0, ⟨1, by omega⟩, TT n i i i) := by
      intro i
      induction i with
      | zero => intro _; exact .refl
      | succ i ih => intro hi; exact (ih (by omega)).trans (round n i (by omega))
    refine ⟨(acc, ⟨n + n + n + 1, by omega⟩, TT n n n n), ?_, rfl⟩
    rw [init_eq]
    exact ((phase1 n hn).trans (rounds n le_rfl)).trans (final n)

/-! ## The result -/

/-- **`abcM` accepts exactly `{aⁿbⁿcⁿ | n ≥ 0}`.** -/
theorem abcM_accepts : abcM.accepts = Labc :=
  Set.ext fun _ => ⟨sound, complete⟩

/-- **`{aⁿbⁿcⁿ}` is a deterministic context-sensitive language.** -/
theorem labc_dcsl : Labc ∈ DCSL Letter :=
  ⟨Tape, St, inferInstance, inferInstance, abcM, abcM_accepts⟩

end ABC

end Automata.LBA
