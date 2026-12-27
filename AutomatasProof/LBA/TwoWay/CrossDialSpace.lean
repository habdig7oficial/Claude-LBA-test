/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.TwoWay.CrossDial
import AutomatasProof.LBA.Savitch
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# E2: the crossing dial — cutting space instead of time

`CrossAll M r` says: every accepted word of length `n` has an accepting run whose crossing
sequence at **every** boundary has length `≤ r n`.

**Layered reachability (`crossdial_iff`).** Under `CrossAll M r`, `w` is accepted iff, in the
layered graph `LE` whose vertices are `(cell index, boundary list)`, some `(n + 2, C)` is reachable
from `(0, [])` within `2^⌈log₂ (n+2)⌉` steps. An edge from `(k, C)` to `(k + 1, C')` means
`CellOK k C C'` and `|C'| ≤ r n`. Savitch's procedure therefore needs recursion depth only
`⌈log₂ (n + 2)⌉`, against `⌈log₂ #configs⌉ = Θ(n)` when time is cut. Each vertex costs
`log n + r·log|σ|` bits.

**Space (`cross_space`).** If `r · (log n + 1) ≤ c·n`, the procedure uses `O(n)` bits. So NLBAs
whose accepting runs cross every boundary `O(n / log n)` times are no stronger than DLBAs, at the
accounting level of `budget_savitch_space`. The cell test `CellOK` is a reachability question on
`(r+1)²·|Γ|·(|σ|+3)` local configurations, which is of lower order. This extends Hennie's
constant-crossing case (`cbcsl_eq_cbdcsl`), and in that range it beats the guess budget
(`n·log(f/n)`).

**The limit of the dial (`pal_cross_lower`).** Two runs that cross the cut in the same way can be
cut and pasted (`hybrid`). For an NLBA accepting the even palindromes, the crossing sequences at
the middle must therefore differ for all `2^m` left halves: `2^m ≤ (|σ| + 1)^(r(2m))`. So
`r(n) = Ω(n / log |σ|)` already for this deterministic CSL. The dial cannot reach `DCSL`, let
alone `CSL`, below linear `r`. At `r = Θ(n)` it gives space `Θ(n log n)`.
-/

namespace Automata.TwoWay

open Automata.LBA Automata.Savitch Relation

variable {α Γ σ : Type} (M : NLBA α Γ σ)

/-- **Every boundary is crossed at most `r n` times** on some accepting run of each accepted
word. -/
def CrossAll (r : ℕ → ℕ) : Prop :=
  ∀ w ∈ M.accepts, ∃ c, ReflTransGen (XStep M w) (xinit M w) c ∧ c.1 ∈ M.accept ∧
    ∀ i, (c.2.2.2 i).length ≤ r w.length

/-- The layered graph: from cell `k` with left list `C` to cell `k + 1` with left list `C'`. -/
def LE (w : List α) (R : ℕ) (a b : ℕ × List σ) : Prop :=
  b.1 = a.1 + 1 ∧ b.2.length ≤ R ∧ CellOK M w a.1 a.2 b.2

theorem chain_within (w : List α) (R : ℕ) (G : ℕ → List σ) (hG0 : G 0 = []) :
    ∀ m, (∀ i < m, (G (i + 1)).length ≤ R) → (∀ i < m, CellOK M w i (G i) (G (i + 1))) →
      Within (LE M w R) m (0, []) (m, G m)
  | 0, _, _ => by rw [hG0]; exact (within_zero).mpr rfl
  | m + 1, hb, hok =>
    Or.inr ⟨(m, G m), chain_within w R G hG0 m (fun i hi => hb i (by omega))
      (fun i hi => hok i (by omega)), rfl, hb m (by omega), hok m (by omega)⟩

theorem within_chain (w : List α) (R : ℕ) :
    ∀ k (m : ℕ) (C : List σ), Within (LE M w R) k (0, []) (m, C) →
      ∃ G : ℕ → List σ, G 0 = [] ∧ G m = C ∧ ∀ i < m, CellOK M w i (G i) (G (i + 1))
  | 0, m, C, h => by
    have h' : ((0, []) : ℕ × List σ) = (m, C) := h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨fun _ => [], rfl, rfl, fun i hi => by omega⟩
  | k + 1, m, C, h => by
    rcases h with h | ⟨⟨m', C'⟩, hv, he, -, hok⟩
    · exact within_chain w R k m C h
    · obtain ⟨G, h0, hm, hc⟩ := within_chain w R k m' C' hv
      dsimp only at he hok
      subst he
      refine ⟨Function.update G (m' + 1) C, ?_, by simp, fun i hi => ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact h0
      · by_cases hi' : i = m'
        · subst hi'
          rw [Function.update_self, Function.update_of_ne (by omega), hm]; exact hok
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hc i (by omega)

/-- **The crossing dial.** Under `CrossAll M r`, acceptance is reachability in the layered graph,
within `2^⌈log₂ (n+2)⌉` steps. -/
theorem crossdial_iff {r : ℕ → ℕ} (hr : CrossAll M r) (w : List α) :
    w ∈ M.accepts ↔ ∃ C : List σ,
      Within (LE M w (r w.length)) (2 ^ Nat.clog 2 (w.length + 2)) (0, []) (w.length + 2, C) := by
  constructor
  · intro hw
    obtain ⟨c, hc, hacc, hlen⟩ := hr w hw
    have hok := cells_of_run M hc hacc
    refine ⟨lft c.2.2.2 (w.length + 2), ?_⟩
    have h := chain_within M w (r w.length) (lft c.2.2.2) (by simp [lft]) (w.length + 2)
      (fun i _ => by simpa [lft] using hlen i)
      (fun i hi => by simpa [lft] using hok i (by omega))
    exact h.mono (Nat.le_pow_clog (by norm_num) _)
  · rintro ⟨C, h⟩
    obtain ⟨G, h0, -, hc⟩ := within_chain M w _ _ _ _ h
    refine accepts_of_cells M (fun i => G (i + 1)) fun j hj => ?_
    have e : lft (fun i => G (i + 1)) j = G j := by
      unfold lft; split_ifs with h
      · subst h; exact h0.symm
      · change G (j - 1 + 1) = G j
        congr 1; omega
    rw [e]; exact hc j (by omega)

/-! ## The space bound -/

/-- Savitch's bits on the layered graph: depth `⌈log₂ (n + 3)⌉`, vertices of
`⌈log₂ (n + 3)⌉ + r·⌈log₂ (s + 1)⌉ + ⌈log₂ (r + 1)⌉` bits (cell index, list entries, length), for
`s = |σ|`. -/
def crossSpace (n r s : ℕ) : ℕ :=
  savitchSpace (Nat.clog 2 (n + 3))
    (Nat.clog 2 (n + 3) + r * Nat.clog 2 (s + 1) + Nat.clog 2 (r + 1))

theorem sq_le_pow (l : ℕ) : l * (l + 1) ≤ 2 * 2 ^ l + 12 := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    have h : l + 1 ≤ 2 ^ l := Nat.lt_two_pow_self
    rw [pow_succ]; nlinarith

theorem clog_succ_le (r : ℕ) : Nat.clog 2 (r + 1) ≤ r :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self)

/-- **Linear space for `O(n / log n)` crossings.** If `r · (⌈log₂ (n + 3)⌉ + 1) ≤ c·(n + 2)`, the
layered Savitch procedure uses at most `(36 + 3c·(⌈log₂ (s + 1)⌉ + 1))·(n + 2)` bits. -/
theorem cross_space (n r s c : ℕ) (hr : r * (Nat.clog 2 (n + 3) + 1) ≤ c * (n + 2)) :
    crossSpace n r s ≤ (36 + 3 * c * (Nat.clog 2 (s + 1) + 1)) * (n + 2) := by
  have h := Nat.pow_pred_clog_lt_self 2 (x := n + 3) (by omega)
  set l := Nat.clog 2 (n + 3)
  set e := Nat.clog 2 (s + 1)
  have hl : 2 ^ l ≤ 2 * (n + 3) := by
    have : l ≤ l.pred + 1 := by cases l with | zero => simp | succ k => simp
    calc 2 ^ l ≤ 2 ^ (l.pred + 1) := Nat.pow_le_pow_right (by norm_num) this
      _ = 2 * 2 ^ l.pred := by ring
      _ ≤ 2 * (n + 3) := by omega
  have h1 : l * (l + 1) ≤ 12 * (n + 2) := by have := sq_le_pow l; omega
  have h2 : Nat.clog 2 (r + 1) ≤ r := clog_succ_le r
  have h3 : (l + 1) * (r * e) ≤ c * (n + 2) * e := by
    calc (l + 1) * (r * e) = r * (l + 1) * e := by ring
      _ ≤ c * (n + 2) * e := Nat.mul_le_mul_right e (by linarith)
  have h4 : (l + 1) * Nat.clog 2 (r + 1) ≤ c * (n + 2) := by
    calc (l + 1) * Nat.clog 2 (r + 1) ≤ (l + 1) * r := Nat.mul_le_mul_left _ h2
      _ = r * (l + 1) := by ring
      _ ≤ c * (n + 2) := hr
  simp only [crossSpace, savitchSpace]
  nlinarith

/-! ## Cut and paste across one boundary -/

theorem cellOK_congr {w w' : List α} (hl : w.length = w'.length) {j : ℕ}
    (hc : cell M w j = cell M w' j) {Cl Cr : List σ} (h : CellOK M w j Cl Cr) :
    CellOK M w' j Cl Cr := by
  unfold CellOK at h ⊢
  rw [← hl, ← hc]; exact h

/-- **Hybrid runs.** If `u ++ v` and `u' ++ v'` (same lengths) have consistent families that agree
at the boundary after `u`, then `u ++ v'` is accepted. -/
theorem hybrid {u v u' v' : List α} (hu : u.length = u'.length) (hv : v.length = v'.length)
    {H H' : ℕ → List σ}
    (h : ∀ j ≤ (u ++ v).length + 1, CellOK M (u ++ v) j (lft H j) (H j))
    (h' : ∀ j ≤ (u' ++ v').length + 1, CellOK M (u' ++ v') j (lft H' j) (H' j))
    (hb : H u.length = H' u.length) : u ++ v' ∈ M.accepts := by
  have hl1 : (u ++ v).length = (u ++ v').length := by simp [hv]
  have hl2 : (u' ++ v').length = (u ++ v').length := by simp [hu]
  refine accepts_of_cells M (fun i => if i ≤ u.length then H i else H' i) fun j hj => ?_
  by_cases hj1 : j ≤ u.length
  · have e1 : lft (fun i => if i ≤ u.length then H i else H' i) j = lft H j := by
      unfold lft
      by_cases h0 : j = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, show j - 1 ≤ u.length by omega]
    simp only [e1, hj1, ↓reduceIte]
    refine cellOK_congr M hl1 ?_ (h j (by rw [hl1]; exact hj))
    rw [cell_left M v hj1, cell_left M v' hj1]
  · have e1 : lft (fun i => if i ≤ u.length then H i else H' i) j = lft H' j := by
      unfold lft
      by_cases h0 : j = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases h2 : j - 1 ≤ u.length
        · have : j - 1 = u.length := by omega
          simp only [h2, ↓reduceIte]
          rw [this]; exact hb
        · simp only [h2, ↓reduceIte]
    simp only [e1, hj1, ↓reduceIte]
    refine cellOK_congr M hl2 ?_ (h' j (by rw [hl2]; exact hj))
    obtain ⟨k, rfl⟩ : ∃ k, j = u.length + 1 + k := ⟨j - u.length - 1, by omega⟩
    rw [cell_right, hu, cell_right]

/-- Lists of length `≤ r` over `σ`, padded with `none`, are functions `Fin r → Option σ`. -/
theorem card_short_lists [Fintype σ] (r : ℕ) :
    ∀ (S : Finset (List σ)), (∀ l ∈ S, l.length ≤ r) → S.card ≤ (Fintype.card σ + 1) ^ r := by
  classical
  intro S hS
  let f : List σ → (Fin r → Option σ) := fun l i => l[(i : ℕ)]?
  have hinj : Set.InjOn f S := by
    intro a ha b hb he
    apply List.ext_getElem?
    intro i
    by_cases hi : i < r
    · exact congrFun he ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by have := hS a ha; omega),
        List.getElem?_eq_none (by have := hS b hb; omega)]
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin r → Option σ) := Finset.card_le_univ _
    _ = (Fintype.card σ + 1) ^ r := by simp

/-- **The palindrome lower bound for the crossing dial.** An NLBA over `Bool` that accepts exactly
the palindromes among words of length `2m` has `2^m ≤ (|σ| + 1)^(r(2m))` whenever `CrossAll M r`.
Hence `r(n) ≥ (n/2) / log₂(|σ| + 1)`. -/
theorem pal_cross_lower [Fintype σ] (M : NLBA Bool Γ σ) {r : ℕ → ℕ} (hr : CrossAll M r) (m : ℕ)
    (hpal : ∀ u v : List Bool, u.length = m → v.length = m → (u ++ v ∈ M.accepts ↔ v = u.reverse)) :
    2 ^ m ≤ (Fintype.card σ + 1) ^ r (2 * m) := by
  classical
  -- for each left half, the crossing list at the middle boundary
  have hrun : ∀ f : Fin m → Bool, ∃ H : ℕ → List σ,
      (∀ i, (H i).length ≤ r (2 * m)) ∧
      ∀ j ≤ (List.ofFn f ++ (List.ofFn f).reverse).length + 1,
        CellOK M (List.ofFn f ++ (List.ofFn f).reverse) j (lft H j) (H j) := by
    intro f
    have hw := (hpal (List.ofFn f) (List.ofFn f).reverse (by simp) (by simp)).mpr rfl
    obtain ⟨c, hc, hacc, hlen⟩ := hr _ hw
    refine ⟨c.2.2.2, fun i => ?_, cells_of_run M hc hacc⟩
    have := hlen i
    simpa [two_mul] using this
  choose H hHlen hHok using hrun
  let g : (Fin m → Bool) → List σ := fun f => H f m
  have hginj : Function.Injective g := by
    intro f f' he
    have hacc := hybrid M (u := List.ofFn f) (v := (List.ofFn f).reverse) (u' := List.ofFn f')
      (v' := (List.ofFn f').reverse) (by simp) (by simp) (hHok f) (hHok f')
      (by simpa using he)
    have := (hpal (List.ofFn f) (List.ofFn f').reverse (by simp) (by simp)).mp hacc
    rw [List.reverse_inj] at this
    exact List.ofFn_inj.mp this.symm
  have hcard := card_short_lists (σ := σ) (r (2 * m)) (Finset.univ.image g) (by
    intro l hl
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hl
    exact hHlen f m)
  rw [Finset.card_image_of_injective _ hginj] at hcard
  simpa using hcard

end Automata.TwoWay
