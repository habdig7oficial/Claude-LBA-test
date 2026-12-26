/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.CFG.DPDA
import AutomatasProof.CFG.ABC
import AutomatasProof.LBA.TwoWay.TwoLimitedWitness

/-!
# B2 / M2(c): `{aⁿbⁿ} ∪ {aⁿb²ⁿ}` is not deterministic context-free

**Theorem (`lw_not_dcfl`).** No deterministic PDA with endmarker accepts
`Lw = {aⁿbⁿ} ∪ {aⁿb²ⁿ}` (`Automata.TwoWay.Witness.Lw`, over `Bool`).

## The proof (the "c-trick")

Suppose `E` (deterministic, final states `F`) accepts `Lw`. Build a PDA `N` over
`{a, b, c}` (`Fin 3`) that:

1. (`p1`) runs `E` on a word `x` of `a`s and `b`s;
2. (switch) checks, without reading, that `E` would accept if `⊣` came now. The stack cells
   carry the saturation sets `R` (`EndTest.annE`), so this is a test on the top cell
   (`accEnd_iff`);
3. (`p2`) keeps running `E` on the `c`s as if they were `b`s, then (`fin`) on `⊣`;
4. (`drain`) empties its stack if `E` accepts.

So `N` accepts `x cᵏ` (`k ≥ 1`) only if `x ∈ Lw` and `x bᵏ ∈ Lw`, which forces
`x cᵏ = aᵏbᵏcᵏ` (`key_words`). Conversely, by **determinism** the run of `E` on `aⁿb²ⁿ⊣`
passes through the configuration where the run on `aⁿbⁿ⊣` reads `⊣`, so `N` accepts every
`aⁿbⁿcⁿ`, `n ≥ 1`. Then `N` accepts exactly these words, which is impossible for a PDA
(`lang_isContextFree`, `not_contextFree_of`).
-/

namespace Automata.CFG.NotDCFL

open Relation EndTest
open Automata.TwoWay.Witness (Lw)

/-- The states of `N`. -/
inductive NS (Q : Type)
  | init
  | p1 (q : Q)
  | p2 (q : Q) (sc : Bool)
  | fin (q : Q)
  | drain
  deriving Fintype

/-- The stack symbols of `N`: annotated symbols of `E`, and a bottom marker. -/
abbrev ZN (Q Z : Type) : Type := Option (Z × Set (St Q))

/-- Letters `a`, `b` as `E`'s input. -/
def lt (ℓ : Fin 3) : Option Bool := some (decide (ℓ = 1))

variable {Q Z : Type} (E : PDA (Option Bool) Q Z) (F : Set Q)

/-- The encoded stack. -/
def enc (γ : List Z) : List (ZN Q Z) := (annE E F γ).map some ++ [none]

/-- Pushed symbols, annotated. -/
def push (B : Set (St Q)) (Ys : List Z) : List (ZN Q Z) := (annL E F B Ys).map some

open Classical in
/-- **The moves of `N`.** -/
noncomputable def nstep : NS Q → Option (Fin 3) → ZN Q Z → Finset (NS Q × List (ZN Q Z))
  | .init, none, none => {(.p1 E.start, enc E F [E.bottom])}
  | .p1 q, none, some (X, B) =>
      (E.step q none X).image (fun y => (.p1 y.1, push E F B y.2)) ∪
      (if Sum.inl (q, false) ∈ topR E F X B then {(.p2 q false, [some (X, B)])} else ∅)
  | .p1 q, some ℓ, some (X, B) =>
      if ℓ = 2 then ∅ else (E.step q (some (lt ℓ)) X).image (fun y => (.p1 y.1, push E F B y.2))
  | .p2 q sc, none, some (X, B) =>
      (E.step q none X).image (fun y => (.p2 y.1 sc, push E F B y.2)) ∪
      (if sc then (E.step q (some none) X).image (fun y => (.fin y.1, push E F B y.2)) else ∅)
  | .p2 q _, some ℓ, some (X, B) =>
      if ℓ = 2 then (E.step q (some (some true)) X).image (fun y => (.p2 y.1 true, push E F B y.2))
      else ∅
  | .fin q, none, some (X, B) =>
      (E.step q none X).image (fun y => (.fin y.1, push E F B y.2)) ∪
      (if q ∈ F then {(.drain, [])} else ∅)
  | .fin q, none, none => if q ∈ F then {(.drain, [])} else ∅
  | .drain, none, _ => {(.drain, [])}
  | _, _, _ => ∅

/-- **The PDA `N`.** -/
noncomputable def N : PDA (Fin 3) (NS Q) (ZN Q Z) where
  start := .init
  bottom := none
  step := nstep E F

variable {E F}

/-! ## Encoded stacks -/

theorem enc_cons (X : Z) (γ : List Z) : enc E F (X :: γ) = some (X, R E F γ) :: enc E F γ := rfl

theorem push_enc (Ys γ : List Z) : push E F (R E F γ) Ys ++ enc E F γ = enc E F (Ys ++ γ) := by
  simp only [push, enc, ← annL_append, List.map_append, List.append_assoc]

theorem enc_inv {γ : List Z} {X : Z} {B : Set (St Q)} {t : List (ZN Q Z)}
    (h : enc E F γ = some (X, B) :: t) : ∃ γ', γ = X :: γ' ∧ B = R E F γ' ∧ t = enc E F γ' := by
  cases γ with
  | nil => simp [enc, annE] at h
  | cons Y γ' =>
    rw [enc_cons] at h
    simp only [List.cons.injEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨γ', rfl, rfl, rfl⟩

theorem enc_none {γ : List Z} {t : List (ZN Q Z)} (h : enc E F γ = none :: t) :
    γ = [] ∧ t = [] := by
  cases γ with
  | nil =>
    simp only [enc, annE, List.map_nil, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h.symm⟩
  | cons Y γ' => rw [enc_cons] at h; simp at h

theorem enc_ne_nil (γ : List Z) : enc E F γ ≠ [] := by simp [enc]

/-- An `E`-move as an `N`-move on encoded stacks. -/
theorem nstep_of {s s' : NS Q} {o : Option (Fin 3)} {w : List (Fin 3)} {X : Z} {γ Ys : List Z}
    (h : (s', push E F (R E F γ) Ys) ∈ nstep E F s o (some (X, R E F γ))) :
    (N E F).Step (s, o.toList ++ w, enc E F (X :: γ)) (s', w, enc E F (Ys ++ γ)) := by
  rw [enc_cons, ← push_enc]
  exact PDA.Step.mk h

/-- The run of `E` from an empty stack cannot reach the end test. -/
theorem not_accEnd_nil (q : Q) : ¬ AccEnd E F q [] := by
  rintro ⟨q', γ', -, h⟩
  rcases h.cases_head with h' | ⟨d, hs, -⟩
  · simp at h'
  · obtain ⟨_, _, _, _, _, _, _, -, hc, -⟩ := PDA.step_inv hs
    simp at hc

/-! ## Simulation -/

/-- **Runs of `E` are runs of `N`**, in one phase. -/
theorem sim (st : Q → Bool → NS Q) (ok : Fin 3 → Prop) (τ : Fin 3 → Option Bool)
    (hε : ∀ q b X r Ys γ, (r, Ys) ∈ E.step q none X →
      (st r b, push E F (R E F γ) Ys) ∈ nstep E F (st q b) none (some (X, R E F γ)))
    (hl : ∀ q b ℓ X r Ys γ, ok ℓ → (r, Ys) ∈ E.step q (some (τ ℓ)) X →
      (st r true, push E F (R E F γ) Ys) ∈ nstep E F (st q b) (some ℓ) (some (X, R E F γ)))
    {m : Q} {γm : List Z} {y : List (Option Bool)} (rest : List (Fin 3)) :
    ∀ {q : Q} {γ : List Z} {u : List (Fin 3)} (b : Bool),
      ReflTransGen E.Step (q, u.map τ ++ y, γ) (m, y, γm) → (∀ ℓ ∈ u, ok ℓ) →
      ReflTransGen (N E F).Step (st q b, u ++ rest, enc E F γ)
        (st m (b || !u.isEmpty), rest, enc E F γm) := by
  intro q γ u b h hok
  generalize hc : ((q, u.map τ ++ y, γ) : PDA.Cfg (Option Bool) Q Z) = c at h
  induction h using ReflTransGen.head_induction_on generalizing q γ u b with
  | refl =>
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, hw, rfl⟩ := hc
    have : u = [] := by simpa using congrArg List.length hw
    subst this
    simpa using ReflTransGen.refl
  | head hs hr ih =>
    subst hc
    rcases PDA.step_split hs with ⟨r, X, γ₀, Ys, hm, rfl, rfl⟩ |
      ⟨e, x', r, X, γ₀, Ys, he, hm, rfl, rfl⟩ | ⟨he, hlt⟩
    · exact .head (nstep_of (o := none) (hε q b X r Ys γ₀ hm)) (ih b hok rfl)
    · cases u with
      | nil => simp at he
      | cons ℓ u' =>
        simp only [List.map_cons, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have h1 := ih (u := u') true (fun ℓ' h' => hok ℓ' (List.mem_cons_of_mem _ h')) rfl
        have h0 := nstep_of (w := u' ++ rest) (o := some ℓ)
          (hl q b ℓ X r Ys γ₀ (hok ℓ (by simp)) hm)
        simp only [Bool.true_or] at h1
        simpa using ReflTransGen.head h0 h1
    · have : y.length ≤ _ := PDA.rtg_len hr
      omega

open Classical in
theorem img {s : Finset (Q × List Z)} (f : Q → NS Q) (B : Set (St Q)) {r : Q} {Ys : List Z}
    (h : (r, Ys) ∈ s) : (f r, push E F B Ys) ∈ s.image (fun y => (f y.1, push E F B y.2)) :=
  Finset.mem_image_of_mem (fun y => (f y.1, push E F B y.2)) h

open Classical in
/-- Phase 1. -/
theorem sim1 {q m : Q} {γ γm : List Z} {u rest : List (Fin 3)} {y : List (Option Bool)}
    (h : ReflTransGen E.Step (q, u.map lt ++ y, γ) (m, y, γm)) (hok : ∀ ℓ ∈ u, ℓ ≠ 2) :
    ReflTransGen (N E F).Step (.p1 q, u ++ rest, enc E F γ) (.p1 m, rest, enc E F γm) :=
  sim (fun q _ => .p1 q) (· ≠ 2) lt
    (fun q b X r Ys γ hm => by
      simp only [nstep]; exact Finset.mem_union.2 (Or.inl <| img _ _ hm))
    (fun q b ℓ X r Ys γ hℓ hm => by simp only [nstep, hℓ, ↓reduceIte]; exact img _ _ hm)
    rest false h hok

open Classical in
/-- Phase 2. -/
theorem sim2 {q m : Q} {γ γm : List Z} {k : ℕ} {y : List (Option Bool)} (sc : Bool)
    (h : ReflTransGen E.Step (q, (List.replicate k (2 : Fin 3)).map (fun _ => some true) ++ y, γ)
      (m, y, γm)) :
    ReflTransGen (N E F).Step (.p2 q sc, List.replicate k 2, enc E F γ)
      (.p2 m (sc || decide (0 < k)), [], enc E F γm) := by
  have := sim (E := E) (F := F) (fun q b => .p2 q b) (· = 2) (fun _ => some true)
    (fun q b X r Ys γ hm => by
      simp only [nstep]; exact Finset.mem_union.2 (Or.inl <| img (fun r => .p2 r b) _ hm))
    (fun q b ℓ X r Ys γ hℓ hm => by
      subst hℓ; simp only [nstep]; exact img (fun r => .p2 r true) _ hm)
    [] sc h (by simp)
  cases k <;> simpa using this

open Classical in
/-- The final phase: moves without input. -/
theorem sim3 {q m : Q} {γ γm : List Z} (rest : List (Fin 3))
    (h : ReflTransGen E.Step (q, [], γ) (m, [], γm)) :
    ReflTransGen (N E F).Step (.fin q, rest, enc E F γ) (.fin m, rest, enc E F γm) := by
  have := sim (E := E) (F := F) (fun q _ => .fin q) (fun _ => False) (fun _ => some true)
    (fun q b X r Ys γ hm => by
      simp only [nstep]; exact Finset.mem_union.2 (Or.inl <| img _ _ hm))
    (fun _ _ _ _ _ _ _ h _ => h.elim) rest (u := []) false (by simpa using h) (by simp)
  simpa using this

theorem drain_run (rest : List (Fin 3)) : ∀ stk : List (ZN Q Z),
    ReflTransGen (N E F).Step (.drain, rest, stk) (.drain, rest, [])
  | [] => .refl
  | z :: stk => by
    have : (N E F).Step (.drain, ([] : List (Fin 3)) ++ rest, z :: stk)
        (.drain, rest, [] ++ stk) := PDA.Step.mk (o := none) (by simp [N, nstep])
    exact .head (by simpa using this) (drain_run rest stk)

/-! ## The words -/

theorem lt_map (v : List (Fin 3)) :
    v.map lt = (v.map fun ℓ => decide (ℓ = 1)).map some := by
  simp [lt]

theorem letters {v : List (Fin 3)} {i : ℕ} (hv : ∀ ℓ ∈ v, ℓ ≠ 2)
    (h : v.map (fun ℓ => decide (ℓ = 1)) = List.replicate i false ++ List.replicate i true) :
    v = List.replicate i 0 ++ List.replicate i 1 := by
  have key : ∀ ℓ ∈ v, ℓ = if decide (ℓ = 1) then 1 else 0 := by
    intro ℓ hℓ
    have := hv ℓ hℓ
    fin_cases ℓ <;> simp_all
  calc v = v.map (fun ℓ => if decide (ℓ = 1) then (1 : Fin 3) else 0) := by
        conv_lhs => rw [← List.map_id v]
        exact List.map_congr_left key
    _ = (v.map fun ℓ => decide (ℓ = 1)).map (fun b => if b then (1 : Fin 3) else 0) := by
        simp [List.map_map, Function.comp_def]
    _ = _ := by rw [h]; simp [List.map_replicate]

/-- **The words `N` can accept.** -/
theorem key_words {v : List (Fin 3)} (hv : ∀ ℓ ∈ v, ℓ ≠ 2) {k : ℕ} (hk : 0 < k)
    (h1 : v.map (fun ℓ => decide (ℓ = 1)) ∈ Lw)
    (h2 : v.map (fun ℓ => decide (ℓ = 1)) ++ List.replicate k true ∈ Lw) :
    ∃ n, v ++ List.replicate k 2 = abc n := by
  obtain ⟨i, c, hc, h1⟩ := h1
  obtain ⟨i', c', hc', h2⟩ := h2
  rw [h1] at h2
  have hf := congrArg (List.count false) h2
  have ht := congrArg (List.count true) h2
  simp [List.count_replicate] at hf ht
  have hii : i = i' := by omega
  subst hii
  have hc1 : c = 1 := by rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> omega
  subst hc1
  have hki : k = i := by rcases hc' with rfl | rfl <;> omega
  subst hki
  refine ⟨k, ?_⟩
  rw [letters hv (by simpa using h1)]
  simp [abc]

/-! ## Soundness -/

variable (E F) in
/-- **The invariant of `N`'s runs** on the input `x`. -/
def Inv (x : List (Fin 3)) : NS Q → List (Fin 3) → List (ZN Q Z) → Prop
  | .init, rest, stk => rest = x ∧ stk = [none]
  | .p1 q, rest, stk => ∃ v γ, x = v ++ rest ∧ (∀ ℓ ∈ v, ℓ ≠ 2) ∧ stk = enc E F γ ∧
      ReflTransGen E.Step (E.start, v.map lt, [E.bottom]) (q, [], γ)
  | .p2 q sc, rest, stk => ∃ v k q₁ γ₁ γ, x = v ++ List.replicate k 2 ++ rest ∧
      (∀ ℓ ∈ v, ℓ ≠ 2) ∧ sc = decide (0 < k) ∧ stk = enc E F γ ∧
      ReflTransGen E.Step (E.start, v.map lt, [E.bottom]) (q₁, [], γ₁) ∧ AccEnd E F q₁ γ₁ ∧
      ReflTransGen E.Step (q₁, List.replicate k (some true), γ₁) (q, [], γ)
  | .fin q, rest, stk => ∃ v k q₁ γ₁ γ, x = v ++ List.replicate k 2 ++ rest ∧
      (∀ ℓ ∈ v, ℓ ≠ 2) ∧ 0 < k ∧ stk = enc E F γ ∧
      ReflTransGen E.Step (E.start, v.map lt, [E.bottom]) (q₁, [], γ₁) ∧ AccEnd E F q₁ γ₁ ∧
      ReflTransGen E.Step (q₁, List.replicate k (some true) ++ [none], γ₁) (q, [], γ)
  | .drain, rest, _ => ∃ n, x = abc n ++ rest

/-- Extend a run reading nothing more by one move. -/
theorem ext_eps {p q r : Q} {w : List (Option Bool)} {γ₀ γ Ys : List Z} {X : Z}
    (h : ReflTransGen E.Step (p, w, γ₀) (q, [], X :: γ)) (hm : (r, Ys) ∈ E.step q none X) :
    ReflTransGen E.Step (p, w, γ₀) (r, [], Ys ++ γ) :=
  h.tail (by simpa using PDA.Step.mk (P := E) (o := none) (w := []) (γ := γ) hm)

/-- Extend a run by one move reading `e`. -/
theorem ext_read {p q r : Q} {w : List (Option Bool)} {γ₀ γ Ys : List Z} {X : Z} {e : Option Bool}
    (h : ReflTransGen E.Step (p, w, γ₀) (q, [], X :: γ)) (hm : (r, Ys) ∈ E.step q (some e) X) :
    ReflTransGen E.Step (p, w ++ [e], γ₀) (r, [], Ys ++ γ) := by
  have h' := PDA.rtg_frame h [e]
  rw [List.nil_append] at h'
  exact h'.tail
    (by simpa using PDA.Step.mk (P := E) (o := some e) (w := []) (γ := γ) hm)

variable (hacc : E.accF F = Lw)
include hacc

/-- The drain move is taken only for the right words. -/
theorem drain_ok {x rest : List (Fin 3)} {q : Q} (hq : q ∈ F) {v : List (Fin 3)} {k : ℕ}
    {q₁ : Q} {γ₁ γ : List Z} (hx : x = v ++ List.replicate k 2 ++ rest) (hv : ∀ ℓ ∈ v, ℓ ≠ 2)
    (hk : 0 < k) (r1 : ReflTransGen E.Step (E.start, v.map lt, [E.bottom]) (q₁, [], γ₁))
    (ha : AccEnd E F q₁ γ₁)
    (r3 : ReflTransGen E.Step (q₁, List.replicate k (some true) ++ [none], γ₁) (q, [], γ)) :
    ∃ n, x = abc n ++ rest := by
  have h1 : v.map (fun ℓ => decide (ℓ = 1)) ∈ Lw := by
    rw [← hacc]
    obtain ⟨q', γ', hq', hr⟩ := ha
    refine ⟨q', γ', hq', ?_⟩
    have r1' := PDA.rtg_frame r1 [none]
    rw [lt_map, List.nil_append] at r1'
    exact r1'.trans hr
  have h2 : v.map (fun ℓ => decide (ℓ = 1)) ++ List.replicate k true ∈ Lw := by
    rw [← hacc]
    refine ⟨q, γ, hq, ?_⟩
    have r1' := PDA.rtg_frame r1 (List.replicate k (some true) ++ [none])
    rw [lt_map, List.nil_append] at r1'
    rw [List.map_append, List.map_replicate, List.append_assoc]
    exact r1'.trans r3
  obtain ⟨n, hn⟩ := key_words hv hk h1 h2
  exact ⟨n, by rw [hx, hn]⟩

/-- **The invariant is preserved.** -/
theorem inv_step {x : List (Fin 3)} {s : NS Q} {rest : List (Fin 3)} {stk : List (ZN Q Z)}
    {c' : PDA.Cfg (Fin 3) (NS Q) (ZN Q Z)} (hi : Inv E F x s rest stk)
    (hn : (N E F).Step (s, rest, stk) c') : Inv E F x c'.1 c'.2.1 c'.2.2 := by
  obtain ⟨_, s', o, rest', top, tl, ys, hm, hc, rfl⟩ := PDA.step_inv hn
  simp only [Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl, rfl⟩ := hc
  change (s', ys) ∈ nstep E F s o top at hm
  cases s with
  | init =>
    obtain ⟨rfl, h⟩ := hi
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases o with
    | some _ => simp [nstep] at hm
    | none =>
      simp only [nstep, Finset.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨[], [E.bottom], by simp, by simp, by simp [enc, annE], .refl⟩
  | p1 q =>
    obtain ⟨v, γ, hx, hv, hs, hr⟩ := hi
    rcases top with _ | ⟨X, B⟩
    · obtain ⟨rfl, -⟩ := enc_none hs.symm
      cases o <;> simp [nstep] at hm
    obtain ⟨γ', rfl, rfl, rfl⟩ := enc_inv hs.symm
    cases o with
    | none =>
      simp only [nstep, Finset.mem_union, Finset.mem_image] at hm
      rcases hm with ⟨⟨r, Ys⟩, hm, he⟩ | hm
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨v, Ys ++ γ', by simpa using hx, hv, (push_enc Ys γ').symm ▸ rfl, ext_eps hr hm⟩
      · split_ifs at hm with hR
        · simp only [Finset.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          have ha : AccEnd E F q (X :: γ') := by rw [accEnd_iff, R_cons]; exact hR
          exact ⟨v, 0, q, X :: γ', X :: γ', by simpa using hx, hv, by simp, rfl, hr, ha, .refl⟩
        · simp at hm
    | some ℓ =>
      simp only [nstep] at hm
      split_ifs at hm with h2
      · simp at hm
      simp only [Finset.mem_image] at hm
      obtain ⟨⟨r, Ys⟩, hm, he⟩ := hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨v ++ [ℓ], Ys ++ γ', by simpa using hx, ?_, (push_enc Ys γ').symm ▸ rfl, ?_⟩
      · intro ℓ' h'
        rcases List.mem_append.mp h' with h' | h'
        · exact hv ℓ' h'
        · rw [List.mem_singleton.1 h']; exact h2
      · simpa using ext_read hr hm
  | p2 q sc =>
    obtain ⟨v, k, q₁, γ₁, γ, hx, hv, hsc, hs, r1, ha, r3⟩ := hi
    rcases top with _ | ⟨X, B⟩
    · obtain ⟨rfl, -⟩ := enc_none hs.symm
      cases o <;> simp [nstep] at hm
    obtain ⟨γ', rfl, rfl, rfl⟩ := enc_inv hs.symm
    cases o with
    | none =>
      simp only [nstep, Finset.mem_union, Finset.mem_image] at hm
      rcases hm with ⟨⟨r, Ys⟩, hm, he⟩ | hm
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨v, k, q₁, γ₁, Ys ++ γ', by simpa using hx, hv, hsc,
          (push_enc Ys γ').symm ▸ rfl, r1, ha, ext_eps r3 hm⟩
      · split_ifs at hm with hs'
        · simp only [Finset.mem_image] at hm
          obtain ⟨⟨r, Ys⟩, hm, he⟩ := hm
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨v, k, q₁, γ₁, Ys ++ γ', by simpa using hx, hv, by simpa [hs'] using hsc,
            (push_enc Ys γ').symm ▸ rfl, r1, ha, ?_⟩
          simpa using ext_read r3 hm
        · simp at hm
    | some ℓ =>
      simp only [nstep] at hm
      split_ifs at hm with h2
      · simp only [Finset.mem_image] at hm
        obtain ⟨⟨r, Ys⟩, hm, he⟩ := hm
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        subst h2
        refine ⟨v, k + 1, q₁, γ₁, Ys ++ γ', ?_, hv, by simp, (push_enc Ys γ').symm ▸ rfl,
          r1, ha, ?_⟩
        · rw [hx, List.replicate_succ']; simp
        · rw [List.replicate_succ']; exact ext_read r3 hm
      · simp at hm
  | fin q =>
    obtain ⟨v, k, q₁, γ₁, γ, hx, hv, hk, hs, r1, ha, r3⟩ := hi
    rcases top with _ | ⟨X, B⟩
    · obtain ⟨rfl, -⟩ := enc_none hs.symm
      cases o with
      | some _ => simp [nstep] at hm
      | none =>
        simp only [nstep] at hm
        split_ifs at hm with hq
        · simp only [Finset.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          exact drain_ok hacc hq (by simpa using hx) hv hk r1 ha r3
        · simp at hm
    obtain ⟨γ', rfl, rfl, rfl⟩ := enc_inv hs.symm
    cases o with
    | some _ => simp [nstep] at hm
    | none =>
      simp only [nstep, Finset.mem_union, Finset.mem_image] at hm
      rcases hm with ⟨⟨r, Ys⟩, hm, he⟩ | hm
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨v, k, q₁, γ₁, Ys ++ γ', by simpa using hx, hv, hk,
          (push_enc Ys γ').symm ▸ rfl, r1, ha, ext_eps r3 hm⟩
      · split_ifs at hm with hq
        · simp only [Finset.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          exact drain_ok hacc hq (by simpa using hx) hv hk r1 ha r3
        · simp at hm
  | drain =>
    obtain ⟨n, hx⟩ := hi
    cases o with
    | some _ => rcases top with _ | ⟨X, B⟩ <;> simp [nstep] at hm
    | none =>
      have : s' = .drain := by rcases top with _ | ⟨X, B⟩ <;> simp_all [nstep]
      subst this
      exact ⟨n, by simpa using hx⟩

/-- **Soundness:** `N` accepts only words `aⁿbⁿcⁿ`. -/
theorem sound {x : List (Fin 3)} (hx : x ∈ (N E F).lang) : ∃ n, x = abc n := by
  obtain ⟨s, h⟩ := hx
  have key : ∀ c, ReflTransGen (N E F).Step ((N E F).start, x, [(N E F).bottom]) c →
      Inv E F x c.1 c.2.1 c.2.2 := by
    intro c hc
    induction hc with
    | refl => exact ⟨rfl, rfl⟩
    | tail _ hn ih => exact inv_step hacc ih hn
  have := key _ h
  cases s with
  | init => exact absurd this.2 (by simp)
  | p1 => obtain ⟨_, _, _, _, hs, _⟩ := this; exact absurd hs.symm (enc_ne_nil _)
  | p2 => obtain ⟨_, _, _, _, _, _, _, _, hs, _⟩ := this; exact absurd hs.symm (enc_ne_nil _)
  | fin => obtain ⟨_, _, _, _, _, _, _, _, hs, _⟩ := this; exact absurd hs.symm (enc_ne_nil _)
  | drain => obtain ⟨n, hn⟩ := this; exact ⟨n, by simpa using hn⟩

/-! ## Completeness -/

variable (hdet : E.Det)
include hdet

/-- **Completeness:** `N` accepts every `aⁿbⁿcⁿ`, `n ≥ 1`. -/
theorem complete (n : ℕ) (hn : 1 ≤ n) : abc n ∈ (N E F).lang := by
  -- the two accepting runs of `E`
  have hw1 : List.replicate n false ++ List.replicate (1 * n) true ∈ Lw := ⟨n, 1, Or.inl rfl, rfl⟩
  have hw2 : List.replicate n false ++ List.replicate (2 * n) true ∈ Lw := ⟨n, 2, Or.inr rfl, rfl⟩
  rw [← hacc] at hw1 hw2
  obtain ⟨qa, γa, hqa, run1⟩ := hw1
  obtain ⟨qb, γb, hqb, run2⟩ := hw2
  set xa : List (Fin 3) := List.replicate n 0 ++ List.replicate n 1
  have hxa : xa.map lt = (List.replicate n false ++ List.replicate (1 * n) true).map some := by
    simp [xa, lt, List.map_replicate]
  -- run 1 up to `⊣`
  obtain ⟨q₀, γ₀, pre1, post1⟩ := PDA.rtg_split run1
  have ha : AccEnd E F q₀ γ₀ := ⟨qa, γa, hqa, post1⟩
  -- run 2 passes there
  have pre2 := PDA.rtg_frame (PDA.rtg_unframe pre1) (List.replicate n (some true) ++ [none])
  have hw2' : (List.replicate n false ++ List.replicate (2 * n) true).map some ++ [none] =
      (List.replicate n false ++ List.replicate (1 * n) true).map some ++
        (List.replicate n (some true) ++ [none]) := by
    simp only [List.map_append, List.map_replicate, one_mul, List.append_assoc]
    congr 1
    rw [← List.append_assoc, ← List.replicate_add]
    congr 2; omega
  rw [hw2'] at run2
  have post2 : ReflTransGen E.Step (q₀, List.replicate n (some true) ++ [none], γ₀)
      (qb, [], γb) := by
    rcases PDA.det_cases hdet (by simpa using pre2) run2 with h | h
    · exact h
    · have := PDA.rtg_len h; simp at this
  obtain ⟨m, γm, s1, s2⟩ := PDA.rtg_split post2
  obtain ⟨m', γm', r, γr, s3, s4, s5⟩ := PDA.rtg_one s2
  -- `N`'s run
  have hγ₀ : γ₀ ≠ [] := by rintro rfl; exact not_accEnd_nil q₀ ha
  obtain ⟨X, γ₀', rfl⟩ := List.exists_cons_of_ne_nil hγ₀
  have n0 : (N E F).Step ((N E F).start, [] ++ abc n, [(N E F).bottom])
      (.p1 E.start, abc n, enc E F [E.bottom] ++ []) :=
    PDA.Step.mk (o := none) (by simp [N, nstep])
  have n1 : ReflTransGen (N E F).Step (.p1 E.start, xa ++ List.replicate n 2, enc E F [E.bottom])
      (.p1 q₀, List.replicate n 2, enc E F (X :: γ₀')) :=
    sim1 (by rw [hxa]; exact pre1) (by
      intro ℓ h
      simp only [xa, List.mem_append, List.mem_replicate] at h
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide)
  have n2 : (N E F).Step (.p1 q₀, [] ++ List.replicate n 2, some (X, R E F γ₀') :: enc E F γ₀')
      (.p2 q₀ false, List.replicate n 2, [some (X, R E F γ₀')] ++ enc E F γ₀') := by
    refine PDA.Step.mk (o := none) ?_
    have hR : Sum.inl (q₀, false) ∈ topR E F X (R E F γ₀') := by
      rw [← R_cons, ← accEnd_iff]; exact ha
    simp [N, nstep, hR]
  have n3 := sim2 (F := F) (k := n) false (q := q₀) (γ := X :: γ₀')
    (by simpa [List.map_replicate] using s1.trans s3)
  obtain ⟨_, r', o, _, Y, γy, Ys, hm, hc, hd⟩ := PDA.step_inv s4
  simp only [Prod.mk.injEq] at hc hd
  obtain ⟨rfl, ho, rfl⟩ := hc
  obtain ⟨rfl, rfl, rfl⟩ := hd
  have hoe : o = some none := by
    rcases o with _ | e
    · simp at ho
    · simp at ho; simp [ho]
  rw [hoe] at hm
  have n4 : (N E F).Step (.p2 m' true, ([] : List (Fin 3)), enc E F (Y :: γy))
      (.fin r, [], enc E F (Ys ++ γy)) := by
    have := nstep_of (E := E) (F := F) (s := .p2 m' true) (o := none) (w := [])
      (X := Y) (γ := γy) (Ys := Ys) (by
        simp only [nstep, ↓reduceIte, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨(r, Ys), hm, rfl⟩)
    simpa using this
  have n5 := sim3 (E := E) (F := F) [] s5
  obtain ⟨z, tl, htl⟩ := List.exists_cons_of_ne_nil (enc_ne_nil (E := E) (F := F) γb)
  have n6 : (N E F).Step (.fin qb, [] ++ [], z :: tl) (.drain, [], [] ++ tl) :=
    PDA.Step.mk (o := none) (by rcases z with _ | ⟨_, _⟩ <;> simp [N, nstep, hqb])
  refine ⟨.drain, (ReflTransGen.single (by simpa using n0)).trans ?_⟩
  have hab : abc n = xa ++ List.replicate n 2 := by simp [abc, xa]
  rw [hab]
  refine n1.trans (ReflTransGen.head (by rw [enc_cons]; simpa using n2) ?_)
  have n3' : ReflTransGen (N E F).Step (.p2 q₀ false, List.replicate n 2, enc E F (X :: γ₀'))
      (.p2 m' true, [], enc E F (Y :: γy)) := by
    have : (false || decide (0 < n)) = true := by simp; omega
    rw [this] at n3; exact n3
  refine n3'.trans (ReflTransGen.head n4 (n5.trans ?_))
  rw [htl]
  exact ReflTransGen.head (by simpa using n6) (drain_run [] tl)

omit hacc hdet

/-- **`{aⁿbⁿ} ∪ {aⁿb²ⁿ}` is not deterministic context-free.** -/
theorem lw_not_dcfl : Lw ∉ DCFLe Bool := by
  rintro ⟨Q, Z, hQ, hZ, E, F, hdet, hacc⟩
  have := Fintype.ofFinite Q
  exact not_contextFree_of (complete hacc hdet) (fun _ h => sound hacc h)
    (PDA.lang_isContextFree (P := N E F))

end Automata.CFG.NotDCFL
