/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# D1: the Cook–Mertz Tree Evaluation procedure

Cook–Mertz (STOC 2024) evaluate trees in little space by reusing one shared set of registers at
every level of the recursion. This file follows the exposition of Goldreich (ECCC TR24-109) and
Appendix A of Williams, "Simulating Time With Square-Root Space" (2025).

**Tree evaluation.** A tree `Tree d b` has fan-in `d` and `b`-bit values. A leaf carries a value
`v ∈ {0,1}^b`. An inner node carries a function `f : ({0,1}^b)^d → {0,1}^b` and computes
`f` of its children's values.

**Registers.** There are `d + 1` blocks of `b` registers over a field `F`: a target `y` and
scratch blocks `xs 1 … xs d`. They start with **arbitrary** contents.

**The procedure `add t c y xs`** adds `c · val t` to block `y` and restores everything else.
* At a leaf, it adds the leaf value.
* At an inner node, it runs one round for each `i < m`, with `α = ωⁱ`:
  1. for each child `r`: multiply block `xs r` by `α`, then recursively add the child's value into
     it. The child uses the *other* blocks as its scratch, so the recursion never allocates fresh
     blocks;
  2. add `c · m⁻¹ · f̃(block contents)` to `y`, where `f̃` is the multilinear extension of `f`;
  3. for each child `r`: recursively subtract the child's value from `xs r`, then divide the
     block by `α`.

**Interpolation (`sum_eval_roots`).** For a polynomial `p` of degree `< m` and a primitive `m`-th
root of unity `ω`, `Σ_{i<m} p(ωⁱ) = m · p(0)`. Along the line `z ↦ z·x + v`, the extension `f̃` has
degree `≤ d·b`. So the `m` rounds together add exactly `c · f̃(v) = c · f(v)` to `y`, whatever
garbage `x` the scratch blocks held.

**Theorem (`add_spec`).** If `d·b < m` and `ω` is a primitive `m`-th root of unity, then
`add t c y xs M = M` with `c · val t` added to block `y`. This holds for **every** memory `M`.

Unlike catalytic Savitch (`Catalytic.run_P`), the result carries no garbage at all.

**Space (`cmLocal`, `cmGlobal`).** Each recursion level stores the pair `(i, r)` and a phase, so
the local space is `h · (log m + log d + 2)`. The global space is the `d + 1` blocks:
`(d + 1) · b · log |F|`. Taking `|F| ≈ d·b`, this is `O(d·b·log(d·b) + h·log(d·b))`. That is the
Cook–Mertz bound, up to their final low-degree refinement, which removes the `log(d·b)` from the
global term.
-/

namespace Automata.Catalytic.CookMertz

open Polynomial Finset

/-! ## Trees -/

/-- A tree with fan-in `d` and `b`-bit values. -/
inductive Tree (d b : ℕ) where
  /-- A leaf with its value. -/
  | leaf (v : Fin b → Bool)
  /-- An inner node: a function of the children's values, and the children. -/
  | node (f : (Fin d → Fin b → Bool) → Fin b → Bool) (ch : Fin d → Tree d b)

variable {d b : ℕ}

/-- The value of a tree. -/
def Tree.val : Tree d b → Fin b → Bool
  | .leaf v => v
  | .node f ch => f fun r => (ch r).val

/-- The height of a tree. -/
def Tree.height : Tree d b → ℕ
  | .leaf _ => 0
  | .node _ ch => (Finset.univ.sup fun r => (ch r).height) + 1

variable {F : Type*} [Field F]

/-- A bit vector read in `F`. -/
def toF (v : Fin b → Bool) : Fin b → F := fun j => if v j then 1 else 0

/-! ## Multilinear extensions and the interpolation identity -/

section Ext

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The multilinear indicator polynomial of the point `a`. -/
def chi (a : ι → Bool) (X : ι → F) : F := ∏ i, if a i then X i else 1 - X i

/-- The multilinear extension of a Boolean function. -/
def ext (g : (ι → Bool) → Bool) (X : ι → F) : F :=
  ∑ a, (if g a then (1 : F) else 0) * chi a X

omit [DecidableEq ι] in
theorem chi_bool (a v : ι → Bool) :
    chi a (fun i => if v i then (1 : F) else 0) = if a = v then 1 else 0 := by
  unfold chi
  split_ifs with h
  · subst h; exact Finset.prod_eq_one fun i _ => by cases h : a i <;> simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by cases ha : a i <;> cases hv : v i <;> simp_all)

/-- On Boolean points, the extension agrees with the function. -/
theorem ext_bool (g : (ι → Bool) → Bool) (v : ι → Bool) :
    ext g (fun i => if v i then (1 : F) else 0) = if g v then 1 else 0 := by
  simp only [ext, chi_bool, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- The indicator polynomial restricted to the line `z ↦ z·x + v`. -/
noncomputable def lineChi (a : ι → Bool) (x v : ι → F) : F[X] :=
  ∏ i, if a i then C (x i) * X + C (v i) else 1 - (C (x i) * X + C (v i))

omit [DecidableEq ι] in
theorem eval_lineChi (a : ι → Bool) (x v : ι → F) (z : F) :
    (lineChi a x v).eval z = chi a (fun i => z * x i + v i) := by
  simp only [lineChi, chi, eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp <;> ring

omit [DecidableEq ι] in
theorem natDegree_lineChi (a : ι → Bool) (x v : ι → F) :
    (lineChi a x v).natDegree ≤ Fintype.card ι := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (if a i then C (x i) * X + C (v i) else 1 - (C (x i) * X + C (v i))).natDegree
      ≤ ∑ _i : ι, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · exact natDegree_linear_le
        · refine (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_linear_le)
    _ = Fintype.card ι := by simp

/-- The extension restricted to a line is a polynomial of degree `≤ |ι|`. -/
noncomputable def lineExt (g : (ι → Bool) → Bool) (x v : ι → F) : F[X] :=
  ∑ a, C (if g a then (1 : F) else 0) * lineChi a x v

theorem eval_lineExt (g : (ι → Bool) → Bool) (x v : ι → F) (z : F) :
    (lineExt g x v).eval z = ext g (fun i => z * x i + v i) := by
  simp only [lineExt, ext, eval_finsetSum, eval_mul, eval_C, eval_lineChi]

theorem natDegree_lineExt (g : (ι → Bool) → Bool) (x v : ι → F) :
    (lineExt g x v).natDegree ≤ Fintype.card ι := by
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun a _ => ?_)
  exact (natDegree_C_mul_le _ _).trans (natDegree_lineChi a x v)

end Ext

/-- **Interpolation at the roots of unity.** For a primitive `m`-th root of unity `ω` and a
polynomial `p` of degree `< m`: `Σ_{i<m} p(ωⁱ) = m · p(0)`. -/
theorem sum_eval_roots {ω : F} {m : ℕ} (hω : IsPrimitiveRoot ω m) {p : F[X]}
    (hp : p.natDegree < m) : ∑ i ∈ range m, p.eval (ω ^ i) = m * p.eval 0 := by
  rw [← coeff_zero_eq_eval_zero]
  simp only [eval_eq_sum_range' hp]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single 0]
  · simp [mul_comm]
  · intro k hk hk0
    rw [← Finset.mul_sum]
    have hsum : ∑ i ∈ range m, (ω ^ i) ^ k = 0 := by
      have hx : ω ^ k ≠ 1 := hω.pow_ne_one_of_pos_of_lt hk0 (Finset.mem_range.mp hk)
      have hxm : (ω ^ k) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      simp_rw [← pow_mul, mul_comm _ k, pow_mul]
      rw [geom_sum_eq hx, hxm, sub_self, zero_div]
    rw [hsum, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp at hp
      · exact hm)) h

/-! ## The register procedure -/

variable {B : Type*} [DecidableEq B]

/-- Global storage: blocks of `b` registers over `F`. -/
abbrev Mem (F B : Type*) (b : ℕ) := B → Fin b → F

/-- The node's extension, one coordinate per output bit: `f̃(X) j`. -/
def Ftil (f : (Fin d → Fin b → Bool) → Fin b → Bool) (X : Fin d → Fin b → F) : Fin b → F :=
  fun j => ext (ι := Fin d × Fin b) (fun a => f (fun r k => a (r, k)) j) (fun p => X p.1 p.2)

/-- Multiply one block by `α`. -/
def scale (blk : B) (α : F) (M : Mem F B b) : Mem F B b := Function.update M blk (α • M blk)

variable (m : ℕ)

/-- One interpolation round at `α = ωⁱ`, given the children's procedures. -/
def round (f : (Fin d → Fin b → Bool) → Fin b → Bool)
    (child : Fin d → F → B → (Fin d → B) → Mem F B b → Mem F B b)
    (c : F) (y : B) (xs : Fin d → B) (α : F) (M : Mem F B b) : Mem F B b :=
  let M1 := (List.finRange d).foldl
    (fun M r => child r 1 (xs r) (Function.update xs r y) (scale (xs r) α M)) M
  let M2 := Function.update M1 y (M1 y + (c * (m : F)⁻¹) • Ftil f fun r => M1 (xs r))
  (List.finRange d).reverse.foldl
    (fun M r => scale (xs r) α⁻¹ (child r (-1) (xs r) (Function.update xs r y) M)) M2

variable (ω : F)

/-- **The Cook–Mertz procedure.** It adds `c · val t` to block `y`, using the blocks `xs` as
scratch. -/
def add : Tree d b → F → B → (Fin d → B) → Mem F B b → Mem F B b
  | .leaf v, c, y, _, M => Function.update M y (M y + c • toF v)
  | .node f ch, c, y, xs, M =>
    (List.range m).foldl (fun M i => round m f (fun r => add (ch r)) c y xs (ω ^ i) M) M

/-- Admissible blocks: the scratch blocks are distinct and differ from the target. -/
def Good (y : B) (xs : Fin d → B) : Prop := Function.Injective xs ∧ ∀ r, xs r ≠ y

omit [DecidableEq B] in
theorem good_child {y : B} {xs : Fin d → B} (h : Good y xs) (r : Fin d) :
    Good (xs r) (Function.update xs r y) := by
  refine ⟨fun r₁ r₂ he => ?_, fun r' => ?_⟩
  · by_cases h1 : r₁ = r <;> by_cases h2 : r₂ = r
    · rw [h1, h2]
    · subst h1
      rw [Function.update_self, Function.update_of_ne h2] at he
      exact absurd he.symm (h.2 r₂)
    · subst h2
      rw [Function.update_self, Function.update_of_ne h1] at he
      exact absurd he (h.2 r₁)
    · rw [Function.update_of_ne h1, Function.update_of_ne h2] at he; exact h.1 he
  · by_cases hr : r' = r
    · subst hr; simp only [Function.update_self]; exact (h.2 r').symm
    · rw [Function.update_of_ne hr]; exact fun he => hr (h.1 he)

omit [Field F] in
/-- Steps that each rewrite one distinct block, as a function of that block only, act in
parallel. -/
theorem foldl_par {ι : Type*} (blk : ι → B) (g : ι → (Fin b → F) → Fin b → F) :
    ∀ (l : List ι), (l.map blk).Nodup → ∀ M : Mem F B b,
      (∀ r ∈ l, l.foldl (fun M r => Function.update M (blk r) (g r (M (blk r)))) M (blk r) =
        g r (M (blk r))) ∧
      (∀ c ∉ l.map blk, l.foldl (fun M r => Function.update M (blk r) (g r (M (blk r)))) M c =
        M c)
  | [], _, _ => ⟨by simp, by simp⟩
  | r₀ :: l, hl, M => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
    obtain ⟨hr₀, hl⟩ := hl
    obtain ⟨ih1, ih2⟩ := foldl_par blk g l (by simpa using hl)
      (Function.update M (blk r₀) (g r₀ (M (blk r₀))))
    simp only [List.foldl_cons]
    refine ⟨fun r hr => ?_, fun c hc => ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · rw [ih2 _ (by simpa [List.mem_map] using hr₀), Function.update_self]
      · rw [ih1 r hr, Function.update_of_ne]
        exact fun he => hr₀ ⟨r, hr, he⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hc
      rw [ih2 c hc.2, Function.update_of_ne hc.1]

/-- **One round is clean.** With children that add their values exactly, a round adds
`c · m⁻¹ · f̃(α·x + w)` to `y` and restores every scratch block. -/
theorem round_spec (f : (Fin d → Fin b → Bool) → Fin b → Bool)
    (child : Fin d → F → B → (Fin d → B) → Mem F B b → Mem F B b) (w : Fin d → Fin b → F)
    (hch : ∀ r c' y' xs', Good y' xs' → ∀ M : Mem F B b,
      child r c' y' xs' M = Function.update M y' (M y' + c' • w r))
    (c : F) {y : B} {xs : Fin d → B} (hg : Good y xs) {α : F} (hα : α ≠ 0) (M : Mem F B b) :
    round m f child c y xs α M =
      Function.update M y (M y + (c * (m : F)⁻¹) • Ftil f fun r => α • M (xs r) + w r) := by
  have hnd : ((List.finRange d).map xs).Nodup := (List.nodup_finRange d).map hg.1
  have hnd' : ((List.finRange d).reverse.map xs).Nodup := by
    rw [List.map_reverse]; exact List.nodup_reverse.mpr hnd
  have hy : y ∉ (List.finRange d).map xs := by
    simp only [List.mem_map, not_exists, not_and]; exact fun r _ => hg.2 r
  have hy' : y ∉ (List.finRange d).reverse.map xs := by
    simpa [List.map_reverse] using hy
  -- phase 1, in parallel form
  have e1 : (fun M r => child r 1 (xs r) (Function.update xs r y) (scale (xs r) α M)) =
      fun (M : Mem F B b) r => Function.update M (xs r) (α • M (xs r) + w r) := by
    funext M r
    rw [hch r 1 _ _ (good_child hg r), one_smul]
    simp [scale]
  have e3 : (fun M r => scale (xs r) α⁻¹ (child r (-1) (xs r) (Function.update xs r y) M)) =
      fun (M : Mem F B b) r => Function.update M (xs r) (α⁻¹ • (M (xs r) - w r)) := by
    funext M r
    rw [hch r (-1) _ _ (good_child hg r)]
    simp [scale, neg_smul, sub_eq_add_neg]
  simp only [round, e1, e3]
  set M1 := (List.finRange d).foldl
    (fun (M : Mem F B b) r => Function.update M (xs r) (α • M (xs r) + w r)) M
  obtain ⟨p1, q1⟩ := foldl_par xs (fun r v => α • v + w r) _ hnd M
  have hM1 : ∀ r, M1 (xs r) = α • M (xs r) + w r := fun r => p1 r (List.mem_finRange r)
  set M2 := Function.update M1 y (M1 y + (c * (m : F)⁻¹) • Ftil f fun r => M1 (xs r))
  obtain ⟨p3, q3⟩ := foldl_par xs (fun r v => α⁻¹ • (v - w r)) _ hnd' M2
  funext c'
  by_cases hc : ∃ r, xs r = c'
  · obtain ⟨r, rfl⟩ := hc
    rw [p3 r (by simp), show M2 (xs r) = M1 (xs r) from Function.update_of_ne (hg.2 r) _ _,
      Function.update_of_ne (hg.2 r), hM1,
      add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hα, one_smul]
  · have hc' : c' ∉ (List.finRange d).reverse.map xs := by simpa using hc
    have hc1 : c' ∉ (List.finRange d).map xs := by simpa using hc
    rw [q3 c' hc']
    by_cases hcy : c' = y
    · subst hcy
      have h1 : M1 c' = M c' := q1 c' hc1
      simp only [M2, Function.update_self, h1, hM1]
    · have h1 : M1 c' = M c' := q1 c' hc1
      simp only [M2, Function.update_of_ne hcy, h1]

/-- The extension of the node function, summed over the `m` rounds, gives the node's value. -/
theorem sum_Ftil (f : (Fin d → Fin b → Bool) → Fin b → Bool) {ω : F}
    (hω : IsPrimitiveRoot ω m) (hdeg : d * b < m) (x : Fin d → Fin b → F)
    (vals : Fin d → Fin b → Bool) :
    ∑ i ∈ range m, Ftil f (fun r => ω ^ i • x r + toF (vals r)) =
      (m : F) • toF (f vals) := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  set g : (Fin d × Fin b → Bool) → Bool := fun a => f (fun r k => a (r, k)) j
  have hline : ∀ z : F, Ftil f (fun r => z • x r + toF (vals r)) j =
      (lineExt g (fun p => x p.1 p.2) (fun p => toF (vals p.1) p.2)).eval z := by
    intro z; rw [eval_lineExt]; rfl
  simp only [hline]
  rw [sum_eval_roots hω ((natDegree_lineExt _ _ _).trans_lt (by simpa using hdeg)),
    eval_lineExt]
  simp only [zero_mul, zero_add, toF]
  rw [ext_bool g (fun p => vals p.1 p.2)]

/-- **Correctness of the Cook–Mertz procedure.** For every memory `M`, `add t c y xs M` is `M`
with `c · val t` added to block `y`, and every other block is restored exactly. -/
theorem add_spec (hω : IsPrimitiveRoot ω m) (hm : (m : F) ≠ 0) (hdeg : d * b < m)
    (t : Tree d b) : ∀ (c : F) (y : B) (xs : Fin d → B), Good y xs → ∀ M : Mem F B b,
      add m ω t c y xs M = Function.update M y (M y + c • toF t.val) := by
  induction t with
  | leaf v => intro c y xs _ M; rfl
  | node f ch ih =>
    intro c y xs hg M
    have hω0 : ω ≠ 0 := hω.ne_zero (by rintro rfl; simp at hm)
    -- every round has the clean form
    have hr : ∀ (i : ℕ) (M' : Mem F B b), (∀ r, M' (xs r) = M (xs r)) →
        round m f (fun r => add m ω (ch r)) c y xs (ω ^ i) M' =
          Function.update M' y (M' y + (c * (m : F)⁻¹) •
            Ftil f fun r => ω ^ i • M (xs r) + toF (ch r).val) := by
      intro i M' hM'
      rw [round_spec m f _ (fun r => toF (ch r).val)
        (fun r c' y' xs' hg' M'' => ih r c' y' xs' hg' M'') c hg (pow_ne_zero _ hω0)]
      simp only [hM']
    -- iterate the rounds
    have key : ∀ (l : List ℕ), l.Nodup → ∀ M' : Mem F B b, (∀ r, M' (xs r) = M (xs r)) →
        l.foldl (fun M' i => round m f (fun r => add m ω (ch r)) c y xs (ω ^ i) M') M' =
          Function.update M' y (M' y + ∑ i ∈ l.toFinset, (c * (m : F)⁻¹) •
            Ftil f fun r => ω ^ i • M (xs r) + toF (ch r).val) := by
      intro l
      induction l with
      | nil => intro _ M' _; simp
      | cons i l ihl =>
        intro hnd M' hM'
        have hi : i ∉ l := (List.nodup_cons.mp hnd).1
        simp only [List.foldl_cons]
        rw [hr i M' hM', ihl (List.nodup_cons.mp hnd).2 _ (fun r => by
          rw [Function.update_of_ne (hg.2 r)]; exact hM' r)]
        simp only [Function.update_self, Function.update_idem, List.toFinset_cons]
        rw [Finset.sum_insert (by simpa using hi), add_assoc]
    change (List.range m).foldl _ M = _
    rw [key _ (List.nodup_range) M (fun _ => rfl), List.toFinset_range, ← Finset.smul_sum,
      sum_Ftil m f hω hdeg, smul_smul, mul_assoc, inv_mul_cancel₀ hm, mul_one]
    rfl

/-- **From any starting memory.** In particular, on an all-zero memory the target block ends
holding exactly the root value. -/
theorem add_zero_mem (hω : IsPrimitiveRoot ω m) (hm : (m : F) ≠ 0) (hdeg : d * b < m)
    (t : Tree d b) {y : B} {xs : Fin d → B} (hg : Good y xs) :
    add m ω t 1 y xs 0 y = toF t.val := by
  rw [add_spec m ω hω hm hdeg t 1 y xs hg 0]
  simp

/-! ## Space accounting

Local storage, per recursion level: the round `i < m`, the child `r < d`, and a phase bit pair.
Global storage: `d + 1` blocks of `b` field elements. -/

/-- Local bits: `h` levels of `(⌈log₂ m⌉ + ⌈log₂ d⌉ + 2)`. -/
def cmLocal (h m d : ℕ) : ℕ := h * (Nat.clog 2 m + Nat.clog 2 d + 2)

/-- Global bits: `(d + 1)·b` registers of `⌈log₂ |F|⌉` bits. -/
def cmGlobal (d b logF : ℕ) : ℕ := (d + 1) * b * logF

/-- With `m ≤ 2(d·b + 1)` and `log |F| ≤ log m + 1`, the total is
`O(h·log(d·b) + d·b·log(d·b))`. -/
theorem cm_space (h d b : ℕ) (hb : 0 < b) :
    let m := 2 * (d * b + 1)
    cmLocal h m d + cmGlobal d b (Nat.clog 2 m + 1) ≤
      (h + (d + 1) * b) * (2 * Nat.clog 2 m + 3) := by
  intro m
  have hdm : d ≤ m := by simp only [m]; nlinarith
  have hd : Nat.clog 2 d ≤ Nat.clog 2 m := Nat.clog_mono_right _ hdm
  simp only [cmLocal, cmGlobal]
  have e1 : h * (Nat.clog 2 m + Nat.clog 2 d + 2) ≤ h * (2 * Nat.clog 2 m + 3) :=
    Nat.mul_le_mul_left h (by omega)
  have e2 : (d + 1) * b * (Nat.clog 2 m + 1) ≤ (d + 1) * b * (2 * Nat.clog 2 m + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  calc _ ≤ h * (2 * Nat.clog 2 m + 3) + (d + 1) * b * (2 * Nat.clog 2 m + 3) := by omega
    _ = _ := by ring

/-! ## Sanity check

Over `ZMod 7`, `ω = 3` is a primitive 6th root of unity, and `d·b = 4 < 6`. The memory below holds
arbitrary values. After the procedure, the target holds its old value plus the XOR of the two
leaves, and every other block is restored. -/

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- XOR of two 2-bit leaves. -/
def tXor : Tree 2 2 :=
  .node (fun v j => xor (v 0 j) (v 1 j)) ![.leaf ![true, false], .leaf ![true, true]]

/-- An arbitrary-looking starting memory with three blocks. -/
def memX : Mem (ZMod 7) (Fin 3) 2 := fun bl j => (bl.val + 2 * j.val + 1 : ZMod 7)

example : add 6 (3 : ZMod 7) tXor 1 0 ![1, 2] memX =
    Function.update memX 0 (memX 0 + toF ![false, true]) := by
  decide +kernel

end Automata.Catalytic.CookMertz
