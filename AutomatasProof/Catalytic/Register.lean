/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel

/-!
# C1: catalytic Savitch, the algebraic core

This file covers the register-program core of the catalytic Savitch algorithm (Edenhofer 2026,
arXiv 2602.21088, case `k = 1`; independently Chmel–Dudeja–Koucký–Mertz–Rajgopal). The model is
the transparent register programs of Buhrman–Cleve–Koucký–Loff–Speelman.

**Memory.** Memory is a family of *blocks* `x : ℕ → V → R`. Each block holds one register per
vertex, with values in a commutative ring `R`. Block `0` is the input `U`, block `1` is the
output, and block `i + 2` is the scratch block of level `i`. All of it is *borrowed*: it starts
with arbitrary contents and must be given back unchanged.

**Instruction.** An instruction `⟨b, a, c⟩` performs `x b += c · (x a ᵥ* A)`, where `A` is the
adjacency matrix. A catalytic machine runs it edge by edge with `O(log |V|)` workspace, since it
never reads the block it writes.

**Programs.** `P 0 a b` is the single instruction `b += a·A`. `P (d+1) a b` runs three phases,
using the fresh block `w = d + 2`:
1. `P d a w`;
2. `P d w b`;
3. the inverse of `P d a w`.

**Theorem (`run_P`).** `P d a b` changes only block `b`. The amount it adds to `b` is
`x a ᵥ* A^(2^d)` plus *garbage*, and the garbage depends only on the scratch blocks.

**Corollary (`test_spec`).** Two runs, on `x` and on `x + e_s` in block `0`, recover the entry
`(A^(2^d)) s t` from **any** initial memory, and restore the memory exactly. Ordinary space has
no counterpart to this: Savitch's recursion needs `log` many stored vertices, while here the
recursion stack is `d` bits of phase, and the stored vertices live in borrowed memory that is
given back.
-/

namespace Automata.Catalytic

open Matrix

variable {R : Type*} [CommRing R] {V : Type*} [Fintype V]

/-- Borrowed memory: blocks of registers, one register per vertex. -/
abbrev Mem (R V : Type*) := ℕ → V → R

/-- A register instruction `dst += c · (src ᵥ* A)`. -/
structure Op (R : Type*) where
  /-- The block that is written. -/
  dst : ℕ
  /-- The block that is read. -/
  src : ℕ
  /-- The coefficient (`±1` in the programs below). -/
  c : R

variable (A : Matrix V V R)

/-- Execute one instruction. -/
def Op.exec (o : Op R) (x : Mem R V) : Mem R V :=
  Function.update x o.dst (x o.dst + o.c • (x o.src ᵥ* A))

/-- Execute a program, left to right. -/
def run : List (Op R) → Mem R V → Mem R V
  | [], x => x
  | o :: P, x => run P (o.exec A x)

/-- The same instruction with its coefficient negated. -/
def Op.neg (o : Op R) : Op R := ⟨o.dst, o.src, -o.c⟩

/-- The inverse program: reversed, with negated coefficients. -/
def inv (P : List (Op R)) : List (Op R) := (P.map Op.neg).reverse

/-- A program is well formed when no instruction reads the block it writes. -/
def WF (P : List (Op R)) : Prop := ∀ o ∈ P, o.dst ≠ o.src

theorem run_append (P Q : List (Op R)) (x : Mem R V) :
    run A (P ++ Q) x = run A Q (run A P x) := by
  induction P generalizing x with
  | nil => rfl
  | cons o P ih => exact ih _

theorem exec_ne (o : Op R) (x : Mem R V) {c : ℕ} (hc : c ≠ o.dst) : o.exec A x c = x c :=
  Function.update_of_ne hc _ _

theorem exec_neg (o : Op R) (h : o.dst ≠ o.src) (x : Mem R V) :
    o.neg.exec A (o.exec A x) = x := by
  have hs : o.exec A x o.src = x o.src := exec_ne A o x (Ne.symm h)
  simp only [Op.exec, Op.neg] at hs ⊢
  rw [hs, Function.update_idem, Function.update_self, neg_smul, add_neg_cancel_right,
    Function.update_eq_self]

theorem run_inv (P : List (Op R)) (hP : WF P) (x : Mem R V) :
    run A (inv P) (run A P x) = x := by
  induction P generalizing x with
  | nil => rfl
  | cons o P ih =>
    have hP' : WF P := fun o' h => hP o' (List.mem_cons_of_mem _ h)
    simp only [inv, List.map_cons, List.reverse_cons]
    rw [run_append]
    change run A [o.neg] (run A (inv P) (run A P (o.exec A x))) = x
    rw [ih hP']
    exact exec_neg A o (hP o (List.mem_cons_self ..)) x

theorem wf_inv {P : List (Op R)} (hP : WF P) : WF (inv P) := by
  intro o ho
  simp only [inv, List.mem_reverse, List.mem_map] at ho
  obtain ⟨o', h', rfl⟩ := ho
  exact hP o' h'

/-- The catalytic Savitch program: it adds walks of length `2^d` from block `a` into block `b`,
using scratch blocks `2, …, d + 1`. -/
def P : ℕ → ℕ → ℕ → List (Op R)
  | 0, a, b => [⟨b, a, 1⟩]
  | d + 1, a, b => P d a (d + 2) ++ P d (d + 2) b ++ inv (P d a (d + 2))

/-- Blocks `a`, `b` may be used by `P d`: they are distinct and are not its scratch blocks. -/
def Adm (d a b : ℕ) : Prop := a ≠ b ∧ ∀ i < d, a ≠ i + 2 ∧ b ≠ i + 2

theorem wf_P (d : ℕ) : ∀ a b, Adm d a b → WF (P (R := R) d a b) := by
  induction d with
  | zero =>
    intro a b h o ho
    simp only [P, List.mem_singleton] at ho
    subst ho; exact Ne.symm h.1
  | succ d ih =>
    intro a b h
    have h1 : Adm d a (d + 2) :=
      ⟨(h.2 d (by omega)).1, fun i hi => ⟨(h.2 i (by omega)).1, by omega⟩⟩
    have h2 : Adm d (d + 2) b :=
      ⟨Ne.symm (h.2 d (by omega)).2, fun i hi => ⟨by omega, (h.2 i (by omega)).2⟩⟩
    intro o ho
    simp only [P, List.mem_append] at ho
    rcases ho with (ho | ho) | ho
    · exact ih _ _ h1 o ho
    · exact ih _ _ h2 o ho
    · exact wf_inv (ih _ _ h1) o ho

/-- **The catalytic Savitch identity.** Run on admissible blocks `a`, `b`, the program `P d a b`:
* leaves every block except `b` unchanged;
* adds to `b` the amount `x a ᵥ* A^(2^d)` plus garbage that depends only on the scratch blocks.
The garbage claim is stated as: two memories that agree on the scratch blocks receive
increments that differ by exactly `(y a - x a) ᵥ* A^(2^d)`. -/
theorem run_P [DecidableEq V] (d : ℕ) : ∀ a b, Adm d a b →
    (∀ x : Mem R V, ∀ c, c ≠ b → run A (P d a b) x c = x c) ∧
    (∀ x y : Mem R V, (∀ i < d, x (i + 2) = y (i + 2)) →
      (run A (P d a b) y b - y b) - (run A (P d a b) x b - x b) =
        (y a - x a) ᵥ* (A ^ (2 ^ d))) := by
  induction d with
  | zero =>
    intro a b _
    refine ⟨fun x c hc => exec_ne A _ x hc, fun x y _ => ?_⟩
    simp only [P, run, Op.exec, Function.update_self, one_smul, pow_zero, pow_one]
    rw [sub_vecMul]; abel
  | succ d ih =>
    intro a b h
    set w := d + 2 with hw
    have h1 : Adm d a w :=
      ⟨(h.2 d (by omega)).1, fun i hi => ⟨(h.2 i (by omega)).1, by omega⟩⟩
    have h2 : Adm d w b :=
      ⟨Ne.symm (h.2 d (by omega)).2, fun i hi => ⟨by omega, (h.2 i (by omega)).2⟩⟩
    obtain ⟨f1, g1⟩ := ih a w h1
    obtain ⟨f2, g2⟩ := ih w b h2
    have wf1 : WF (P (R := R) d a w) := wf_P d a w h1
    have hwb : w ≠ b := h2.1
    have hab : a ≠ b := h.1
    -- The key step: phase 3 undoes phase 1 even though phase 2 has changed block `b`.
    have key : ∀ x : Mem R V,
        run A (P (R := R) (d + 1) a b) x =
          Function.update x b (run A (P d w b) (run A (P d a w) x) b) := by
      intro x
      set x1 := run A (P (R := R) d a w) x
      set x2 := run A (P (R := R) d w b) x1
      set z := Function.update x b (x2 b)
      have hz : run A (P (R := R) d a w) z = x2 := by
        funext c
        by_cases hcb : c = b
        · rw [hcb, f1 z b (Ne.symm hwb)]; simp [z]
        by_cases hcw : c = w
        · rw [hcw]
          have e := g1 x z (fun i hi =>
            (Function.update_of_ne (h.2 i (by omega)).2.symm _ _).symm)
          have za : z a = x a := Function.update_of_ne hab _ _
          have zw : z w = x w := Function.update_of_ne hwb _ _
          rw [za, zw, sub_self, zero_vecMul, sub_eq_zero] at e
          change _ = run A (P d w b) x1 w
          rw [f2 x1 w hwb]
          exact sub_left_injective e
        · rw [f1 z c hcw]
          change Function.update x b (x2 b) c = run A (P d w b) x1 c
          rw [Function.update_of_ne hcb, f2 x1 c hcb]; exact (f1 x c hcw).symm
      change run A (P d a w ++ P d w b ++ inv (P d a w)) x = z
      rw [run_append, run_append]
      change run A (inv (P d a w)) x2 = z
      rw [← hz, run_inv A _ wf1]
    refine ⟨fun x c hc => ?_, fun x y hxy => ?_⟩
    · rw [key]; exact Function.update_of_ne hc _ _
    · rw [key, key, Function.update_self, Function.update_self]
      have hxy' : ∀ i < d, x (i + 2) = y (i + 2) := fun i hi => hxy i (by omega)
      -- phase 1
      have e1 := g1 x y hxy'
      have ew : x w = y w := hxy d (by omega)
      have ew' : run A (P (R := R) d a w) y w - run A (P d a w) x w =
          (y a - x a) ᵥ* A ^ 2 ^ d := by rw [← e1, ew]; abel
      -- phase 2
      have e2 := g2 (run A (P (R := R) d a w) x) (run A (P d a w) y) (fun i hi => by
        rw [f1 x (i + 2) (by omega), f1 y (i + 2) (by omega)]; exact hxy' i hi)
      rw [f1 x b hwb.symm, f1 y b hwb.symm, ew', vecMul_vecMul, ← pow_add] at e2
      rw [e2, pow_succ, mul_two]

/-- The full catalytic test for the pair `(s, t)`, using blocks `0` (input) and `1` (output):
1. run `P` and read the output register `t`;
2. undo the run;
3. add `e_s` to the input block, run `P` again, and read register `t` again;
4. undo the run and subtract `e_s`.
It returns the difference of the two readings together with the final memory. Its only
workspace is one register value and the position in the program. -/
def test [DecidableEq V] (d : ℕ) (s t : V) (x : Mem R V) : R × Mem R V :=
  let Q := P (R := R) d 0 1
  let r := run A Q x 1 t
  let x' := run A (inv Q) (run A Q x)
  let z := Function.update x' 0 (x' 0 + Pi.single s 1)
  let r' := run A Q z 1 t
  let x'' := run A (inv Q) (run A Q z)
  (r' - r, Function.update x'' 0 (x'' 0 - Pi.single s 1))

theorem adm_zero_one (d : ℕ) : Adm d 0 1 := ⟨by omega, fun _ _ => ⟨by omega, by omega⟩⟩

/-- **Catalytic correctness.** From *any* initial memory, `test` returns the entry
`(A^(2^d)) s t` and restores the memory exactly. -/
theorem test_spec [DecidableEq V] (d : ℕ) (s t : V) (x : Mem R V) :
    test A d s t x = ((A ^ (2 ^ d)) s t, x) := by
  have wf := wf_P (R := R) d 0 1 (adm_zero_one d)
  obtain ⟨_, g⟩ := run_P A d 0 1 (adm_zero_one d)
  simp only [test, run_inv A _ wf]
  set z := Function.update x 0 (x 0 + Pi.single s 1)
  refine Prod.ext ?_ ?_
  · have e := g x z (fun i _ => (Function.update_of_ne (by omega) _ _).symm)
    have z1 : z 1 = x 1 := Function.update_of_ne (by omega) _ _
    have z0 : z 0 - x 0 = Pi.single s 1 := by simp [z]
    rw [z1, z0, single_one_vecMul, sub_sub_sub_cancel_right] at e
    exact congrFun e t
  · funext c v
    by_cases hc : c = 0
    · subst hc; simp [z]
    · simp [z, Function.update_of_ne hc]

/-- The difference form: for any `x`, the two runs differ at `(1, t)` by the walk count. -/
theorem diff_eq [DecidableEq V] (d : ℕ) (s t : V) (x : Mem R V) :
    run A (P d 0 1) (Function.update x 0 (x 0 + Pi.single s 1)) 1 t - run A (P d 0 1) x 1 t =
      (A ^ (2 ^ d)) s t := by
  have := congrArg Prod.fst (test_spec A d s t x)
  simpa [test, run_inv A _ (wf_P (R := R) d 0 1 (adm_zero_one d))] using this

end Automata.Catalytic
