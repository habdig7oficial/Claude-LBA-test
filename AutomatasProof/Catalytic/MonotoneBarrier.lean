/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Catalytic.CookMertz
import CslibFrontier.Computability.Circuit.Monotone.STConnectivity

/-!
# D3: the monotone barrier for Cook–Mertz trees (via Karchmer–Wigderson)

A **Boolean tree program** `BTree d n` reads the input bits `x : Fin n → Bool`. Its leaves are
input bits or constants, and each inner node applies a function `g : {0,1}^d → {0,1}` to its `d`
children. Fixing the input gives a Cook–Mertz tree (`BTree.inst`, with `inst_val` and
`inst_height`), so every such program can be run by `CookMertz.add`.

**Unfolding (`exists_formula`).** Suppose every node function has a *monotone* formula of depth
`≤ δ`, counting AND and OR gates and letting constants be free (`NodeDepth δ`). Substituting the
children's formulas into each node's formula (`Formula.bind`) gives a monotone formula for the
whole program, of depth `≤ height · δ`.

**Barrier (`kw_tree`).** Take a monotone tree program on the edge bits of an `N`-vertex graph that
decides undirected `s`–`t` connectivity. By Karchmer–Wigderson, as formalized in `cslib-frontier`
(`Monotone.sq_log_le_mul_eformulaDepth_stConnectivity_add`):

  `(log₂ N)² ≤ 128 · height · δ + 4096`.

**For Cook–Mertz (`cm_monotone_barrier`).** If the node functions have depth `≤ ⌈log₂ d⌉ + 1`, as
Savitch's OR-of-ANDs does, then the local storage of Cook–Mertz, `cmLocal`, already satisfies
`(log₂ N)² ≤ 128 · cmLocal + 4096`. On LBA configuration graphs, `log₂ N = Θ(n)`, so the local
storage is `Ω(n²)`: no monotone, log-depth-node tree beats Savitch.

**Scope.** The barrier is for trees that read the graph as a black box of edge bits and combine
them monotonically. Directed reachability restricts to undirected inputs by symmetric
substitution, so it covers directed trees too (not formalized). It says nothing about
non-monotone node functions, such as counting with subtraction, or about trees that exploit how
LBA configuration graphs are built.
-/

namespace Automata.Catalytic.Barrier

open Cslib Cslib.Circuits Cslib.Circuits.Monotone Cslib.BitString.Graph

/-- A Boolean tree program with fan-in `d` over input bits `Fin n`. -/
inductive BTree (d n : ℕ) where
  /-- Read an input bit. -/
  | var (i : Fin n)
  /-- A constant. -/
  | const (c : Bool)
  /-- Apply `g` to the children's values. -/
  | node (g : (Fin d → Bool) → Bool) (ch : Fin d → BTree d n)

variable {d n : ℕ}

/-- The value of a tree program on an input. -/
def BTree.eval (x : Fin n → Bool) : BTree d n → Bool
  | .var i => x i
  | .const c => c
  | .node g ch => g fun r => (ch r).eval x

/-- The height of a tree program. -/
def BTree.height : BTree d n → ℕ
  | .var _ => 0
  | .const _ => 0
  | .node _ ch => (Finset.univ.sup fun r => (ch r).height) + 1

/-- Every node function has a monotone formula of depth `≤ δ`. -/
def BTree.NodeDepth (δ : ℕ) : BTree d n → Prop
  | .var _ => True
  | .const _ => True
  | .node g ch =>
    (∃ F : Formula signature d, F.Computes interpretation g ∧ F.depthWith binaryCost ≤ δ) ∧
      ∀ r, (ch r).NodeDepth δ

/-- Fixing the input turns a tree program into a Cook–Mertz tree with `1`-bit values. -/
def BTree.inst (x : Fin n → Bool) : BTree d n → CookMertz.Tree d 1
  | .var i => .leaf fun _ => x i
  | .const c => .leaf fun _ => c
  | .node g ch => .node (fun vals _ => g fun r => vals r 0) fun r => (ch r).inst x

theorem BTree.inst_val (x : Fin n → Bool) (t : BTree d n) : (t.inst x).val 0 = t.eval x := by
  induction t with
  | var i => rfl
  | const c => rfl
  | node g ch ih => simp only [BTree.inst, CookMertz.Tree.val, BTree.eval, ih]

theorem BTree.inst_height (x : Fin n → Bool) (t : BTree d n) :
    (t.inst x).height = t.height := by
  induction t with
  | var i => rfl
  | const c => rfl
  | node g ch ih => simp only [BTree.inst, CookMertz.Tree.height, BTree.height, ih]

/-- Substituting formulas of weighted depth `≤ c` raises the weighted depth by at most `c`. -/
theorem depthWith_bind_le {σ : Signature} {m : ℕ} (cost : σ.Op → ℕ) {s : Fin n → Formula σ m}
    {c : ℕ} (hs : ∀ i, (s i).depthWith cost ≤ c) (F : Formula σ n) :
    (F.bind s).depthWith cost ≤ F.depthWith cost + c := by
  induction F with
  | input i => simpa using hs i
  | gate op args ih =>
    rw [Formula.gate_bind, Formula.depthWith_gate, Formula.depthWith_gate]
    have : (Finset.univ.sup fun j => ((args j).bind s).depthWith cost) ≤
        (Finset.univ.sup fun j => (args j).depthWith cost) + c :=
      Finset.sup_le fun j _ => (ih j).trans (Nat.add_le_add_right
        (Finset.le_sup (f := fun j => (args j).depthWith cost) (Finset.mem_univ j)) c)
    omega

/-- **Unfolding.** A tree program whose nodes have monotone formulas of depth `≤ δ` is computed
by a monotone formula of depth `≤ height · δ`. -/
theorem exists_formula (δ : ℕ) (t : BTree d n) (h : t.NodeDepth δ) :
    ∃ F : Formula signature n, F.Computes interpretation (fun x => t.eval x) ∧
      F.depthWith binaryCost ≤ t.height * δ := by
  induction t with
  | var i => exact ⟨.input i, fun _ => rfl, by simp⟩
  | const c =>
    refine ⟨.gate (.const c) Fin.elim0, fun _ => rfl, ?_⟩
    simp [Formula.depthWith_gate, binaryCost, BTree.height]
  | node g ch ih =>
    obtain ⟨⟨Fg, hFg, hdg⟩, hch⟩ := h
    choose Fs hFs hds using fun r => ih r (hch r)
    refine ⟨Fg.bind Fs, fun x => ?_, ?_⟩
    · rw [Formula.eval_bind, hFg]
      simp only [BTree.eval]
      congr 1; funext r; exact hFs r x
    · set H := Finset.univ.sup fun r => (ch r).height
      have hle : ∀ r, (Fs r).depthWith binaryCost ≤ H * δ := fun r =>
        (hds r).trans (Nat.mul_le_mul_right δ
          (Finset.le_sup (f := fun r => (ch r).height) (Finset.mem_univ r)))
      calc (Fg.bind Fs).depthWith binaryCost ≤ Fg.depthWith binaryCost + H * δ :=
            depthWith_bind_le binaryCost hle Fg
        _ ≤ δ + H * δ := Nat.add_le_add_right hdg _
        _ = BTree.height (.node g ch) * δ := by simp only [BTree.height, H]; ring

/-- **The Karchmer–Wigderson barrier for tree programs.** A monotone tree program that decides
`s`–`t` connectivity on `N` vertices, with node formulas of depth `≤ δ`, has
`(log₂ N)² ≤ 128 · height · δ + 4096`. -/
theorem kw_tree {N : ℕ} {s t : Fin N} (hst : s ≠ t) (δ : ℕ) (T : BTree d (edgeCount N))
    (hT : ∀ x, T.eval x = stConnectivity s t x) (hδ : T.NodeDepth δ) :
    Nat.log 2 N ^ 2 ≤ 2 ^ 7 * (T.height * δ) + 2 ^ 12 := by
  obtain ⟨F, hF, hd⟩ := exists_formula δ T hδ
  have hc : F.Computes interpretation (stConnectivity s t) := fun x => (hF x).trans (hT x)
  have h1 : eformulaDepth (stConnectivity s t) ≤ (T.height * δ : ℕ) :=
    (Formula.minDepthWith_le hc).trans (by exact_mod_cast hd)
  have h2 := sq_log_le_mul_eformulaDepth_stConnectivity_add hst
  have h3 : ((Nat.log 2 N ^ 2 : ℕ) : ℕ∞) ≤ 2 ^ 7 * ((T.height * δ : ℕ) : ℕ∞) + 2 ^ 12 :=
    h2.trans (by gcongr)
  exact_mod_cast h3

/-- **Cook–Mertz on monotone, Savitch-shaped trees needs `Ω(log² N)` local storage.** If every
node function has a monotone formula of depth `≤ ⌈log₂ d⌉ + 1` (as `OR_w (a_w ∧ b_w)` does), then
for every round count `m`, `(log₂ N)² ≤ 128 · cmLocal height m d + 4096`. -/
theorem cm_monotone_barrier {N : ℕ} {s t : Fin N} (hst : s ≠ t) (T : BTree d (edgeCount N))
    (hT : ∀ x, T.eval x = stConnectivity s t x) (hδ : T.NodeDepth (Nat.clog 2 d + 1)) (m : ℕ) :
    Nat.log 2 N ^ 2 ≤ 2 ^ 7 * CookMertz.cmLocal T.height m d + 2 ^ 12 := by
  have h := kw_tree hst _ T hT hδ
  have : T.height * (Nat.clog 2 d + 1) ≤ CookMertz.cmLocal T.height m d :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end Automata.Catalytic.Barrier
