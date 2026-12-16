/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card

/-!
# B2 / M3: parse trees and the pumping lemma for context-free grammars

Built on Mathlib's `ContextFreeGrammar` (rules `ContextFreeRule`, derivations `Derives`).

* **Parse trees** `PT` and forests `PF` (mutually inductive), valid for a set of rules
  (`PT.Valid`). A word is in `g.language` iff some valid tree with root `g.initial` yields it
  (`mem_language_iff_tree`).
* **Contexts** `Ctx`: a tree with one hole, to cut and paste subtrees (`fill`).
* **Pumping lemma** (`pumping`, weak form): for every grammar there is `p` such that every word
  `w` of length at least `p` splits as `u v z x y` with `vx ≠ ε` and `u v v z x x y` in the
  language.

The proof needs **no normal form**. Take a valid tree for `w` of *minimal size*. It is tall,
so some nonterminal repeats on a path (`rep`): `t = c[s]` and `s = c₂[s₂]` with the same root.
Pasting `c₂` twice pumps. If `v` and `x` were both empty, `c[s₂]` would be a smaller tree for
the same word. So the argument works for grammars with `ε`-rules and unit rules.
-/

namespace Automata.CFG

open ContextFreeGrammar

variable {T N : Type}

mutual
/-- A parse tree: a terminal leaf, or a nonterminal with a forest of children. -/
inductive PT (T N : Type)
  | leaf (t : T)
  | node (n : N) (f : PF T N)
/-- A forest: a list of parse trees. -/
inductive PF (T N : Type)
  | nil
  | cons (t : PT T N) (f : PF T N)
end

/-- The root symbol. -/
def PT.root : PT T N → Symbol T N
  | .leaf t => .terminal t
  | .node n _ => .nonterminal n

/-- The root symbols of a forest. -/
def PF.roots : PF T N → List (Symbol T N)
  | .nil => []
  | .cons t f => t.root :: f.roots

mutual
/-- The word at the leaves. -/
def PT.yield : PT T N → List T
  | .leaf t => [t]
  | .node _ f => f.yield
/-- The word at the leaves of a forest. -/
def PF.yield : PF T N → List T
  | .nil => []
  | .cons t f => t.yield ++ f.yield
end

mutual
/-- The number of nodes. -/
def PT.size : PT T N → ℕ
  | .leaf _ => 1
  | .node _ f => f.size + 1
/-- The number of nodes of a forest. -/
def PF.size : PF T N → ℕ
  | .nil => 0
  | .cons t f => t.size + f.size
end

mutual
/-- The height (a leaf has height `0`). -/
def PT.height : PT T N → ℕ
  | .leaf _ => 0
  | .node _ f => f.height + 1
/-- The largest height in a forest. -/
def PF.height : PF T N → ℕ
  | .nil => 0
  | .cons t f => max t.height f.height
end

mutual
/-- Every node is an instance of a rule in `R`. -/
def PT.Valid (R : Finset (ContextFreeRule T N)) : PT T N → Prop
  | .leaf _ => True
  | .node n f => ⟨n, f.roots⟩ ∈ R ∧ f.Valid R
/-- Every tree of the forest is valid. -/
def PF.Valid (R : Finset (ContextFreeRule T N)) : PF T N → Prop
  | .nil => True
  | .cons t f => t.Valid R ∧ f.Valid R
end

/-- Concatenation of forests. -/
def PF.app : PF T N → PF T N → PF T N
  | .nil, g => g
  | .cons t f, g => .cons t (f.app g)

/-- The forest of leaves of a word. -/
def leaves : List T → PF T N
  | [] => .nil
  | t :: w => .cons (.leaf t) (leaves w)

section Forest

variable {R : Finset (ContextFreeRule T N)}

theorem PF.roots_app : ∀ f g : PF T N, (f.app g).roots = f.roots ++ g.roots
  | .nil, _ => rfl
  | .cons t f, g => by simp [PF.app, PF.roots, PF.roots_app f g]

theorem PF.yield_app : ∀ f g : PF T N, (f.app g).yield = f.yield ++ g.yield
  | .nil, _ => rfl
  | .cons t f, g => by simp [PF.app, PF.yield, PF.yield_app f g]

theorem PF.size_app : ∀ f g : PF T N, (f.app g).size = f.size + g.size
  | .nil, _ => by simp [PF.app, PF.size]
  | .cons t f, g => by simp [PF.app, PF.size, PF.size_app f g]; omega

theorem PF.valid_app : ∀ f g : PF T N, (f.app g).Valid R ↔ f.Valid R ∧ g.Valid R
  | .nil, _ => by simp [PF.app, PF.Valid]
  | .cons t f, g => by simp [PF.app, PF.Valid, PF.valid_app f g, and_assoc]

theorem leaves_spec (w : List T) :
    (leaves w : PF T N).roots = w.map .terminal ∧ (leaves w : PF T N).yield = w ∧
      (leaves w : PF T N).Valid R := by
  induction w with
  | nil => exact ⟨rfl, rfl, trivial⟩
  | cons t w ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨by simp [leaves, PF.roots, PT.root, h1], by simp [leaves, PF.yield, PT.yield, h2],
      ⟨trivial, h3⟩⟩

/-- Split a forest along its roots. -/
theorem PF.split : ∀ (a b : List (Symbol T N)) (f : PF T N), f.roots = a ++ b →
    ∃ f₁ f₂ : PF T N, f = f₁.app f₂ ∧ f₁.roots = a ∧ f₂.roots = b
  | [], _, f, h => ⟨.nil, f, rfl, rfl, h⟩
  | _ :: _, _, .nil, h => by simp [PF.roots] at h
  | x :: a, b, .cons t f, h => by
    simp only [PF.roots, List.cons_append, List.cons.injEq] at h
    obtain ⟨f₁, f₂, rfl, h1, h2⟩ := PF.split a b f h.2
    exact ⟨.cons t f₁, f₂, rfl, by simp [PF.roots, h.1, h1], h2⟩

end Forest

/-! ## Contexts -/

/-- A tree with one hole. -/
inductive Ctx (T N : Type)
  | hole
  | node (n : N) (l : PF T N) (c : Ctx T N) (r : PF T N)

namespace Ctx

/-- Put a tree in the hole. -/
def fill : Ctx T N → PT T N → PT T N
  | .hole, s => s
  | .node n l c r, s => .node n (l.app (.cons (c.fill s) r))

/-- The root, given the root of what fills the hole. -/
def croot : Ctx T N → Symbol T N → Symbol T N
  | .hole, x => x
  | .node n _ _ _, _ => .nonterminal n

/-- The leaves left of the hole. -/
def cl : Ctx T N → List T
  | .hole => []
  | .node _ l c _ => l.yield ++ c.cl

/-- The leaves right of the hole. -/
def cr : Ctx T N → List T
  | .hole => []
  | .node _ _ c r => c.cr ++ r.yield

/-- The number of nodes outside the hole. -/
def csize : Ctx T N → ℕ
  | .hole => 0
  | .node _ l c r => l.size + c.csize + r.size + 1

/-- Validity, given the root of what fills the hole. -/
def CValid (R : Finset (ContextFreeRule T N)) : Ctx T N → Symbol T N → Prop
  | .hole, _ => True
  | .node n l c r, x => ⟨n, l.roots ++ c.croot x :: r.roots⟩ ∈ R ∧ l.Valid R ∧ r.Valid R ∧
      c.CValid R x

variable {R : Finset (ContextFreeRule T N)}

theorem root_fill : ∀ (c : Ctx T N) (s : PT T N), (c.fill s).root = c.croot s.root
  | .hole, _ => rfl
  | .node _ _ _ _, _ => rfl

theorem croot_eq {c : Ctx T N} (hc : c ≠ .hole) (x y : Symbol T N) : c.croot x = c.croot y := by
  cases c with
  | hole => exact absurd rfl hc
  | node => rfl

theorem yield_fill : ∀ (c : Ctx T N) (s : PT T N), (c.fill s).yield = c.cl ++ s.yield ++ c.cr
  | .hole, s => by simp [fill, cl, cr]
  | .node n l c r, s => by
    simp [fill, cl, cr, PT.yield, PF.yield_app, PF.yield, yield_fill c s]

theorem size_fill : ∀ (c : Ctx T N) (s : PT T N), (c.fill s).size = c.csize + s.size
  | .hole, s => by simp [fill, csize]
  | .node n l c r, s => by
    simp only [fill, csize, PT.size, PF.size_app, PF.size, size_fill c s]; omega

theorem valid_fill : ∀ (c : Ctx T N) (s : PT T N),
    (c.fill s).Valid R ↔ c.CValid R s.root ∧ s.Valid R
  | .hole, s => by simp [fill, CValid]
  | .node n l c r, s => by
    simp only [fill, PT.Valid, PF.roots_app, PF.roots, root_fill, PF.valid_app, PF.Valid,
      valid_fill c s, CValid]
    tauto

theorem csize_pos {c : Ctx T N} (hc : c ≠ .hole) : 0 < c.csize := by
  cases c with
  | hole => exact absurd rfl hc
  | node => simp [csize]

end Ctx

/-! ## Trees and derivations -/

section Deriv

variable {g : ContextFreeGrammar T}

/-- **Derivations give forests.** -/
theorem forest_of_derives {s : List (Symbol T g.NT)} {w : List T}
    (h : g.Derives s (w.map .terminal)) :
    ∃ f : PF T g.NT, f.Valid g.rules ∧ f.roots = s ∧ f.yield = w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨h1, h2, h3⟩ := leaves_spec (N := g.NT) (R := g.rules) w
    exact ⟨_, h3, h1, h2⟩
  | head hp _ ih =>
    obtain ⟨f', hv, hr, hy⟩ := ih
    obtain ⟨r, hrm, hrw⟩ := hp
    rw [ContextFreeRule.rewrites_iff] at hrw
    obtain ⟨p, q, rfl, rfl⟩ := hrw
    obtain ⟨f₁, f₂₃, rfl, h1, h23⟩ := PF.split p (r.output ++ q) f' (by rw [hr, List.append_assoc])
    obtain ⟨f₂, f₃, rfl, h2, h3⟩ := PF.split r.output q f₂₃ h23
    rw [PF.valid_app, PF.valid_app] at hv
    refine ⟨f₁.app (.cons (.node r.input f₂) f₃), ?_, ?_, ?_⟩
    · rw [PF.valid_app]
      exact ⟨hv.1, ⟨by rw [h2]; exact hrm, hv.2.1⟩, hv.2.2⟩
    · simp [PF.roots_app, PF.roots, PT.root, h1, h3]
    · rw [← hy]; simp [PF.yield_app, PF.yield, PT.yield]

mutual
/-- **Valid trees give derivations.** -/
theorem PT.derives : ∀ t : PT T g.NT, t.Valid g.rules →
    g.Derives [t.root] (t.yield.map .terminal)
  | .leaf _, _ => Relation.ReflTransGen.refl
  | .node n f, ⟨hr, hf⟩ => by
    have hp : g.Produces [.nonterminal n] f.roots :=
      ⟨⟨n, f.roots⟩, hr, ContextFreeRule.Rewrites.input_output⟩
    exact hp.trans_derives (PF.derives f hf)
/-- … and valid forests too. -/
theorem PF.derives : ∀ f : PF T g.NT, f.Valid g.rules →
    g.Derives f.roots (f.yield.map .terminal)
  | .nil, _ => Relation.ReflTransGen.refl
  | .cons t f, ⟨ht, hf⟩ => by
    have h1 := (PT.derives t ht).append_right f.roots
    have h2 := (PF.derives f hf).append_left (t.yield.map .terminal)
    simp only [PF.roots, PF.yield, List.map_append]
    exact h1.trans h2
end

/-- **Words of the language are the yields of valid trees rooted at the initial symbol.** -/
theorem mem_language_iff_tree (w : List T) : w ∈ g.language ↔
    ∃ t : PT T g.NT, t.Valid g.rules ∧ t.root = .nonterminal g.initial ∧ t.yield = w := by
  rw [mem_language_iff]
  constructor
  · intro h
    obtain ⟨f, hv, hr, hy⟩ := forest_of_derives h
    rcases f with _ | ⟨t, _ | ⟨t', f⟩⟩ <;>
      simp only [PF.roots, List.cons.injEq, and_true, and_false,
        List.cons_ne_nil, List.nil_eq] at hr
    exact ⟨t, hv.1, hr, by simpa [PF.yield] using hy⟩
  · rintro ⟨t, hv, hr, rfl⟩
    have := PT.derives t hv
    rwa [hr] at this

end Deriv

/-! ## Tall trees -/

section Tall

variable {R : Finset (ContextFreeRule T N)} {B : ℕ}

mutual
/-- A tree of height `h` has at most `B ^ h` leaves, if rules have at most `B` symbols. -/
theorem PT.ylen (hB : ∀ r ∈ R, r.output.length ≤ B) (hB1 : 1 ≤ B) :
    ∀ t : PT T N, t.Valid R → t.yield.length ≤ B ^ t.height
  | .leaf _, _ => by simp [PT.yield, PT.height]
  | .node n f, ⟨hr, hf⟩ => by
    have h1 := PF.ylen hB hB1 f hf
    have h2 : f.roots.length ≤ B := hB _ hr
    simp only [PT.yield, PT.height, pow_succ]
    calc f.yield.length ≤ f.roots.length * B ^ f.height := h1
      _ ≤ B * B ^ f.height := Nat.mul_le_mul_right _ h2
      _ = B ^ f.height * B := Nat.mul_comm _ _
/-- … and a forest at most `(number of trees) · B ^ h`. -/
theorem PF.ylen (hB : ∀ r ∈ R, r.output.length ≤ B) (hB1 : 1 ≤ B) :
    ∀ f : PF T N, f.Valid R → f.yield.length ≤ f.roots.length * B ^ f.height
  | .nil, _ => by simp [PF.yield]
  | .cons t f, ⟨ht, hf⟩ => by
    have h1 := PT.ylen hB hB1 t ht
    have h2 := PF.ylen hB hB1 f hf
    have h3 : B ^ t.height ≤ B ^ max t.height f.height := Nat.pow_le_pow_right hB1 (le_max_left _ _)
    have h4 : B ^ f.height ≤ B ^ max t.height f.height :=
      Nat.pow_le_pow_right hB1 (le_max_right _ _)
    simp only [PF.yield, PF.roots, PF.height, List.length_append, List.length_cons]
    calc t.yield.length + f.yield.length
        ≤ B ^ max t.height f.height + f.roots.length * B ^ max t.height f.height :=
          Nat.add_le_add (h1.trans h3) (h2.trans (Nat.mul_le_mul_left _ h4))
      _ = (f.roots.length + 1) * B ^ max t.height f.height := by
        rw [Nat.add_mul, one_mul, Nat.add_comm]
end

/-- A tallest tree of a forest. -/
theorem PF.tallest : ∀ f : PF T N, 0 < f.height →
    ∃ (l : PF T N) (t : PT T N) (r : PF T N), f = l.app (.cons t r) ∧ t.height = f.height
  | .nil, h => by simp [PF.height] at h
  | .cons t f, h => by
    by_cases ht : f.height ≤ t.height
    · exact ⟨.nil, t, f, rfl, by simp [PF.height, ht]⟩
    · obtain ⟨l, t', r, rfl, h'⟩ := PF.tallest f (by omega)
      exact ⟨.cons t l, t', r, rfl, by simp only [PF.height]; omega⟩

open scoped Classical in
/-- **A nonterminal repeats on a long path.** If `t` is taller than the number of nonterminals
`K` (not counting the ancestors `A` already seen), then either a node of `t` repeats a label
of `A`, or some subtree contains a proper subtree with the same root label. -/
theorem rep (K : Finset N) (hK : ∀ r ∈ R, r.input ∈ K) :
    ∀ m (t : PT T N), t.size ≤ m →
    t.Valid R → ∀ A ⊆ K, K.card < A.card + t.height →
    ∃ (c : Ctx T N) (s : PT T N) (n : N), t = c.fill s ∧ s.root = .nonterminal n ∧
      (n ∈ A ∨ ∃ (c₂ : Ctx T N) (s₂ : PT T N), c₂ ≠ .hole ∧ s = c₂.fill s₂ ∧
        s₂.root = .nonterminal n) := by
  intro m
  induction m with
  | zero =>
    intro t ht
    cases t <;> simp [PT.size] at ht
  | succ m ih =>
    intro t hsz hv A hA hc
    cases t with
    | leaf x =>
      have := Finset.card_le_card hA
      simp [PT.height] at hc; omega
    | node n f =>
      by_cases hn : n ∈ A
      · exact ⟨.hole, _, n, rfl, rfl, Or.inl hn⟩
      have hnK : n ∈ K := hK _ hv.1
      have hA' : insert n A ⊆ K := Finset.insert_subset hnK hA
      have hcard := Finset.card_insert_of_notMem hn
      have hle := Finset.card_le_card hA'
      simp only [PT.height] at hc
      obtain ⟨l, t', r, rfl, hh⟩ := PF.tallest f (by omega)
      have hv' := (PF.valid_app _ _).mp hv.2
      have hsz' : t'.size ≤ m := by
        simp only [PT.size, PF.size_app, PF.size] at hsz; omega
      obtain ⟨c, s, n', rfl, hr, hor⟩ :=
        ih t' hsz' hv'.2.1 (insert n A) hA' (by rw [hcard, hh]; omega)
      rcases hor with hm | hm
      · rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨.hole, _, n', rfl, rfl, Or.inr ⟨.node n' l c r, s, by simp, rfl, hr⟩⟩
        · exact ⟨.node n l c r, s, n', rfl, hr, Or.inl hm⟩
      · exact ⟨.node n l c r, s, n', rfl, hr, Or.inr hm⟩

end Tall

/-! ## The pumping lemma -/

/-- **Pumping lemma** (weak form: no bound on `|vzx|`). -/
theorem pumping (g : ContextFreeGrammar T) : ∃ p, ∀ w ∈ g.language, p ≤ w.length →
    ∃ u v z x y : List T, w = u ++ v ++ z ++ x ++ y ∧ 0 < v.length + x.length ∧
      u ++ v ++ v ++ z ++ x ++ x ++ y ∈ g.language := by
  classical
  set B := (g.rules.sup fun r => r.output.length) + 2 with hBdef
  set K := g.rules.image (·.input)
  have hB : ∀ r ∈ g.rules, r.output.length ≤ B := fun r hr => by
    have := Finset.le_sup (f := fun r : ContextFreeRule T g.NT => r.output.length) hr
    omega
  have hK : ∀ r ∈ g.rules, r.input ∈ K := fun r hr => Finset.mem_image_of_mem _ hr
  refine ⟨B ^ (K.card + 1), fun w hw hlen => ?_⟩
  have hex : ∃ m, ∃ t : PT T g.NT, t.Valid g.rules ∧ t.root = .nonterminal g.initial ∧
      t.yield = w ∧ t.size = m := by
    obtain ⟨t, h1, h2, h3⟩ := (mem_language_iff_tree w).mp hw
    exact ⟨_, t, h1, h2, h3, rfl⟩
  obtain ⟨t, hv, hroot, hy, hsz⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  -- the tree is tall
  have htall : K.card < (∅ : Finset g.NT).card + t.height := by
    by_contra hc
    have h1 := PT.ylen hB (by omega) t hv
    have h2 : B ^ t.height ≤ B ^ K.card := Nat.pow_le_pow_right (by omega) (by simpa using hc)
    have h3 : B ^ K.card < B ^ (K.card + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [hy] at h1; omega
  obtain ⟨c, s, n, rfl, hsr, hor⟩ := rep K hK _ t le_rfl hv ∅ (Finset.empty_subset _) htall
  rcases hor with hm | ⟨c₂, s₂, hc₂, rfl, hs₂⟩
  · simp at hm
  rw [Ctx.valid_fill, Ctx.valid_fill] at hv
  obtain ⟨hvc, hvc₂, hvs₂⟩ := hv
  have hrs : (c₂.fill s₂).root = s₂.root := by rw [hsr, hs₂]
  have hroot2 : ∀ X : PT T g.NT, (c₂.fill X).root = s₂.root := fun X => by
    rw [Ctx.root_fill, Ctx.croot_eq hc₂ _ s₂.root, ← Ctx.root_fill, hrs]
  rw [hrs] at hvc
  rw [Ctx.root_fill, hrs] at hroot
  refine ⟨c.cl, c₂.cl, s₂.yield, c₂.cr, c.cr, ?_, ?_, ?_⟩
  · rw [← hy, Ctx.yield_fill, Ctx.yield_fill]; simp
  · -- otherwise `c[s₂]` is a smaller tree for `w`
    by_contra h0
    have hl : c₂.cl = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hr : c₂.cr = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine hmin (c.fill s₂).size ?_ ⟨c.fill s₂, ?_, ?_, ?_, rfl⟩
    · rw [← hsz, Ctx.size_fill, Ctx.size_fill, Ctx.size_fill]
      have := Ctx.csize_pos hc₂; omega
    · rw [Ctx.valid_fill]; exact ⟨hvc, hvs₂⟩
    · rw [Ctx.root_fill]; exact hroot
    · rw [← hy, Ctx.yield_fill, Ctx.yield_fill, Ctx.yield_fill, hl, hr]; simp
  · -- paste `c₂` twice
    rw [mem_language_iff_tree]
    refine ⟨c.fill (c₂.fill (c₂.fill s₂)), ?_, ?_, ?_⟩
    · rw [Ctx.valid_fill, Ctx.valid_fill, Ctx.valid_fill, hroot2, hroot2]
      exact ⟨hvc, hvc₂, hvc₂, hvs₂⟩
    · rw [Ctx.root_fill, hroot2]; exact hroot
    · simp [Ctx.yield_fill]

end Automata.CFG
