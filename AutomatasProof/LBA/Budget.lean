/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Guess
import AutomatasProof.LBA.Savitch

/-!
# A2: a linear budget of guesses does not help

A situation `(q, g)` of an NLBA `M` is **branching** (`Br`) when `M` has more than one move in
it. `Budget M f`: every accepted word of length `n` has an accepting run with at most `f n`
branching steps. The steps where `M` has exactly one move are free.

**Theorem (`dcsl_of_budget`).** If `Budget M (c · n)` for a constant `c`, then
`M.accepts ∈ DCSL`.

So nondeterminism can help an LBA only through **superlinearly many** real choices on every
accepting run. `Guess.dcsl_proj` is the case where all guesses come first, one per cell. Here
they may come at any time.

## The proof

1. **Replay** (`RS`): run `M`, and at each branching step take the next move from a list of
   choices. Replay runs are runs of `M` (`rs_sound`). A run with `k` branching steps is the
   replay of a list of `k` choices (`replay_of_crun`).
2. **Certificates**: `c` choices per cell (`B c`). A list of `≤ c · n` choices fits into `n`
   cells (`chunk`).
3. **The replay DLBA `D`** reads `w` zipped with a certificate and replays `M`. At a branching
   step it marks the head cell, walks to the first cell with an unused choice, takes it, walks
   back, and applies it (`D_accepts`).
4. `Guess.dcsl_proj` removes the certificate.
-/

namespace Automata.LBA.Replay

open Relation

instance : Fintype Dir := ⟨{.left, .stay, .right}, by intro d; cases d <;> simp⟩

variable {α Γ σ : Type} (M : NLBA α Γ σ)

/-- A move of `M`. -/
abbrev Mv (σ Γ : Type) : Type := σ × Γ × Dir

/-- `M` has more than one move in state `q` reading `g`. -/
def Br (q : σ) (g : Γ) : Prop := ¬ (M.step q g).Subsingleton

open Classical in
/-- **Runs, counting branching steps.** -/
inductive CRun {n : ℕ} : ℕ → Config Γ σ n → Config Γ σ n → Prop
  | refl (c : Config Γ σ n) : CRun 0 c c
  | step {k : ℕ} {c c' d : Config Γ σ n} : M.Next c c' → CRun k c' d →
      CRun (if Br M c.1 (c.2.2 c.2.1) then k + 1 else k) c d

/-- **The budget**: every accepted word has an accepting run with `≤ f n` branching steps. -/
def Budget (f : ℕ → ℕ) : Prop :=
  ∀ w ∈ M.accepts, ∃ k c, CRun M k (M.init w) c ∧ c.1 ∈ M.accept ∧ k ≤ f w.length

/-- Every NLBA has *some* budget (count all steps): the budget is a finer measure. -/
theorem crun_of_rtg {n : ℕ} {c d : Config Γ σ n} (h : ReflTransGen M.Next c d) :
    ∃ k, CRun M k c d := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | head hs _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨_, .step hs hk⟩

/-! ## Replay -/

/-- Apply a move. -/
def ap {n : ℕ} (c : Config Γ σ n) (x : Mv σ Γ) : Config Γ σ n :=
  (x.1, move c.2.1 x.2.2, Function.update c.2.2 c.2.1 x.2.1)

/-- **Replay**: a step of `M` out of a non-accepting configuration; at a branching step the
move is the next choice. -/
inductive RS {n : ℕ} :
    Config Γ σ n × List (Option (Mv σ Γ)) → Config Γ σ n × List (Option (Mv σ Γ)) → Prop
  | det {c : Config Γ σ n} {cs : List (Option (Mv σ Γ))} {x : Mv σ Γ} :
      c.1 ∉ M.accept → M.step c.1 (c.2.2 c.2.1) = {x} → RS (c, cs) (ap c x, cs)
  | br {c : Config Γ σ n} {cs : List (Option (Mv σ Γ))} {x : Mv σ Γ} :
      c.1 ∉ M.accept → Br M c.1 (c.2.2 c.2.1) → x ∈ M.step c.1 (c.2.2 c.2.1) →
      RS (c, some x :: cs) (ap c x, cs)

variable {M}

theorem next_ap {n : ℕ} {c : Config Γ σ n} {x : Mv σ Γ} (hx : x ∈ M.step c.1 (c.2.2 c.2.1)) :
    M.Next c (ap c x) :=
  ⟨x.1, x.2.1, x.2.2, hx, rfl⟩

/-- **Replay runs are runs.** -/
theorem rs_sound {n : ℕ} {a b : Config Γ σ n × List (Option (Mv σ Γ))}
    (h : ReflTransGen (RS M) a b) : ReflTransGen M.Next a.1 b.1 := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    refine ih.tail ?_
    cases hs with
    | det _ hx => exact next_ap (by rw [hx]; rfl)
    | br _ _ hx => exact next_ap hx

/-- **A run with `k` branching steps is a replay of `≤ k` choices**, up to its first accepting
configuration. Unused choices may follow. -/
theorem replay_of_crun {n k : ℕ} {c d : Config Γ σ n} (h : CRun M k c d) (hd : d.1 ∈ M.accept) :
    ∃ cs : List (Mv σ Γ), cs.length ≤ k ∧ ∀ rest : List (Option (Mv σ Γ)),
      ∃ d', ReflTransGen (RS M) (c, cs.map some ++ rest) (d', rest) ∧ d'.1 ∈ M.accept := by
  induction h with
  | refl c => exact ⟨[], le_rfl, fun _ => ⟨c, .refl, hd⟩⟩
  | @step k c c' d hn _ ih =>
    obtain ⟨cs, hcs, H⟩ := ih hd
    by_cases hc : c.1 ∈ M.accept
    · exact ⟨[], by simp, fun _ => ⟨c, .refl, hc⟩⟩
    obtain ⟨q', g', dir, hx, rfl⟩ := hn
    by_cases hb : Br M c.1 (c.2.2 c.2.1)
    · refine ⟨(q', g', dir) :: cs, by simp [hb, hcs], fun rest => ?_⟩
      obtain ⟨d', hr, hd'⟩ := H rest
      exact ⟨d', .head (RS.br hc hb hx) hr, hd'⟩
    · have hone : M.step c.1 (c.2.2 c.2.1) = {(q', g', dir)} := by
        unfold Br at hb
        simp only [not_not] at hb
        ext y
        exact ⟨fun hy => hb hy hx, fun hy => (Set.mem_singleton_iff.1 hy) ▸ hx⟩
      refine ⟨cs, by simp [hb, hcs], fun rest => ?_⟩
      obtain ⟨d', hr, hd'⟩ := H rest
      exact ⟨d', .head (RS.det hc hone) hr, hd'⟩

/-! ## Certificates -/

/-- The certificate letter of one cell: `c` choice slots. -/
abbrev B (σ Γ : Type) (c : ℕ) : Type := Fin c → Option (Mv σ Γ)

/-- The choices of a certificate, cell by cell. -/
def chs {c : ℕ} (γ : List (B σ Γ c)) : List (Option (Mv σ Γ)) := γ.flatMap fun b => List.ofFn b

/-- **A list of exactly `c · n` choices fills `n` cells.** -/
theorem chunk_exact (c : ℕ) : ∀ (n : ℕ) (ds : List (Option (Mv σ Γ))), ds.length = c * n →
    ∃ γ : List (B σ Γ c), γ.length = n ∧ chs γ = ds
  | 0, ds, h => ⟨[], rfl, by simp at h; simp [chs, h]⟩
  | n + 1, ds, h => by
    obtain ⟨γ, hγ, he⟩ := chunk_exact c n (ds.drop c) (by simp [h, Nat.mul_succ])
    refine ⟨(fun j : Fin c => ds[(j : ℕ)]'(by rw [h, Nat.mul_succ]; omega)) :: γ, by simp [hγ], ?_⟩
    simp only [chs, List.flatMap_cons] at he ⊢
    rw [he]
    have hl : c ≤ ds.length := by rw [h, Nat.mul_succ]; omega
    conv_rhs => rw [← List.take_append_drop c ds]
    congr 1
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp

/-- **A list of `≤ c · n` choices, padded, fills `n` cells.** -/
theorem chunk (c n : ℕ) (cs : List (Option (Mv σ Γ))) (h : cs.length ≤ c * n) :
    ∃ γ : List (B σ Γ c), γ.length = n ∧
      chs γ = cs ++ List.replicate (c * n - cs.length) none :=
  chunk_exact c n _ (by simp; omega)

/-! ## The replay DLBA -/

open Guess (Tg tagOf)

/-- A cell of `D`: `M`'s symbol, the choice slots, how many are used, the head mark, the tag. -/
structure Cl (σ Γ : Type) (c : ℕ) where
  g : Γ
  ch : B σ Γ c
  u : Fin (c + 1)
  hd : Bool
  tag : Tg

/-- The states of `D`.
* `run q`: replay `M` in state `q`, the head on `M`'s head;
* `fL q g`, `fR q g`: fetch a choice for `M` in state `q` reading `g`: go to the left end, then
  sweep right to the first cell with an unused slot;
* `bL x`, `bR x`: go back to the head mark with the move `x`, and apply it. -/
inductive DS (σ Γ : Type)
  | run (q : σ)
  | fL (q : σ) (g : Γ)
  | fR (q : σ) (g : Γ)
  | bL (x : Mv σ Γ)
  | bR (x : Mv σ Γ)

variable (M) (c : ℕ)

open Classical in
/-- **The moves of `D`.** -/
noncomputable def dstep : DS σ Γ → Cl σ Γ c → Option (DS σ Γ × Cl σ Γ c × Dir)
  | .run q, x =>
    if q ∈ M.accept then none
    else if h : ∃ y, M.step q x.g = {y} then
      some (.run h.choose.1, { x with g := h.choose.2.1 }, h.choose.2.2)
    else if Br M q x.g then some (.fL q x.g, { x with hd := true }, .stay)
    else none
  | .fL q g, x => if x.tag = .L then some (.fR q g, x, .stay) else some (.fL q g, x, .left)
  | .fR q g, x =>
    if h : (x.u : ℕ) < c then
      match x.ch ⟨x.u, h⟩ with
      | some y =>
        if y ∈ M.step q g then some (.bL y, { x with u := ⟨x.u + 1, by omega⟩ }, .stay)
        else none
      | none => none
    else if x.tag = .R then none else some (.fR q g, x, .right)
  | .bL y, x => if x.tag = .L then some (.bR y, x, .stay) else some (.bL y, x, .left)
  | .bR y, x =>
    if x.hd then some (.run y.1, { x with g := y.2.1, hd := false }, y.2.2)
    else some (.bR y, x, .right)

/-- **The replay DLBA.** Its input letters are `(a, i)`: a letter of `M` and the code `i` of a
certificate letter, via `e`. -/
noncomputable def D {K : ℕ} (e : B σ Γ c ≃ Fin (K + 1)) :
    DLBA (α × Fin (K + 1)) (Cl σ Γ c) (DS σ Γ) where
  embed x := ⟨M.embed x.1, e.symm x.2, 0, false, .M⟩
  lmark := ⟨M.lmark, fun _ => none, Fin.last c, false, .L⟩
  rmark := ⟨M.rmark, fun _ => none, Fin.last c, false, .R⟩
  step := dstep M c
  start := .run M.start
  accept := {s | ∃ q ∈ M.accept, s = .run q}

/-! ## The remaining choices -/

variable {M c}

section Rem

variable {n : ℕ} (chOf : Fin (n + 2) → B σ Γ c)

/-- The tape of `D`: `M`'s tape `t`, used counts `U`, head marks `Hm`. -/
def rep (t : Fin (n + 2) → Γ) (U : Fin (n + 2) → Fin (c + 1)) (Hm : Fin (n + 2) → Bool) :
    Fin (n + 2) → Cl σ Γ c :=
  fun j => ⟨t j, chOf j, U j, Hm j, tagOf j⟩

/-- The unused choices of the cells `≥ i`, in order. -/
def remFrom (U : Fin (n + 2) → Fin (c + 1)) (i : ℕ) : List (Option (Mv σ Γ)) :=
  if h : i < n + 2 then (List.ofFn (chOf ⟨i, h⟩)).drop (U ⟨i, h⟩) ++ remFrom U (i + 1) else []
termination_by n + 2 - i

theorem remFrom_ge (U : Fin (n + 2) → Fin (c + 1)) {i : ℕ} (h : n + 2 ≤ i) :
    remFrom chOf U i = [] := by
  rw [remFrom, dite_eq_right (by omega)]

theorem remFrom_lt (U : Fin (n + 2) → Fin (c + 1)) {i : ℕ} (h : i < n + 2) :
    remFrom chOf U i = (List.ofFn (chOf ⟨i, h⟩)).drop (U ⟨i, h⟩) ++ remFrom chOf U (i + 1) := by
  rw [remFrom, dite_eq_left h]

theorem remFrom_congr {U U' : Fin (n + 2) → Fin (c + 1)} :
    ∀ i : ℕ, (∀ j : Fin (n + 2), i ≤ (j : ℕ) → U j = U' j) →
      remFrom chOf U i = remFrom chOf U' i := by
  intro i
  induction hk : n + 2 - i generalizing i with
  | zero => intro _; rw [remFrom_ge _ _ (by omega), remFrom_ge _ _ (by omega)]
  | succ k ih =>
    intro hU
    have hi : i < n + 2 := by omega
    rw [remFrom_lt _ _ hi, remFrom_lt _ _ hi, hU ⟨i, hi⟩ le_rfl,
      ih (i + 1) (by omega) fun j hj => hU j (by omega)]

theorem drop_full {j : Fin (n + 2)} {U : Fin (n + 2) → Fin (c + 1)} (h : (U j : ℕ) = c) :
    (List.ofFn (chOf j)).drop (U j) = [] := by
  rw [List.drop_eq_nil_iff, List.length_ofFn, h]

/-- Full cells contribute nothing. -/
theorem remFrom_skip {U : Fin (n + 2) → Fin (c + 1)} {p : ℕ} :
    ∀ i, i ≤ p → (∀ j : Fin (n + 2), i ≤ j → (j : ℕ) < p → (U j : ℕ) = c) →
      remFrom chOf U i = remFrom chOf U p := by
  intro i
  induction hk : p - i generalizing i with
  | zero => intro hi _; rw [show i = p by omega]
  | succ k ih =>
    intro hi hU
    by_cases hn : i < n + 2
    · rw [remFrom_lt _ _ hn, drop_full chOf (hU ⟨i, hn⟩ le_rfl (by simp; omega)), List.nil_append]
      exact ih (i + 1) (by omega) (by omega) fun j hj hjp => hU j (by omega) hjp
    · rw [remFrom_ge _ _ (by omega), remFrom_ge _ _ (by omega)]

theorem remFrom_full {U : Fin (n + 2) → Fin (c + 1)} (i : ℕ)
    (hU : ∀ j : Fin (n + 2), i ≤ j → (U j : ℕ) = c) : remFrom chOf U i = [] := by
  rw [remFrom_skip chOf (p := n + 2 + i) i (by omega) fun j hj _ => hU j hj,
    remFrom_ge _ _ (by omega)]

/-- **The next choice is the first unused slot of the cell `p`.** -/
theorem remFrom_head {U : Fin (n + 2) → Fin (c + 1)} (p : Fin (n + 2)) (hp : (U p : ℕ) < c) :
    remFrom chOf U p = chOf p ⟨U p, hp⟩ ::
      remFrom chOf (Function.update U p ⟨U p + 1, by omega⟩) p := by
  rw [remFrom_lt _ _ p.isLt, remFrom_lt _ _ p.isLt]
  simp only [Fin.eta, Function.update_self]
  rw [List.drop_eq_getElem_cons (by simpa using hp)]
  simp only [List.getElem_ofFn, List.cons_append]
  congr 2
  exact remFrom_congr chOf ((p : ℕ) + 1) fun j hj => by
    rw [Function.update_of_ne (fun h => by subst h; omega)]

/-- The remaining choices. -/
abbrev rem (U : Fin (n + 2) → Fin (c + 1)) : List (Option (Mv σ Γ)) := remFrom chOf U 0

end Rem

/-! ## Runs of `D` -/

section Runs

variable {K : ℕ} (e : B σ Γ c ≃ Fin (K + 1)) {n : ℕ}

variable (M) in
/-- One step of `D`. -/
abbrev SD : Config (Cl σ Γ c) (DS σ Γ) n → Config (Cl σ Γ c) (DS σ Γ) n → Prop :=
  (D M c e).toNLBA.Next

variable {e}

theorem next_of {q q' : DS σ Γ} {h : Fin (n + 2)} {T : Fin (n + 2) → Cl σ Γ c} {x' : Cl σ Γ c}
    {d : Dir} (hs : dstep M c q (T h) = some (q', x', d)) :
    SD M e (q, h, T) (q', move h d, Function.update T h x') :=
  ⟨q', x', d, hs, rfl⟩

theorem next_to {q q' : DS σ Γ} {h h' : Fin (n + 2)} {T : Fin (n + 2) → Cl σ Γ c} {d : Dir}
    (hs : dstep M c q (T h) = some (q', T h, d)) (hm : move h d = h') :
    SD M e (q, h, T) (q', h', T) := by
  have := next_of (M := M) (e := e) hs
  rwa [Function.update_eq_self, hm] at this

theorem stuck_of {q : DS σ Γ} {h : Fin (n + 2)} {T : Fin (n + 2) → Cl σ Γ c}
    (hs : dstep M c q (T h) = none) (y : Config (Cl σ Γ c) (DS σ Γ) n) :
    ¬ SD M e (q, h, T) y := by
  rintro ⟨q', g', d, hm, -⟩
  have hm' : dstep M c q (T h) = some (q', g', d) := hm
  rw [hs] at hm'
  cases hm'

variable (chOf : Fin (n + 2) → B σ Γ c)

theorem rep_update (t : Fin (n + 2) → Γ) (U : Fin (n + 2) → Fin (c + 1))
    (Hm : Fin (n + 2) → Bool) (j : Fin (n + 2)) (g : Γ) (u : Fin (c + 1)) (b : Bool) :
    Function.update (rep chOf t U Hm) j ⟨g, chOf j, u, b, tagOf j⟩ =
      rep chOf (Function.update t j g) (Function.update U j u) (Function.update Hm j b) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [rep]
  · simp [rep, Function.update_of_ne hi]

/-- The head mark on the cell `h` only. -/
def mk (h : Fin (n + 2)) : Fin (n + 2) → Bool := fun j => decide (j = h)

theorem mk_eq (h : Fin (n + 2)) : Function.update (fun _ => false) h true = mk h := by
  funext j; by_cases hj : j = h <;> simp [mk, hj]

theorem mk_clear (h : Fin (n + 2)) : Function.update (mk h) h false = fun _ => false := by
  funext j; by_cases hj : j = h <;> simp [mk, hj]

variable (t : Fin (n + 2) → Γ) (U : Fin (n + 2) → Fin (c + 1)) (Hm : Fin (n + 2) → Bool)

theorem fL_walk (q : σ) (g : Γ) : ∀ i (hi : i < n + 2),
    ReflTransGen (SD M e) (.fL q g, ⟨i, hi⟩, rep chOf t U Hm) (.fR q g, 0, rep chOf t U Hm) := by
  intro i
  induction i with
  | zero =>
    intro hi
    refine .single (next_to (d := .stay) ?_ rfl)
    simp [dstep, rep, tagOf]
  | succ i ih =>
    intro hi
    refine .head (next_to (q' := .fL q g) (d := .left) ?_ (DetCompl.move_left_succ hi))
      (ih (by omega))
    have hL : tagOf (⟨i + 1, hi⟩ : Fin (n + 2)) ≠ .L := by rw [Ne, Guess.tag_L]; simp
    simp [dstep, rep, hL]

theorem bL_walk (y : Mv σ Γ) : ∀ i (hi : i < n + 2),
    ReflTransGen (SD M e) (.bL y, ⟨i, hi⟩, rep chOf t U Hm) (.bR y, 0, rep chOf t U Hm) := by
  intro i
  induction i with
  | zero =>
    intro hi
    refine .single (next_to (d := .stay) ?_ rfl)
    simp [dstep, rep, tagOf]
  | succ i ih =>
    intro hi
    refine .head (next_to (q' := .bL y) (d := .left) ?_ (DetCompl.move_left_succ hi))
      (ih (by omega))
    have hL : tagOf (⟨i + 1, hi⟩ : Fin (n + 2)) ≠ .L := by rw [Ne, Guess.tag_L]; simp
    simp [dstep, rep, hL]

/-- The fetch sweep passes over full cells. -/
theorem fR_walk (q : σ) (g : Γ) {p : ℕ} (hp : p < n + 2)
    (hU : ∀ j : Fin (n + 2), (j : ℕ) < p → (U j : ℕ) = c) : ∀ i (hi : i ≤ p),
    ReflTransGen (SD M e) (.fR q g, ⟨i, by omega⟩, rep chOf t U Hm)
      (.fR q g, ⟨p, hp⟩, rep chOf t U Hm) := by
  intro i
  induction hk : p - i generalizing i with
  | zero =>
    intro hi
    obtain rfl : i = p := by omega
    exact .refl
  | succ k ih =>
    intro hi
    have hu := hU ⟨i, by omega⟩ (by simp; omega)
    refine .head (next_to (q' := .fR q g) (d := .right) ?_
      (DetCompl.move_right_lt (by omega) (by omega))) (ih (i + 1) (by omega) (by omega))
    have hR : tagOf (⟨i, by omega⟩ : Fin (n + 2)) ≠ .R := by rw [Ne, Guess.tag_R]; simp; omega
    simp [dstep, rep, hu, hR]

/-- The return sweep passes over unmarked cells. -/
theorem bR_walk (y : Mv σ Γ) {p : ℕ} (hp : p < n + 2)
    (hH : ∀ j : Fin (n + 2), (j : ℕ) < p → Hm j = false) : ∀ i (hi : i ≤ p),
    ReflTransGen (SD M e) (.bR y, ⟨i, by omega⟩, rep chOf t U Hm)
      (.bR y, ⟨p, hp⟩, rep chOf t U Hm) := by
  intro i
  induction hk : p - i generalizing i with
  | zero =>
    intro hi
    obtain rfl : i = p := by omega
    exact .refl
  | succ k ih =>
    intro hi
    have hh := hH ⟨i, by omega⟩ (by simp; omega)
    refine .head (next_to (q' := .bR y) (d := .right) ?_
      (DetCompl.move_right_lt (by omega) (by omega))) (ih (i + 1) (by omega) (by omega))
    simp [dstep, rep, hh]

/-! ### Macro steps -/

theorem br_not_one {q : σ} {g : Γ} (hb : Br M q g) : ¬ ∃ y, M.step q g = {y} := by
  rintro ⟨y, hy⟩
  exact hb (hy ▸ Set.subsingleton_singleton)

/-- **A step where `M` has one move.** -/
theorem sim_det {q : σ} {h : Fin (n + 2)} {x : Mv σ Γ} (hq : q ∉ M.accept)
    (hS : M.step q (t h) = {x}) :
    SD M e (.run q, h, rep chOf t U fun _ => false)
      (.run x.1, move h x.2.2, rep chOf (Function.update t h x.2.1) U fun _ => false) := by
  have hex : ∃ y, M.step q (t h) = {y} := ⟨x, hS⟩
  have := next_of (M := M) (e := e) (q := .run q) (q' := .run x.1) (h := h)
    (T := rep chOf t U fun _ => false) (x' := ⟨x.2.1, chOf h, U h, false, tagOf h⟩) (d := x.2.2) ?_
  · rwa [rep_update, Function.update_eq_self, Function.update_eq_self] at this
  · dsimp only [dstep, rep]
    rw [ite_eq_right hq]
    split
    · next h1 =>
      rw [Set.singleton_eq_singleton_iff.1 (h1.choose_spec.symm.trans hS)]
    · next h1 => exact absurd hex h1

/-- The start of a fetch: mark the head, go to the left end. -/
theorem fetch_start {q : σ} {h : Fin (n + 2)} (hq : q ∉ M.accept) (hb : Br M q (t h)) :
    ReflTransGen (SD M e) (.run q, h, rep chOf t U fun _ => false)
      (.fR q (t h), 0, rep chOf t U (mk h)) := by
  have s1 : SD M e (.run q, h, rep chOf t U fun _ => false)
      (.fL q (t h), h, rep chOf t U (mk h)) := by
    have := next_of (M := M) (e := e) (q := .run q) (q' := .fL q (t h)) (h := h)
      (T := rep chOf t U fun _ => false) (x' := ⟨t h, chOf h, U h, true, tagOf h⟩) (d := .stay) ?_
    · rwa [rep_update, Function.update_eq_self, Function.update_eq_self, mk_eq] at this
    · dsimp only [dstep, rep]
      rw [ite_eq_right hq]
      split
      · next h1 => exact absurd h1 (br_not_one hb)
      · simp
  exact .head s1 (fL_walk (M := M) chOf t U (mk h) q (t h) h h.isLt)

/-- The first cell with an unused slot, if any. -/
theorem first_free (hex : ∃ k, ∃ hk : k < n + 2, (U ⟨k, hk⟩ : ℕ) < c) :
    ∃ p : Fin (n + 2), (U p : ℕ) < c ∧ ∀ j : Fin (n + 2), (j : ℕ) < p → (U j : ℕ) = c := by
  classical
  obtain ⟨hp, hup⟩ := Nat.find_spec hex
  refine ⟨⟨_, hp⟩, hup, fun j hj => ?_⟩
  have h1 := Nat.find_min hex hj
  simp only [not_exists, not_lt] at h1
  have h2 := h1 j.isLt
  simp only [Fin.eta] at h2
  have := (U j).isLt
  omega

theorem no_free (hex : ¬ ∃ k, ∃ hk : k < n + 2, (U ⟨k, hk⟩ : ℕ) < c) (j : Fin (n + 2)) :
    (U j : ℕ) = c := by
  simp only [not_exists, not_lt] at hex
  have h2 := hex j j.isLt
  simp only [Fin.eta] at h2
  have := (U j).isLt
  omega

/-- **A branching step, with a valid choice.** -/
theorem sim_br {q : σ} {h : Fin (n + 2)} {y : Mv σ Γ} {rest : List (Option (Mv σ Γ))}
    (hq : q ∉ M.accept) (hb : Br M q (t h)) (hy : y ∈ M.step q (t h))
    (hr : rem chOf U = some y :: rest) :
    ∃ U', rem chOf U' = rest ∧ TransGen (SD M e) (.run q, h, rep chOf t U fun _ => false)
      (.run y.1, move h y.2.2, rep chOf (Function.update t h y.2.1) U' fun _ => false) := by
  have hex : ∃ k, ∃ hk : k < n + 2, (U ⟨k, hk⟩ : ℕ) < c := by
    by_contra hne
    rw [rem, remFrom_full chOf 0 fun j _ => no_free U hne j] at hr
    cases hr
  obtain ⟨P, hup, hmin⟩ := first_free U hex
  rw [rem, remFrom_skip chOf 0 (Nat.zero_le _) (fun j _ hj => hmin j hj),
    remFrom_head chOf P hup] at hr
  obtain ⟨hslot, hrest⟩ := List.cons.inj hr
  set U' := Function.update U P ⟨U P + 1, by omega⟩ with hU'
  have hU'P : U' P = ⟨U P + 1, by omega⟩ := by simp [hU']
  refine ⟨U', ?_, ?_⟩
  · rw [← hrest, rem]
    refine remFrom_skip chOf 0 (Nat.zero_le _) fun j _ hj => ?_
    rw [hU', Function.update_of_ne (fun h' => by subst h'; omega)]
    exact hmin j hj
  have s4 : SD M e (.fR q (t h), P, rep chOf t U (mk h)) (.bL y, P, rep chOf t U' (mk h)) := by
    have := next_of (M := M) (e := e) (q := .fR q (t h)) (q' := .bL y) (h := P)
      (T := rep chOf t U (mk h)) (x' := ⟨t P, chOf P, ⟨U P + 1, by omega⟩, mk h P, tagOf P⟩)
      (d := .stay) ?_
    · rwa [rep_update, Function.update_eq_self, Function.update_eq_self] at this
    · dsimp only [dstep, rep]
      rw [dite_eq_left hup]
      simp [hslot, hy]
  have s7 : SD M e (.bR y, h, rep chOf t U' (mk h))
      (.run y.1, move h y.2.2, rep chOf (Function.update t h y.2.1) U' fun _ => false) := by
    have := next_of (M := M) (e := e) (q := .bR y) (q' := .run y.1) (h := h)
      (T := rep chOf t U' (mk h)) (x' := ⟨y.2.1, chOf h, U' h, false, tagOf h⟩) (d := y.2.2) ?_
    · rwa [rep_update, Function.update_eq_self, mk_clear] at this
    · simp [dstep, rep, mk]
  have w1 := fetch_start (M := M) chOf t U hq hb (e := e)
  have w2 := fR_walk (M := M) (e := e) chOf t U (mk h) q (t h) P.isLt hmin 0 (Nat.zero_le _)
  have w5 := bL_walk (M := M) (e := e) chOf t U' (mk h) y P P.isLt
  have w6 := bR_walk (M := M) (e := e) chOf t U' (mk h) y h.isLt
    (fun j hj => by
      simp only [mk, decide_eq_false_iff_not]
      exact fun h' => by subst h'; omega) 0 (Nat.zero_le _)
  have r : ReflTransGen (SD M e) (.run q, h, rep chOf t U fun _ => false)
      (.bR y, h, rep chOf t U' (mk h)) :=
    (w1.trans w2).trans (.head s4 (w5.trans w6))
  exact TransGen.tail' r s7

/-- **A branching step without a valid choice: `D` gets stuck.** -/
theorem stuck_br {q : σ} {h : Fin (n + 2)} (hq : q ∉ M.accept) (hb : Br M q (t h))
    (hno : ∀ y rest, rem chOf U = some y :: rest → y ∉ M.step q (t h)) :
    ∃ Z, ReflTransGen (SD M e) (.run q, h, rep chOf t U fun _ => false) Z ∧
      (∀ z, ¬ SD M e Z z) ∧ Z.1 ∉ (D M c e).accept := by
  have w1 := fetch_start (M := M) chOf t U hq hb (e := e)
  by_cases hex : ∃ k, ∃ hk : k < n + 2, (U ⟨k, hk⟩ : ℕ) < c
  · obtain ⟨P, hup, hmin⟩ := first_free U hex
    have hr : rem chOf U = chOf P ⟨U P, hup⟩ ::
        remFrom chOf (Function.update U P ⟨U P + 1, by omega⟩) P := by
      rw [rem, remFrom_skip chOf 0 (Nat.zero_le _) (fun j _ hj => hmin j hj),
        remFrom_head chOf P hup]
    have w2 := fR_walk (M := M) (e := e) chOf t U (mk h) q (t h) P.isLt hmin 0 (Nat.zero_le _)
    refine ⟨_, w1.trans w2, stuck_of ?_, by simp [D]⟩
    dsimp only [dstep, rep]
    rw [dite_eq_left hup]
    rcases hs : chOf P ⟨U P, hup⟩ with _ | y
    · simp
    · rw [hs] at hr
      simp [hno y _ hr]
  · have hall := no_free U hex
    have w2 := fR_walk (M := M) (e := e) chOf t U (mk h) q (t h) (p := n + 1) (by omega)
      (fun j _ => hall j) 0 (Nat.zero_le _)
    refine ⟨_, w1.trans w2, stuck_of ?_, by simp [D]⟩
    have hR : tagOf (⟨n + 1, by omega⟩ : Fin (n + 2)) = .R := by rw [Guess.tag_R]
    simp [dstep, rep, hall, hR]

/-- **No move of `M`: `D` is stuck.** -/
theorem stuck_none {q : σ} {h : Fin (n + 2)} (hq : q ∉ M.accept)
    (h1 : ¬ ∃ y, M.step q (t h) = {y}) (hb : ¬ Br M q (t h)) (z) :
    ¬ SD M e (.run q, h, rep chOf t U fun _ => false) z := by
  refine stuck_of ?_ z
  dsimp only [dstep, rep]
  rw [ite_eq_right hq]
  split
  · next h2 => exact absurd h2 h1
  · simp

/-- **`D` halts in accepting states.** -/
theorem stuck_acc {q : σ} {h : Fin (n + 2)} {T : Fin (n + 2) → Cl σ Γ c} (hq : q ∈ M.accept) (z) :
    ¬ SD M e (.run q, h, T) z := by
  refine stuck_of ?_ z
  simp only [dstep]
  rw [ite_eq_left hq]

/-! ### `D` follows the replay -/

/-- **Completeness**: replay runs are runs of `D`. -/
theorem complete {a b : Config Γ σ n × List (Option (Mv σ Γ))} (hr : ReflTransGen (RS M) a b) :
    ∀ U : Fin (n + 2) → Fin (c + 1), rem chOf U = a.2 → ∃ U', rem chOf U' = b.2 ∧
      ReflTransGen (SD M e) (.run a.1.1, a.1.2.1, rep chOf a.1.2.2 U fun _ => false)
        (.run b.1.1, b.1.2.1, rep chOf b.1.2.2 U' fun _ => false) := by
  induction hr using ReflTransGen.head_induction_on with
  | refl => intro U hU; exact ⟨U, hU, .refl⟩
  | head hs _ ih =>
    intro U hU
    cases hs with
    | @det c₀ cs x hq hx =>
      obtain ⟨U', hU', hr⟩ := ih U hU
      exact ⟨U', hU', .head (sim_det (M := M) (e := e) chOf c₀.2.2 U hq hx) hr⟩
    | @br c₀ cs x hq hb hx =>
      obtain ⟨U₁, hU₁, h1⟩ := sim_br (M := M) (e := e) chOf c₀.2.2 U hq hb hx hU
      obtain ⟨U', hU', hr⟩ := ih U₁ hU₁
      exact ⟨U', hU', h1.to_reflTransGen.trans hr⟩

end Runs

/-! ## Determinism: counted acceptance -/

section Count

variable {C : Type} (R : C → C → Prop) (A : C → Prop)

/-- Acceptance after exactly `k` steps. -/
inductive AccIn : ℕ → C → Prop
  | done {x : C} : A x → AccIn 0 x
  | step {k : ℕ} {x y : C} : R x y → AccIn k y → AccIn (k + 1) x

variable {R A}

theorem accIn_of_rtg {x y : C} (h : ReflTransGen R x y) (hy : A y) : ∃ k, AccIn R A k x := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .done hy⟩
  | head hs _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .step hs hk⟩

theorem AccIn.reach {k : ℕ} {x : C} (h : AccIn R A k x) : ∃ y, ReflTransGen R x y ∧ A y := by
  induction h with
  | done ha => exact ⟨_, .refl, ha⟩
  | step hs _ ih =>
    obtain ⟨y, hy, ha⟩ := ih
    exact ⟨y, .head hs hy, ha⟩

variable (hdet : ∀ x y z, R x y → R x z → y = z) (hA : ∀ x y, A x → ¬ R x y)
include hdet hA

theorem AccIn.next {k : ℕ} {x y : C} (h : AccIn R A k x) (hs : R x y) :
    ∃ k', k = k' + 1 ∧ AccIn R A k' y := by
  cases h with
  | done ha => exact absurd hs (hA _ _ ha)
  | step hs' hk =>
    rw [hdet _ _ _ hs hs']
    exact ⟨_, rfl, hk⟩

theorem AccIn.tg {k : ℕ} {x y : C} (h : AccIn R A k x) (ht : TransGen R x y) :
    ∃ k' < k, AccIn R A k' y := by
  induction ht with
  | single hs =>
    obtain ⟨k', rfl, hk⟩ := h.next hdet hA hs
    exact ⟨k', by omega, hk⟩
  | tail _ hs ih =>
    obtain ⟨k', hlt, hk⟩ := ih
    obtain ⟨k'', rfl, hk'⟩ := hk.next hdet hA hs
    exact ⟨k'', by omega, hk'⟩

/-- A deterministic machine that accepts from `x` cannot get stuck elsewhere. -/
theorem AccIn.stuck {k : ℕ} {x z : C} (h : AccIn R A k x) (hz : ReflTransGen R x z)
    (hst : ∀ u, ¬ R z u) : A z := by
  obtain ⟨y, hy, ha⟩ := h.reach
  have hyz := DetCompl.det_to_stuck hdet hy hz hst
  rcases hyz.cases_head with rfl | ⟨u, hu, -⟩
  · exact ha
  · exact absurd hu (hA _ _ ha)

end Count

section Sound

variable {K : ℕ} (e : B σ Γ c ≃ Fin (K + 1)) {n : ℕ} (chOf : Fin (n + 2) → B σ Γ c)

theorem acc_run {q : σ} : DS.run q ∈ (D M c e).accept ↔ q ∈ M.accept := by
  simp [D]

theorem acc_stuck (x y : Config (Cl σ Γ c) (DS σ Γ) n) (hx : x.1 ∈ (D M c e).accept) :
    ¬ SD M e x y := by
  obtain ⟨s, h, T⟩ := x
  obtain ⟨q, hq, rfl⟩ := hx
  exact stuck_acc hq y

theorem sd_det (x y z : Config (Cl σ Γ c) (DS σ Γ) n) (h1 : SD M e x y) (h2 : SD M e x z) :
    y = z := DLBA.next_unique _ h1 h2

/-- **Soundness**: if `D` accepts, the replay accepts. -/
theorem sound : ∀ (k : ℕ) (q : σ) (h : Fin (n + 2)) (t : Fin (n + 2) → Γ)
    (U : Fin (n + 2) → Fin (c + 1)),
    AccIn (SD M e) (fun x => x.1 ∈ (D M c e).accept) k (.run q, h, rep chOf t U fun _ => false) →
    ∃ d rest, ReflTransGen (RS M) (((q, h, t) : Config Γ σ n), rem chOf U) (d, rest) ∧
      d.1 ∈ M.accept := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro q h t U hk
    have hdet := sd_det (M := M) (e := e) (n := n)
    have hA := acc_stuck (M := M) (e := e) (n := n)
    by_cases hq : q ∈ M.accept
    · exact ⟨_, _, .refl, hq⟩
    by_cases h1 : ∃ y, M.step q (t h) = {y}
    · obtain ⟨x, hx⟩ := h1
      obtain ⟨k', hk', hA'⟩ := hk.tg hdet hA (.single (sim_det (M := M) (e := e) chOf t U hq hx))
      obtain ⟨d, rest, hr, hd⟩ := ih k' hk' _ _ _ _ hA'
      exact ⟨d, rest, .head (RS.det hq hx) hr, hd⟩
    by_cases hb : Br M q (t h)
    · by_cases hv : ∃ y rest, rem chOf U = some y :: rest ∧ y ∈ M.step q (t h)
      · obtain ⟨y, rest, hr, hy⟩ := hv
        obtain ⟨U', hU', ht⟩ := sim_br (M := M) (e := e) chOf t U hq hb hy hr
        obtain ⟨k', hk', hA'⟩ := hk.tg hdet hA ht
        obtain ⟨d, rest', hr', hd⟩ := ih k' hk' _ _ _ _ hA'
        rw [hU'] at hr'
        exact ⟨d, rest', .head (hr ▸ RS.br hq hb hy) hr', hd⟩
      · obtain ⟨Z, hZ, hst, hnA⟩ := stuck_br (M := M) (e := e) chOf t U hq hb
          fun y rest hr hy => hv ⟨y, rest, hr, hy⟩
        exact absurd (hk.stuck hdet hA hZ hst) hnA
    · have := hk.stuck hdet hA .refl (stuck_none (M := M) (e := e) chOf t U hq h1 hb)
      exact absurd ((acc_run (M := M) (e := e)).1 this) hq

end Sound

/-! ## The initial tape -/

section Init

variable {K : ℕ} (e : B σ Γ c ≃ Fin (K + 1)) (w : List α) (γ : List (B σ Γ c))

/-- The certificate letter at cell `j` (none on the endmarkers). -/
def chOf0 (j : Fin (w.length + 2)) : B σ Γ c :=
  if h : 0 < (j : ℕ) ∧ (j : ℕ) - 1 < γ.length then γ[(j : ℕ) - 1] else fun _ => none

/-- No choice is used yet; the endmarkers have none. -/
def U0 (j : Fin (w.length + 2)) : Fin (c + 1) :=
  if 0 < (j : ℕ) ∧ (j : ℕ) < w.length + 1 then 0 else Fin.last c

variable {w γ}

theorem rem_init (hl : γ.length = w.length) : rem (chOf0 w γ) (U0 (c := c) w) = chs γ := by
  have key : ∀ m i, i + m = w.length → remFrom (chOf0 w γ) (U0 (c := c) w) (i + 1) =
      chs (γ.drop i) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      rw [remFrom_lt _ _ (by omega), remFrom_ge _ _ (by omega)]
      simp [U0, show ¬ (i + 1 < w.length + 1) by omega,
        List.drop_eq_nil_of_le (by omega : γ.length ≤ i), chs]
    | succ m ih =>
      intro i hi
      rw [remFrom_lt _ _ (by omega), ih (i + 1) (by omega)]
      have hd : chs (γ.drop i) = List.ofFn γ[i] ++ chs (γ.drop (i + 1)) := by
        rw [List.drop_eq_getElem_cons (by omega : i < γ.length)]; rfl
      rw [hd]
      congr 1
      simp [U0, chOf0, show i < γ.length by omega, show i + 1 < w.length + 1 by omega]
  rw [rem, remFrom_lt _ _ (by omega), key w.length 0 (by omega)]
  simp [U0, chs]

theorem init_eq (hl : γ.length = w.length) (j : Fin (w.length + 2)) :
    rep (chOf0 w γ) (M.initTape w) (U0 w) (fun _ => false) j =
      (D M c e).toNLBA.initTape (w.zip (γ.map e)) ⟨j, by simp [hl]⟩ := by
  simp only [rep, NLBA.initTape, DLBA.toNLBA, D, chOf0, U0, tagOf, List.length_zip,
    List.length_map, hl, min_self]
  by_cases h0 : (j : ℕ) = 0
  · simp [h0]
  · by_cases h1 : (j : ℕ) - 1 < w.length
    · simp [h0, h1, show (j : ℕ) ≠ w.length + 1 by omega, show 0 < (j : ℕ) by omega,
        show (j : ℕ) < w.length + 1 by omega]
    · simp [show (j : ℕ) = w.length + 1 by omega]

/-- **`D` accepts `w` with certificate `γ` iff the replay of `chs γ` accepts.** -/
theorem mem_D (hl : γ.length = w.length) :
    w.zip (γ.map e) ∈ (D M c e).accepts ↔
      ∃ d rest, ReflTransGen (RS M) (M.init w, chs γ) (d, rest) ∧ d.1 ∈ M.accept := by
  set u := w.zip (γ.map e)
  have hu : u.length = w.length := by simp [u, hl]
  let P : ∀ n : ℕ, (Fin (n + 2) → Cl σ Γ c) → Prop := fun n T =>
    ∃ x, ReflTransGen (D M c e).toNLBA.Next ((.run M.start, 0, T) : Config _ _ n) x ∧
      x.1 ∈ (D M c e).accept
  have htr : ∀ {n} (hn : u.length = n) (T : Fin (n + 2) → Cl σ Γ c),
      (∀ j : Fin (n + 2), T j = (D M c e).toNLBA.initTape u ⟨j, by omega⟩) →
      (P n T ↔ P u.length ((D M c e).toNLBA.initTape u)) := by
    intro n hn T hT
    subst hn
    rw [show T = (D M c e).toNLBA.initTape u from funext hT]
  have hacc : u ∈ (D M c e).accepts ↔ P u.length ((D M c e).toNLBA.initTape u) := Iff.rfl
  rw [hacc, ← htr hu _ (init_eq e hl)]
  constructor
  · rintro ⟨x, hx, ha⟩
    obtain ⟨k, hk⟩ := accIn_of_rtg (R := SD M e) (A := fun x => x.1 ∈ (D M c e).accept) hx ha
    have := sound e (chOf0 w γ) k M.start 0 (M.initTape w) (U0 w) hk
    rwa [rem_init hl] at this
  · rintro ⟨d, rest, hr, hd⟩
    obtain ⟨U', -, hD⟩ := complete (M := M) (e := e) (chOf0 w γ) hr (U0 w) (rem_init hl)
    exact ⟨_, hD, (acc_run (M := M) (e := e)).2 hd⟩

end Init

/-! ## The theorem -/

theorem proj_D {K : ℕ} (e : B σ Γ c ≃ Fin (K + 1)) (hB : Budget M fun n => c * n) :
    Guess.Proj (D M c e).accepts = M.accepts := by
  ext w
  constructor
  · rintro ⟨γ, hl, hw⟩
    have hγ : (γ.map e.symm).map e = γ := by simp
    rw [← hγ] at hw
    obtain ⟨d, rest, hr, hd⟩ := (mem_D e (by simpa using hl)).1 hw
    exact ⟨d, rs_sound hr, hd⟩
  · intro hw
    obtain ⟨k, x, hx, hxa, hk⟩ := hB w hw
    have hk' : k ≤ c * w.length := hk
    obtain ⟨cs, hcs, H⟩ := replay_of_crun hx hxa
    obtain ⟨γ, hl, hγ⟩ := chunk c w.length (cs.map some) (by simp; omega)
    obtain ⟨d, hr, hd⟩ := H (List.replicate (c * w.length - (cs.map some).length) none)
    exact ⟨γ.map e, by simp [hl], (mem_D e hl).2 ⟨d, _, by rw [hγ]; exact hr, hd⟩⟩

instance [Fintype σ] [Fintype Γ] : Fintype (Cl σ Γ c) :=
  Fintype.ofEquiv (Γ × B σ Γ c × Fin (c + 1) × Bool × Tg)
    ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩,
      fun x => (x.g, x.ch, x.u, x.hd, x.tag), fun _ => rfl, fun _ => rfl⟩

instance [Fintype σ] [Fintype Γ] : Fintype (DS σ Γ) :=
  Fintype.ofEquiv (σ ⊕ (σ × Γ) ⊕ (σ × Γ) ⊕ Mv σ Γ ⊕ Mv σ Γ)
    ⟨fun | .inl q => .run q | .inr (.inl (q, g)) => .fL q g | .inr (.inr (.inl (q, g))) => .fR q g
         | .inr (.inr (.inr (.inl x))) => .bL x | .inr (.inr (.inr (.inr x))) => .bR x,
      fun | .run q => .inl q | .fL q g => .inr (.inl (q, g)) | .fR q g => .inr (.inr (.inl (q, g)))
          | .bL x => .inr (.inr (.inr (.inl x))) | .bR x => .inr (.inr (.inr (.inr x))),
      by intro x; rcases x with q | ⟨q, g⟩ | ⟨q, g⟩ | x | x <;> rfl,
      by intro x; cases x <;> rfl⟩

/-- **A linear budget of guesses does not help**: if every accepted word of length `n` has an
accepting run with at most `c · n` branching steps, then `M`'s language is deterministic
context-sensitive. -/
theorem dcsl_of_budget [Finite σ] [Finite Γ] (c : ℕ) (hB : Budget M fun n => c * n) :
    M.accepts ∈ DCSL α := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite Γ
  have hpos : 0 < Fintype.card (B σ Γ c) := Fintype.card_pos_iff.2 ⟨fun _ => none⟩
  let e : B σ Γ c ≃ Fin (Fintype.card (B σ Γ c) - 1 + 1) :=
    (Fintype.equivFin _).trans (finCongr (by omega))
  rw [← proj_D e hB]
  exact Guess.dcsl_proj ⟨_, _, inferInstance, inferInstance, D M c e, rfl⟩

/-! ## Every NLBA has an exponential budget

So the budget measures exactly how far an NLBA is from a DLBA: budget `c · n` is deterministic
(`dcsl_of_budget`), and budget `b ^ (n + 2)` is everything (`budget_exp`). -/

theorem Budget.mono {f g : ℕ → ℕ} (h : Budget M f) (hfg : ∀ n, f n ≤ g n) : Budget M g :=
  fun w hw => (h w hw).imp fun _ ⟨c, hc, ha, hk⟩ => ⟨c, hc, ha, hk.trans (hfg _)⟩

theorem CRun.le {n k : ℕ} {c d : Config Γ σ n} (h : CRun M k c d) :
    ∀ {e}, M.Next d e → ∃ k' ≤ k + 1, CRun M k' c e := by
  induction h with
  | refl c =>
    intro e hn
    exact ⟨_, by split_ifs <;> omega, .step hn (.refl e)⟩
  | @step k c c' d hs _ ih =>
    intro e hn
    obtain ⟨k', hk', hr⟩ := ih hn
    exact ⟨_, by split_ifs <;> omega, .step hs hr⟩

theorem crun_of_within {n : ℕ} {c : Config Γ σ n} :
    ∀ {j} {d}, Savitch.Within M.Next j c d → ∃ k ≤ j, CRun M k c d
  | 0, d, h => by
    obtain rfl : c = d := h
    exact ⟨0, le_rfl, .refl c⟩
  | j + 1, d, h => by
    rcases h with h | ⟨x, hx, hn⟩
    · obtain ⟨k, hk, hr⟩ := crun_of_within h
      exact ⟨k, by omega, hr⟩
    · obtain ⟨k, hk, hr⟩ := crun_of_within hx
      obtain ⟨k', hk', hr'⟩ := hr.le hn
      exact ⟨k', by omega, hr'⟩

variable [Fintype Γ] [Fintype σ]

/-- An accepting run need not repeat a configuration, so it branches at most `#configs` times. -/
theorem budget_card : Budget M fun n => Fintype.card (Config Γ σ n) := by
  rintro w ⟨d, hd, ha⟩
  obtain ⟨k, hk, hr⟩ := crun_of_within (Savitch.reflTransGen_iff_within_card.1 hd)
  exact ⟨k, d, hr, ha, hk⟩

/-- **Every NLBA has budget `b ^ (n + 2)`**, with `b = 2 · |σ| · |Γ|`. -/
theorem budget_exp : Budget M fun n => (2 * Fintype.card σ * Fintype.card Γ) ^ (n + 2) := by
  refine budget_card.mono fun n => ?_
  rw [config_card, mul_pow, mul_pow]
  have h2 : 1 ≤ Fintype.card σ := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have h1 : Fintype.card σ ≤ Fintype.card σ ^ (n + 2) := Nat.le_self_pow (by omega) _
  have h3 : n + 2 ≤ 2 ^ (n + 2) := (Nat.lt_two_pow_self).le
  calc Fintype.card σ * ((n + 2) * Fintype.card Γ ^ (n + 2))
      ≤ Fintype.card σ ^ (n + 2) * (2 ^ (n + 2) * Fintype.card Γ ^ (n + 2)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h3)
    _ = 2 ^ (n + 2) * Fintype.card σ ^ (n + 2) * Fintype.card Γ ^ (n + 2) := by ring

end Automata.LBA.Replay
