/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.DetCompl

/-!
# Block encodings: CSL and DCSL are closed under inverse block encodings

A **block encoding** writes each letter `a` of a word as a block `h a` of `k + 1`
symbols, and adds a prefix `p` and a suffix `s` of `k` symbols each:
```
  enc w = p ++ h w₁ ++ h w₂ ++ … ++ h wₙ ++ s        (length (n + 2)(k + 1) - 2)
```
The LBA tape of `enc w`, with its two endmarkers, has exactly `(n + 2) · (k + 1)` cells,
which split into `n + 2` blocks of `k + 1` cells:
`⊢ p | h w₁ | … | h wₙ | s ⊣`.

**Theorem.** If `U` is an LBA, then `{w | enc w ∈ L(U)}` is accepted by an LBA
`blockNLBA U` that works on `⊢ w ⊣` directly: each of its cells holds a whole block of
`U`'s tape, and its state remembers `U`'s state and the head's offset inside the block.
Every step of `U` is **one** step of `blockNLBA U` (moving to the neighbouring block only
when `U` leaves the current block), so the simulation is exact. A deterministic `U`
gives a deterministic simulator.

This is the reduction step for a complete problem: an LBA for `L(M)` can be obtained
from an LBA for a "universal" language through a block encoding of `M`'s inputs.
-/

namespace Automata.LBA

namespace BlockSim

open DetCompl (Tag tagOf)

variable {α β Γ σ : Type} (k : ℕ)

/-- A cell of the simulator: a block of `k + 1` cells of `U`, and a position tag. -/
abbrev BCell (Γ : Type) (k : ℕ) : Type := (Fin (k + 1) → Γ) × Tag

/-- How a move of `U` acts on (offset in the block, move of the simulator). -/
def bmove (t : Tag) (r : Fin (k + 1)) : Dir → Fin (k + 1) × Dir
  | .stay => (r, .stay)
  | .right => if h : (r : ℕ) + 1 < k + 1 then (⟨r + 1, h⟩, .stay)
      else if t = .R then (r, .stay) else (0, .right)
  | .left => if h : 0 < (r : ℕ) then (⟨r - 1, by omega⟩, .stay)
      else if t = .L then (r, .stay) else (Fin.last k, .left)

variable (U : NLBA β Γ σ)

/-- Symbol `r` of a list, as written on `U`'s tape. -/
def emb (l : List β) (r : ℕ) : Γ :=
  match l[r]? with
  | some b => U.embed b
  | none => U.rmark

/-- The simulator's moves. -/
def bstep (q : σ × Fin (k + 1)) (c : BCell Γ k) : Set ((σ × Fin (k + 1)) × BCell Γ k × Dir) :=
  {y | ∃ m ∈ U.step q.1 (c.1 q.2), y = ((m.1, (bmove k c.2 q.2 m.2.2).1),
    (Function.update c.1 q.2 m.2.1, c.2), (bmove k c.2 q.2 m.2.2).2)}

/-- **The block simulator.** -/
def blockNLBA (p s : List β) (h : α → List β) : NLBA α (BCell Γ k) (σ × Fin (k + 1)) where
  embed a := (fun r => emb U (h a) r, .M)
  lmark := (fun r => if (r : ℕ) = 0 then U.lmark else emb U p (r - 1), .L)
  rmark := (fun r => if (r : ℕ) = k then U.rmark else emb U s r, .R)
  step := bstep k U
  start := (U.start, 0)
  accept := {x | x.1 ∈ U.accept}

/-! ## Positions -/

theorem divmod (i r : ℕ) (hr : r < k + 1) :
    (i * (k + 1) + r) / (k + 1) = i ∧ (i * (k + 1) + r) % (k + 1) = r := by
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

section Sim

variable {n N : ℕ} (hN : N + 2 = (n + 2) * (k + 1))
include hN

/-- The cell of `U` at offset `r` of block `i`. -/
def pos (i : Fin (n + 2)) (r : Fin (k + 1)) : Fin (N + 2) :=
  ⟨i * (k + 1) + r, by
    have := i.isLt; have := r.isLt
    rw [hN]; nlinarith⟩

theorem blk_lt (j : Fin (N + 2)) : (j : ℕ) / (k + 1) < n + 2 :=
  Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hN]; exact j.isLt)

/-- `U`'s tape, read off the simulator's tape. -/
def tape (B : Fin (n + 2) → BCell Γ k) : Fin (N + 2) → Γ := fun j =>
  (B ⟨j / (k + 1), blk_lt k hN j⟩).1 ⟨j % (k + 1), Nat.mod_lt _ (by omega)⟩

/-- **The configuration of `U` that a simulator configuration stands for.** -/
def psi (a : Config (BCell Γ k) (σ × Fin (k + 1)) n) : Config Γ σ N :=
  (a.1.1, pos k hN a.2.1 a.1.2, tape k hN a.2.2)

omit hN in
/-- The tags are the position tags. -/
def Tagged (B : Fin (n + 2) → BCell Γ k) : Prop := ∀ i, (B i).2 = tagOf i

theorem tape_pos (B : Fin (n + 2) → BCell Γ k) (i : Fin (n + 2)) (r : Fin (k + 1)) :
    tape k hN B (pos k hN i r) = (B i).1 r := by
  obtain ⟨h1, h2⟩ := divmod k i r r.isLt
  simp only [tape, pos, h1, h2, Fin.eta]

omit hN in
theorem tagOf_L {i : Fin (n + 2)} : tagOf i = .L ↔ (i : ℕ) = 0 := by
  unfold tagOf; split_ifs <;> simp_all

omit hN in
theorem tagOf_R {i : Fin (n + 2)} : tagOf i = .R ↔ (i : ℕ) = n + 1 := by
  unfold tagOf; split_ifs <;> simp_all

omit hN in
theorem move_right_val {m : ℕ} (x : Fin (m + 1)) :
    (move x .right : ℕ) = if (x : ℕ) + 1 < m + 1 then (x : ℕ) + 1 else x := by
  simp only [move]; split_ifs <;> rfl

omit hN in
theorem move_left_val {m : ℕ} (x : Fin (m + 1)) : (move x .left : ℕ) = x - 1 := rfl

omit hN in
theorem move_stay_val {m : ℕ} (x : Fin (m + 1)) : (move x .stay : ℕ) = x := rfl

theorem pos_val (i : Fin (n + 2)) (r : Fin (k + 1)) :
    (pos k hN i r : ℕ) = i * (k + 1) + r := rfl

/-- **Moves agree.** -/
theorem pos_move (i : Fin (n + 2)) (r : Fin (k + 1)) (d : Dir) :
    pos k hN (move i (bmove k (tagOf i) r d).2) (bmove k (tagOf i) r d).1 =
      move (pos k hN i r) d := by
  have hi := i.isLt
  have hr := r.isLt
  have e1 : ((i : ℕ) + 1) * (k + 1) = i * (k + 1) + (k + 1) := Nat.succ_mul _ _
  have hle : (i : ℕ) * (k + 1) + (k + 1) ≤ N + 2 := by
    rw [hN, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hR : (i : ℕ) ≠ n + 1 ∨ (i : ℕ) * (k + 1) + (k + 1) = N + 2 := by
    by_cases h : (i : ℕ) = n + 1
    · right; rw [h, hN, ← Nat.succ_mul]
    · left; exact h
  have hR' : (i : ℕ) = n + 1 ∨ (i : ℕ) * (k + 1) + (k + 1) + (k + 1) ≤ N + 2 := by
    by_cases h : (i : ℕ) = n + 1
    · left; exact h
    · right; rw [hN, ← Nat.succ_mul, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
  have hL : (i : ℕ) = 0 ∨ k + 1 ≤ (i : ℕ) * (k + 1) := by
    by_cases h : (i : ℕ) = 0
    · left; exact h
    · right; exact Nat.le_mul_of_pos_left _ (by omega)
  have hL' : (i : ℕ) ≠ 0 ∨ (i : ℕ) * (k + 1) = 0 := by
    by_cases h : (i : ℕ) = 0
    · right; rw [h, zero_mul]
    · left; exact h
  have hL'' : (i : ℕ) = 0 ∨ ((i : ℕ) - 1) * (k + 1) + (k + 1) = i * (k + 1) := by
    by_cases h : (i : ℕ) = 0
    · left; exact h
    · right; rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  cases d with
  | stay => rfl
  | right =>
    simp only [bmove]
    split_ifs with h1 h2 <;>
      simp only [Fin.ext_iff, pos_val, move_right_val, move_stay_val, Fin.val_zero,
        add_zero]
    · have hc : (i : ℕ) * (k + 1) + r + 1 < N + 1 + 1 := by omega
      simp only [hc, ↓reduceIte]; omega
    · rw [tagOf_R] at h2
      have hc : ¬ (i : ℕ) * (k + 1) + r + 1 < N + 1 + 1 := by omega
      simp only [hc, ↓reduceIte]
    · rw [tagOf_R] at h2
      have hc1 : (i : ℕ) + 1 < n + 1 + 1 := by omega
      have hc : (i : ℕ) * (k + 1) + r + 1 < N + 1 + 1 := by omega
      simp only [hc, hc1, ↓reduceIte]; omega
  | left =>
    simp only [bmove]
    split_ifs <;>
      simp only [Fin.ext_iff, pos_val, move_left_val, move_stay_val, Fin.val_last] <;>
      (try simp only [tagOf_L] at *) <;> omega

/-- **Writes agree.** -/
theorem tape_update (B : Fin (n + 2) → BCell Γ k) (i : Fin (n + 2)) (r : Fin (k + 1)) (g : Γ) :
    tape k hN (Function.update B i (Function.update (B i).1 r g, (B i).2)) =
      Function.update (tape k hN B) (pos k hN i r) g := by
  funext j
  by_cases hj : j = pos k hN i r
  · subst hj
    rw [tape_pos]
    simp
  · rw [Function.update_of_ne hj]
    simp only [tape]
    by_cases hI : (⟨(j : ℕ) / (k + 1), blk_lt k hN j⟩ : Fin (n + 2)) = i
    · rw [hI, Function.update_self]
      have hR : (⟨(j : ℕ) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) ≠ r := by
        intro hR
        apply hj
        ext
        simp only [pos]
        rw [← Fin.val_eq_of_eq hI, ← Fin.val_eq_of_eq hR]
        exact (Nat.div_add_mod' j (k + 1)).symm
      simp only [Function.update_of_ne hR]
    · rw [Function.update_of_ne hI]

theorem tape_eq (B : Fin (n + 2) → BCell Γ k) (g : Fin (N + 2) → Γ)
    (hB : ∀ i r, (B i).1 r = g (pos k hN i r)) : tape k hN B = g := by
  funext j
  simp only [tape]
  rw [hB]
  congr 1
  exact Fin.ext (Nat.div_add_mod' j (k + 1))

/-! ## One step of `U` is one step of the simulator -/

omit hN in
/-- The successor of a configuration of `U` under the move `m`. -/
def usucc (c : Config Γ σ N) (m : σ × Γ × Dir) : Config Γ σ N :=
  (m.1, move c.2.1 m.2.2, Function.update c.2.2 c.2.1 m.2.1)

omit hN in
theorem unext_iff (c c' : Config Γ σ N) :
    U.Next c c' ↔ ∃ m ∈ U.step c.1 (c.2.2 c.2.1), c' = usucc c m := by
  constructor
  · rintro ⟨q', g', d, hm, rfl⟩
    exact ⟨_, hm, rfl⟩
  · rintro ⟨⟨q', g', d⟩, hm, rfl⟩
    exact ⟨q', g', d, hm, rfl⟩

omit hN in
/-- The successor of a simulator configuration under the move `m` of `U`. -/
def bsucc (a : Config (BCell Γ k) (σ × Fin (k + 1)) n) (m : σ × Γ × Dir) :
    Config (BCell Γ k) (σ × Fin (k + 1)) n :=
  ((m.1, (bmove k (a.2.2 a.2.1).2 a.1.2 m.2.2).1),
    move a.2.1 (bmove k (a.2.2 a.2.1).2 a.1.2 m.2.2).2,
    Function.update a.2.2 a.2.1
      (Function.update (a.2.2 a.2.1).1 a.1.2 m.2.1, (a.2.2 a.2.1).2))

omit hN in
theorem bnext_iff (p s : List β) (f : α → List β)
    (a b : Config (BCell Γ k) (σ × Fin (k + 1)) n) :
    (blockNLBA k U p s f).Next a b ↔
      ∃ m ∈ U.step a.1.1 ((a.2.2 a.2.1).1 a.1.2), b = bsucc k a m := by
  constructor
  · rintro ⟨q', g', d, ⟨m, hm, he⟩, rfl⟩
    refine ⟨m, hm, ?_⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    rfl
  · rintro ⟨m, hm, rfl⟩
    exact ⟨_, _, _, ⟨m, hm, rfl⟩, rfl⟩

omit hN in
theorem tagged_bsucc (a : Config (BCell Γ k) (σ × Fin (k + 1)) n) (ha : Tagged k a.2.2)
    (m : σ × Γ × Dir) : Tagged k (bsucc k a m).2.2 := by
  intro j
  simp only [bsucc]
  by_cases hj : j = a.2.1
  · subst hj
    rw [Function.update_self]
    exact ha _
  · rw [Function.update_of_ne hj]
    exact ha j

/-- **The step correspondence.** -/
theorem psi_bsucc (a : Config (BCell Γ k) (σ × Fin (k + 1)) n) (ha : Tagged k a.2.2)
    (m : σ × Γ × Dir) : psi k hN (bsucc k a m) = usucc (psi k hN a) m := by
  obtain ⟨⟨q, r⟩, i, B⟩ := a
  simp only [psi, bsucc, usucc]
  rw [tape_update, ha i, pos_move]

theorem read_psi (a : Config (BCell Γ k) (σ × Fin (k + 1)) n) :
    (psi k hN a).2.2 (psi k hN a).2.1 = (a.2.2 a.2.1).1 a.1.2 :=
  tape_pos k hN _ _ _

/-- Simulator runs give runs of `U`. -/
theorem reach_fwd (p s : List β) (f : α → List β)
    {a b : Config (BCell Γ k) (σ × Fin (k + 1)) n} (ha : Tagged k a.2.2)
    (hab : Relation.ReflTransGen (blockNLBA k U p s f).Next a b) :
    Relation.ReflTransGen U.Next (psi k hN a) (psi k hN b) ∧ Tagged k b.2.2 := by
  induction hab with
  | refl => exact ⟨.refl, ha⟩
  | tail _ hbc ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨m, hm, rfl⟩ := (bnext_iff k U p s f _ _).1 hbc
    refine ⟨ih1.tail ?_, tagged_bsucc k _ ih2 m⟩
    rw [psi_bsucc k hN _ ih2]
    refine (unext_iff U _ _).2 ⟨m, ?_, rfl⟩
    rw [read_psi]
    exact hm

/-- Runs of `U` give simulator runs. -/
theorem reach_bwd (p s : List β) (f : α → List β)
    {a : Config (BCell Γ k) (σ × Fin (k + 1)) n} (ha : Tagged k a.2.2) {c : Config Γ σ N}
    (hc : Relation.ReflTransGen U.Next (psi k hN a) c) :
    ∃ b, Relation.ReflTransGen (blockNLBA k U p s f).Next a b ∧ psi k hN b = c := by
  induction hc with
  | refl => exact ⟨a, .refl, rfl⟩
  | tail _ hcd ih =>
    obtain ⟨b, hb, rfl⟩ := ih
    obtain ⟨m, hm, rfl⟩ := (unext_iff U _ _).1 hcd
    have hbt := (reach_fwd k U hN p s f ha hb).2
    refine ⟨bsucc k b m, hb.tail ((bnext_iff k U p s f _ _).2 ⟨m, ?_, rfl⟩),
      psi_bsucc k hN _ hbt m⟩
    rw [← read_psi k hN]
    exact hm

end Sim

/-! ## The initial configuration -/

omit U in
theorem flat_len (f : α → List β) (hf : ∀ a, (f a).length = k + 1) (w : List α) :
    (w.map f).flatten.length = w.length * (k + 1) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, ih, hf, List.length_cons,
      Nat.succ_mul]
    omega

omit U in
theorem flat_get (f : α → List β) (hf : ∀ a, (f a).length = k + 1) (w : List α) (i r : ℕ)
    (hr : r < k + 1) :
    (w.map f).flatten[i * (k + 1) + r]? = (w[i]?).bind (fun a => (f a)[r]?) := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.flatten_cons]
    cases i with
    | zero =>
      rw [zero_mul, zero_add, List.getElem?_append_left (by rw [hf]; exact hr)]
      simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [hf, Nat.succ_mul]; omega), hf,
        show (i + 1) * (k + 1) + r - (k + 1) = i * (k + 1) + r by rw [Nat.succ_mul]; omega, ih]
      simp

omit k in
theorem emb_congr {l l' : List β} {t t' : ℕ} (h : l[t]? = l'[t']?) : emb U l t = emb U l' t' := by
  unfold emb
  rw [h]

omit k in
theorem initTape_eq (x : List β) (j : Fin (x.length + 2)) :
    U.initTape x j = if (j : ℕ) = 0 then U.lmark else emb U x (j - 1) := by
  unfold NLBA.initTape emb
  split_ifs with h1 h2
  · rfl
  · rw [List.getElem?_eq_getElem h2]
    rfl
  · rw [List.getElem?_eq_none (by omega)]

theorem init_block (p s : List β) (f : α → List β) (hp : p.length = k) (hs : s.length = k)
    (hf : ∀ a, (f a).length = k + 1) (w : List α)
    (hN : (p ++ (w.map f).flatten ++ s).length + 2 = (w.length + 2) * (k + 1))
    (i : Fin (w.length + 2)) (r : Fin (k + 1)) :
    ((blockNLBA k U p s f).initTape w i).1 r =
      U.initTape (p ++ (w.map f).flatten ++ s) (pos k hN i r) := by
  have hF := flat_len k f hf w
  have hr := r.isLt
  have hi := i.isLt
  -- reading the encoding at offset `k + t`
  have gk : ∀ t, (p ++ (w.map f).flatten ++ s)[k + t]? = ((w.map f).flatten ++ s)[t]? := by
    intro t
    rw [List.append_assoc, List.getElem?_append_right (by omega), hp, Nat.add_sub_cancel_left]
  rw [initTape_eq U, pos_val]
  unfold NLBA.initTape
  simp only [blockNLBA]
  by_cases h0 : (i : ℕ) = 0
  · simp only [h0, ↓reduceIte, zero_mul, zero_add]
    split_ifs with hr0
    · rfl
    · apply emb_congr
      rw [List.append_assoc, List.getElem?_append_left (by omega)]
  · have e : ((i : ℕ) - 1) * (k + 1) + (k + 1) = i * (k + 1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have hne : (i : ℕ) * (k + 1) + r ≠ 0 := by omega
    simp only [h0, hne, ↓reduceIte]
    split_ifs with h1
    · -- a middle block
      apply emb_congr
      rw [show (i : ℕ) * (k + 1) + r - 1 = k + ((i - 1) * (k + 1) + r) by omega, gk,
        List.getElem?_append_left (by
          have : ((i : ℕ) - 1) * (k + 1) + (k + 1) ≤ w.length * (k + 1) :=
            by rw [e]; exact Nat.mul_le_mul_right _ (by omega)
          omega),
        flat_get k f hf w _ _ hr, List.getElem?_eq_getElem h1]
      rfl
    · -- the right block
      have hiw : (i : ℕ) = w.length + 1 := by omega
      have hm : (i : ℕ) * (k + 1) = w.length * (k + 1) + (k + 1) := by rw [hiw, Nat.succ_mul]
      change (if (r : ℕ) = k then U.rmark else emb U s r) = _
      split_ifs with hrk
      · unfold emb
        rw [List.getElem?_eq_none]
        simp only [List.length_append, hp, hs, hF]
        omega
      · apply emb_congr
        rw [show (i : ℕ) * (k + 1) + r - 1 = k + ((w.map f).flatten.length + r) by omega,
          gk, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem psi_init (p s : List β) (f : α → List β) (hp : p.length = k) (hs : s.length = k)
    (hf : ∀ a, (f a).length = k + 1) (w : List α)
    (hN : (p ++ (w.map f).flatten ++ s).length + 2 = (w.length + 2) * (k + 1)) :
    psi k hN ((blockNLBA k U p s f).init w) = U.init (p ++ (w.map f).flatten ++ s) := by
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) ?_)
  · change 0 * (k + 1) + 0 = 0
    simp
  · exact tape_eq k hN _ _ (init_block k U p s f hp hs hf w hN)

omit U in
theorem tagged_init (p s : List β) (f : α → List β) (U : NLBA β Γ σ) (w : List α) :
    Tagged k ((blockNLBA k U p s f).init w).2.2 := by
  intro i
  have := i.isLt
  simp only [NLBA.init, NLBA.initTape, blockNLBA, tagOf]
  split_ifs <;> first | rfl | omega

/-- **The simulation theorem.** -/
theorem accepts_iff (p s : List β) (f : α → List β) (hp : p.length = k) (hs : s.length = k)
    (hf : ∀ a, (f a).length = k + 1) (w : List α) :
    w ∈ (blockNLBA k U p s f).accepts ↔ p ++ (w.map f).flatten ++ s ∈ U.accepts := by
  have hN : (p ++ (w.map f).flatten ++ s).length + 2 = (w.length + 2) * (k + 1) := by
    simp only [List.length_append, hp, hs, flat_len k f hf w, Nat.add_mul]
    omega
  have ha := tagged_init k p s f U w
  have hi := psi_init k U p s f hp hs hf w hN
  constructor
  · rintro ⟨b, hb, hacc⟩
    have h1 := (reach_fwd k U hN p s f ha hb).1
    rw [hi] at h1
    exact ⟨psi k hN b, h1, hacc⟩
  · rintro ⟨c, hc, hacc⟩
    rw [← hi] at hc
    obtain ⟨b, hb, rfl⟩ := reach_bwd k U hN p s f ha hc
    exact ⟨b, hb, hacc⟩

/-! ## The deterministic simulator -/

omit U in
/-- The block simulator of a DLBA, which is again deterministic. -/
def blockDLBA (D : DLBA β Γ σ) (p s : List β) (f : α → List β) :
    DLBA α (BCell Γ k) (σ × Fin (k + 1)) where
  embed := (blockNLBA k D.toNLBA p s f).embed
  lmark := (blockNLBA k D.toNLBA p s f).lmark
  rmark := (blockNLBA k D.toNLBA p s f).rmark
  step q c := (D.step q.1 (c.1 q.2)).map fun m =>
    ((m.1, (bmove k c.2 q.2 m.2.2).1), (Function.update c.1 q.2 m.2.1, c.2),
      (bmove k c.2 q.2 m.2.2).2)
  start := (D.start, 0)
  accept := {x | x.1 ∈ D.accept}

omit U in
theorem blockDLBA_toNLBA (D : DLBA β Γ σ) (p s : List β) (f : α → List β) :
    (blockDLBA k D p s f).toNLBA = blockNLBA k D.toNLBA p s f := by
  simp only [DLBA.toNLBA, blockDLBA, blockNLBA, NLBA.mk.injEq, true_and, and_true]
  funext q c
  ext y
  simp only [Set.mem_ofPred_eq, bstep, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, rfl⟩

end BlockSim

open BlockSim

/-- **CSL is closed under inverse block encodings.** -/
theorem csl_block {α β : Type} {L : Set (List β)} (hL : L ∈ CSL β) (k : ℕ) (p s : List β)
    (f : α → List β) (hp : p.length = k) (hs : s.length = k)
    (hf : ∀ a, (f a).length = k + 1) :
    {w | p ++ (w.map f).flatten ++ s ∈ L} ∈ CSL α := by
  obtain ⟨Γ, σ, hΓ, hσ, U, rfl⟩ := hL
  exact ⟨_, _, inferInstance, inferInstance, blockNLBA k U p s f,
    Set.ext fun w => accepts_iff k U p s f hp hs hf w⟩

/-- **DCSL is closed under inverse block encodings.** -/
theorem dcsl_block {α β : Type} {L : Set (List β)} (hL : L ∈ DCSL β) (k : ℕ) (p s : List β)
    (f : α → List β) (hp : p.length = k) (hs : s.length = k)
    (hf : ∀ a, (f a).length = k + 1) :
    {w | p ++ (w.map f).flatten ++ s ∈ L} ∈ DCSL α := by
  obtain ⟨Γ, σ, hΓ, hσ, D, rfl⟩ := hL
  refine ⟨_, _, inferInstance, inferInstance, blockDLBA k D p s f, Set.ext fun w => ?_⟩
  change w ∈ (blockDLBA k D p s f).toNLBA.accepts ↔ _
  rw [blockDLBA_toNLBA]
  exact accepts_iff k D.toNLBA p s f hp hs hf w

end Automata.LBA
