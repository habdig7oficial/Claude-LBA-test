/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.ToLBA

/-!
# Linear space compression: `NSPACE(k·n) ⊆ NSPACE(n)`

A machine that uses `k · n` work cells can be simulated by one that uses only `n`: pack each
block of `k` consecutive cells into a single cell over the alphabet `Γᵏ`. This is the
classical *tape compression* theorem. Together with `csl_eq_nspace` and `dcsl_eq_dspace`,
it shows that "linear space" does not depend on the constant:

* `nspace_mul_subset_csl`: `NSPACE(k·n) ⊆ CSL`;
* `dspace_mul_subset_dcsl`: `DSPACE(k·n) ⊆ DCSL`.

So the first LBA problem is the same question for every linear space bound.

## The construction (`k = m + 1`)

Cell `e` of the compressed tape (`1 ≤ e ≤ n`) holds the original cells
`(e-1)·k + 1, …, e·k`. The two endmarker cells hold the original endmarker cells `0` and
`k·n + 1`. Every cell also carries a **tag** (`L`, `M` or `R`) that is never changed, so the
machine always knows whether it is on an endmarker cell. The state remembers the **offset** of
the original head inside the current block.

```
  original:    ⊢ │ 1 … k │ k+1 … 2k │ … │ (n-1)k+1 … nk │ ⊣
  compressed:  L │   M   │    M     │ … │       M       │ R
```

One original step is **one** compressed step. Moving inside a block only changes the offset.
Moving across a block border moves the compressed head. So the simulation is
step-for-step (`Rel`, `rel_step`), and no multi-step bookkeeping is needed.
-/

namespace Automata.Space.Compress

open Automata.LBA (Dir move NLBA DLBA CSL DCSL)

/-- Where a compressed cell sits: left endmarker, middle, right endmarker. -/
inductive CTag
  | L
  | M
  | R
  deriving DecidableEq, Fintype

variable {α Γ σ : Type} (m : ℕ)

/-! ## The compressed machine -/

/-- The new offset, and how the compressed head moves. -/
def mv (t : CTag) (o : Fin (m + 1)) : Dir → Fin (m + 1) × Dir
  | .stay => (o, .stay)
  | .left => match t with
    | .L => (o, .left)
    | .R => (Fin.last m, .left)
    | .M => if (o : ℕ) = 0 then (Fin.last m, .left) else (⟨o - 1, by omega⟩, .stay)
  | .right => match t with
    | .L => (0, .right)
    | .R => (o, .right)
    | .M => if h : (o : ℕ) = m then (0, .right) else (⟨o + 1, by omega⟩, .stay)

/-- What the compressed machine writes into the block. -/
def wrt (t : CTag) (o : Fin (m + 1)) (g : Γ) (b : Fin (m + 1) → Γ) : Fin (m + 1) → Γ :=
  if t = .M then Function.update b o g else fun _ => g

/-- **The compressed machine.** -/
def comp (M : NTM α Γ σ) : NTM α (CTag × (Fin (m + 1) → Γ)) (σ × Fin (m + 1)) where
  blank := (.M, fun _ => M.blank)
  wl := (.L, fun _ => M.wl)
  wr := (.R, fun _ => M.wr)
  step p x c := {y | ∃ q' di g dw, (q', di, g, dw) ∈ M.step p.1 x (c.2 p.2) ∧
    y = ((q', (mv m c.1 p.2 dw).1), di, (c.1, wrt m c.1 p.2 g c.2), (mv m c.1 p.2 dw).2)}
  start := (M.start, Fin.last m)
  accept := {p | p.1 ∈ M.accept}

/-- The deterministic version. -/
def compD (D : DTM α Γ σ) : DTM α (CTag × (Fin (m + 1) → Γ)) (σ × Fin (m + 1)) where
  blank := (.M, fun _ => D.blank)
  wl := (.L, fun _ => D.wl)
  wr := (.R, fun _ => D.wr)
  step p x c := (D.step p.1 x (c.2 p.2)).map fun y =>
    ((y.1, (mv m c.1 p.2 y.2.2.2).1), y.2.1, (c.1, wrt m c.1 p.2 y.2.2.1 c.2),
      (mv m c.1 p.2 y.2.2.2).2)
  start := (D.start, Fin.last m)
  accept := {p | p.1 ∈ D.accept}

theorem compD_toNTM (D : DTM α Γ σ) : (compD m D).toNTM = comp m D.toNTM := by
  simp only [DTM.toNTM, compD, comp, NTM.mk.injEq, true_and, and_true]
  funext p x c
  ext y
  simp only [Set.mem_ofPred_eq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨q', di, g, dw⟩, h, rfl⟩
    exact ⟨q', di, g, dw, h, rfl⟩
  · rintro ⟨q', di, g, dw, h, rfl⟩
    exact ⟨(q', di, g, dw), h, rfl⟩

/-! ## Coordinates -/

/-- The tag of compressed cell `e`. -/
def tagOf (n e : ℕ) : CTag := if e = 0 then .L else if e = n + 1 then .R else .M

theorem tagOf_M {n e : ℕ} : tagOf n e = .M ↔ e ≠ 0 ∧ e ≠ n + 1 := by
  unfold tagOf
  split_ifs <;> simp_all

/-- The original cell at offset `o` of compressed cell `e`. -/
def pos (n e o : ℕ) : ℕ :=
  if e = 0 then 0 else if e = n + 1 then (m + 1) * n + 1 else (e - 1) * (m + 1) + o + 1

theorem pos_zero (n o : ℕ) : pos m n 0 o = 0 := by simp [pos]

theorem pos_last (n o : ℕ) : pos m n (n + 1) o = (m + 1) * n + 1 := by simp [pos]

theorem pos_succ {n e o : ℕ} (h : e < n) : pos m n (e + 1) o = e * (m + 1) + o + 1 := by
  unfold pos
  split_ifs <;> first | omega | simp

/-- A middle block ends inside the original tape. -/
theorem blk {n e : ℕ} (h : e < n) : e * (m + 1) + (m + 1) ≤ (m + 1) * n := by
  rw [← Nat.succ_mul, Nat.mul_comm (m + 1)]
  exact Nat.mul_le_mul_right _ h

theorem dmod (b j k : ℕ) (hj : j < k) : (b * k + j) / k = b := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]

/-- Everything `omega` needs to know about `pos`. -/
theorem pos_spec {n e o : ℕ} (he : e < n + 2) (ho : o < m + 1) :
    (e = 0 → pos m n e o = 0) ∧ (e = n + 1 → pos m n e o = (m + 1) * n + 1) ∧
      (e ≠ 0 → e ≠ n + 1 → 1 ≤ pos m n e o ∧ pos m n e o ≤ (m + 1) * n) := by
  refine ⟨fun h => by rw [h, pos_zero], fun h => by rw [h, pos_last], fun h0 h1 => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  have := blk m (n := n) (e := f) (by omega)
  rw [pos_succ m (by omega)]
  omega

theorem pos_lt (n e o : ℕ) (he : e < n + 2) (ho : o < m + 1) : pos m n e o < (m + 1) * n + 2 := by
  have := pos_spec m (n := n) he ho
  by_cases h0 : e = 0
  · omega
  · by_cases h1 : e = n + 1
    · omega
    · have := this.2.2 h0 h1
      omega

/-- Decoding an original cell back to its compressed cell. -/
def dec (n p : ℕ) : ℕ :=
  if p = 0 then 0 else if p = (m + 1) * n + 1 then n + 1 else (p - 1) / (m + 1) + 1

theorem dec_pos {n e o : ℕ} (he : e < n + 2) (ho : o < m + 1) : dec m n (pos m n e o) = e := by
  rcases (show e = 0 ∨ e = n + 1 ∨ (e ≠ 0 ∧ e ≠ n + 1) by omega)
    with rfl | rfl | ⟨h0, h1⟩
  · simp [dec, pos_zero]
  · simp [dec, pos_last]
  · obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    have hb := blk m (n := n) (e := f) (by omega)
    unfold dec
    rw [pos_succ m (by omega)]
    split_ifs <;> first | omega | rw [Nat.add_sub_cancel, dmod f o (m + 1) ho]

/-- Different compressed cells hold different original cells. -/
theorem pos_inj {n e e' o o' : ℕ} (he : e < n + 2) (he' : e' < n + 2) (ho : o < m + 1)
    (ho' : o' < m + 1) (h : pos m n e o = pos m n e' o') : e = e' := by
  rw [← dec_pos m he ho, h, dec_pos m he' ho']

/-- Inside one middle cell, different offsets hold different original cells. -/
theorem pos_inj_o {n e o o' : ℕ} (h0 : e ≠ 0) (h1 : e ≠ n + 1) (he : e < n + 2)
    (h : pos m n e o = pos m n e o') : o = o' := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  rw [pos_succ m (by omega), pos_succ m (by omega)] at h
  omega

theorem mvalR_lt {k : ℕ} (i : Fin (k + 1)) (h : (i : ℕ) + 1 < k + 1) :
    ((move i .right : Fin (k + 1)) : ℕ) = (i : ℕ) + 1 := by
  simp only [move, h, ↓reduceDIte]

theorem mvalR_ge {k : ℕ} (i : Fin (k + 1)) (h : ¬ (i : ℕ) + 1 < k + 1) :
    ((move i .right : Fin (k + 1)) : ℕ) = i := by
  simp only [move, h, ↓reduceDIte]

theorem mvalL {k : ℕ} (i : Fin (k + 1)) : ((move i .left : Fin (k + 1)) : ℕ) = i - 1 := rfl

theorem mvalS {k : ℕ} (i : Fin (k + 1)) : ((move i .stay : Fin (k + 1)) : ℕ) = i := rfl

/-- Clear `True` leftovers, then finish with `omega`. -/
macro "cleanup" : tactic =>
  `(tactic| ((try simp only [implies_true, and_true, true_and]) <;> omega))

/-- **How the original head moves, seen through the coordinates.** -/
theorem mv_pos (n : ℕ) (e : Fin (n + 2)) (o : Fin (m + 1)) (dw : Dir)
    (cL : (e : ℕ) = 0 → (o : ℕ) = m) (cR : (e : ℕ) = n + 1 → (o : ℕ) = 0) :
    pos m n (move e (mv m (tagOf n e) o dw).2) (mv m (tagOf n e) o dw).1 =
        (move (⟨pos m n e o, pos_lt m n e o e.isLt o.isLt⟩ : Fin ((m + 1) * n + 2)) dw
          : ℕ) ∧
      ((move e (mv m (tagOf n e) o dw).2 : ℕ) = 0 → ((mv m (tagOf n e) o dw).1 : ℕ) = m) ∧
      ((move e (mv m (tagOf n e) o dw).2 : ℕ) = n + 1 →
        ((mv m (tagOf n e) o dw).1 : ℕ) = 0) := by
  generalize hP : (⟨pos m n e o, pos_lt m n e o e.isLt o.isLt⟩ : Fin ((m + 1) * n + 2)) = P
  have hPv : (P : ℕ) = pos m n e o := by rw [← hP]
  have hPl := P.isLt
  have he := e.isLt
  have ho := o.isLt
  by_cases h0 : (e : ℕ) = 0
  · -- on the left endmarker
    have ht : tagOf n e = .L := by simp [tagOf, h0]
    have om := cL h0
    have p0 : pos m n e o = 0 := by rw [h0, pos_zero]
    rw [ht]
    cases dw with
    | stay => exact ⟨hPv.symm, cL, cR⟩
    | left =>
      simp only [mv]
      rw [mvalL, mvalL]
      have : pos m n (↑e - 1) ↑o = 0 := by rw [h0, pos_zero]
      cleanup
    | right =>
      simp only [mv]
      rw [mvalR_lt e (by omega), mvalR_lt P (by omega), Fin.val_zero]
      have : pos m n (↑e + 1) 0 = 1 := by
        rw [h0]
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          rw [pos_last, Nat.mul_zero]
        · rw [pos_succ m hn]
          omega
      cleanup
  by_cases hR : (e : ℕ) = n + 1
  · -- on the right endmarker
    have ht : tagOf n e = .R := by simp [tagOf, hR]
    have o0 := cR hR
    have pR : pos m n e o = (m + 1) * n + 1 := by rw [hR, pos_last]
    rw [ht]
    cases dw with
    | stay => exact ⟨hPv.symm, cL, cR⟩
    | right =>
      simp only [mv]
      rw [mvalR_ge e (by omega), mvalR_ge P (by omega)]
      cleanup
    | left =>
      simp only [mv, Fin.val_last]
      rw [mvalL, mvalL]
      have : pos m n (↑e - 1) m = (m + 1) * n := by
        rw [hR, Nat.add_sub_cancel]
        rcases n with _ | n'
        · rw [pos_zero, Nat.mul_zero]
        · rw [pos_succ m (Nat.lt_succ_self n')]
          ring
      cleanup
  · -- in a middle cell
    have ht : tagOf n e = .M := tagOf_M.mpr ⟨h0, hR⟩
    obtain ⟨e', hE⟩ : ∃ e', (e : ℕ) = e' + 1 := ⟨e - 1, by omega⟩
    have hlt : e' < n := by omega
    have pM : pos m n e o = e' * (m + 1) + o + 1 := by rw [hE, pos_succ m hlt]
    have hb := blk m hlt
    rw [ht]
    cases dw with
    | stay => exact ⟨hPv.symm, cL, cR⟩
    | right =>
      by_cases hom : (o : ℕ) = m
      · simp only [mv, hom, ↓reduceDIte, Fin.val_zero]
        rw [mvalR_lt e (by omega), mvalR_lt P (by omega)]
        have : pos m n (↑e + 1) 0 = (e' + 1) * (m + 1) + 1 := by
          rw [hE]
          rcases Nat.lt_or_ge (e' + 1) n with h | h
          · rw [pos_succ m h]
          · obtain rfl : e' + 1 = n := by omega
            rw [pos_last]
            ring
        have : (e' + 1) * (m + 1) = e' * (m + 1) + (m + 1) := Nat.succ_mul _ _
        cleanup
      · simp only [mv, hom, ↓reduceDIte, Fin.val_mk]
        rw [mvalS, mvalR_lt P (by omega)]
        have : pos m n ↑e (↑o + 1) = e' * (m + 1) + (↑o + 1) + 1 := by rw [hE, pos_succ m hlt]
        cleanup
    | left =>
      by_cases ho0 : (o : ℕ) = 0
      · simp only [mv, ho0, ↓reduceIte, Fin.val_last]
        rw [mvalL, mvalL]
        have : pos m n (↑e - 1) m = e' * (m + 1) := by
          rw [hE, Nat.add_sub_cancel]
          rcases e' with _ | e''
          · rw [pos_zero, Nat.zero_mul]
          · rw [pos_succ m (by omega)]
            ring
        cleanup
      · simp only [mv, ho0, ↓reduceIte, Fin.val_mk]
        rw [mvalS, mvalL]
        have : pos m n ↑e (↑o - 1) = e' * (m + 1) + (↑o - 1) + 1 := by rw [hE, pos_succ m hlt]
        cleanup

/-! ## The simulation relation -/

section Sim

variable {m} {M : NTM α Γ σ} {w : List α} {s : ℕ}

/-- `d` (compressed) represents `c` (original). -/
structure Rel (c : Config Γ σ w.length ((m + 1) * s))
    (d : Config (CTag × (Fin (m + 1) → Γ)) (σ × Fin (m + 1)) w.length s) : Prop where
  state : d.state.1 = c.state
  ihead : d.ihead = c.ihead
  whead : (c.whead : ℕ) = pos m s d.whead d.state.2
  canonL : (d.whead : ℕ) = 0 → (d.state.2 : ℕ) = m
  canonR : (d.whead : ℕ) = s + 1 → (d.state.2 : ℕ) = 0
  tag : ∀ e : Fin (s + 2), (d.tape e).1 = tagOf s e
  tape : ∀ (e : Fin (s + 2)) (j : Fin (m + 1)),
    (d.tape e).2 j = c.tape ⟨pos m s e j, pos_lt m _ _ _ e.isLt j.isLt⟩

theorem rel_read {c : Config Γ σ w.length ((m + 1) * s)}
    {d : Config (CTag × (Fin (m + 1) → Γ)) (σ × Fin (m + 1)) w.length s}
    (R : Rel (m := m) (s := s) c d) :
    (d.tape d.whead).2 d.state.2 = c.tape c.whead := by
  rw [R.tape]
  congr 1
  exact Fin.ext R.whead.symm

theorem rel_init (M : NTM α Γ σ) (w : List α) (s : ℕ) :
    Rel (m := m) (s := s) (M.init w ((m + 1) * s)) ((comp m M).init w s) := by
  refine ⟨rfl, rfl, ?_, fun _ => rfl, fun h => ?_, fun e => ?_, fun e j => ?_⟩
  · simp [NTM.init, pos]
  · simp [NTM.init] at h
  · simp only [NTM.init, NTM.workInit, comp, tagOf]
    split_ifs <;> rfl
  · have := pos_spec m (n := s) e.isLt j.isLt
    simp only [NTM.init, NTM.workInit, comp]
    split_ifs <;> first | rfl | omega

/-- **One step of the original machine is one step of the compressed one.** -/
theorem rel_step {c : Config Γ σ w.length ((m + 1) * s)}
    {d : Config (CTag × (Fin (m + 1) → Γ)) (σ × Fin (m + 1)) w.length s}
    (R : Rel (m := m) (s := s) c d) (q' : σ) (di : Dir) (g : Γ) (dw : Dir) :
    Rel (m := m) (s := s)
      ⟨q', move c.ihead di, move c.whead dw, Function.update c.tape c.whead g⟩
      ⟨(q', (mv m (d.tape d.whead).1 d.state.2 dw).1), move d.ihead di,
        move d.whead (mv m (d.tape d.whead).1 d.state.2 dw).2,
        Function.update d.tape d.whead
          ((d.tape d.whead).1, wrt m (d.tape d.whead).1 d.state.2 g (d.tape d.whead).2)⟩ := by
  have ht := R.tag d.whead
  rw [ht]
  obtain ⟨hp, hL, hR⟩ := mv_pos m s d.whead d.state.2 dw R.canonL R.canonR
  have hidx : ∀ h, (⟨pos m s d.whead d.state.2, h⟩ : Fin ((m + 1) * s + 2)) =
      c.whead := fun _ => Fin.ext R.whead.symm
  refine ⟨rfl, by rw [R.ihead], ?_, hL, hR, fun e => ?_, fun e j => ?_⟩
  · rw [hp, hidx]
  · dsimp only
    by_cases he : e = d.whead
    · subst he
      simp only [Function.update_self]
    · rw [Function.update_of_ne he]
      exact R.tag e
  · dsimp only
    have hwe := d.whead.isLt
    by_cases he : e = d.whead
    · subst he
      simp only [Function.update_self, wrt]
      by_cases hM : tagOf s d.whead = .M
      · simp only [hM, ↓reduceIte]
        obtain ⟨h1, h2⟩ := tagOf_M.mp hM
        by_cases hj : j = d.state.2
        · subst hj
          rw [Function.update_self, hidx, Function.update_self]
        · rw [Function.update_of_ne hj, R.tape, Function.update_of_ne]
          intro hc
          apply hj
          apply Fin.ext
          have := congrArg Fin.val hc
          simp only at this
          rw [R.whead] at this
          exact pos_inj_o m h1 h2 hwe this
      · simp only [hM, ↓reduceIte]
        have hv : (d.whead : ℕ) = 0 ∨ (d.whead : ℕ) = s + 1 := by
          by_contra hc
          exact hM (tagOf_M.mpr (by omega))
        have hpj : ∀ h, (⟨pos m s d.whead j, h⟩ : Fin ((m + 1) * s + 2)) =
            c.whead := fun _ => by
          apply Fin.ext
          simp only
          rw [R.whead]
          rcases hv with hv | hv
          · rw [hv, pos_zero, pos_zero]
          · rw [hv, pos_last, pos_last]
        rw [hpj, Function.update_self]
    · rw [Function.update_of_ne he, R.tape, Function.update_of_ne]
      intro hc
      apply he
      apply Fin.ext
      have := congrArg Fin.val hc
      simp only at this
      rw [R.whead] at this
      exact pos_inj m e.isLt hwe j.isLt d.state.2.isLt this

/-- Original steps lift to compressed steps. -/
theorem lift {c c' d} (R : Rel (m := m) (s := s) c d) (h : M.Next w c c') :
    ∃ d', (comp m M).Next w d d' ∧ Rel (m := m) (s := s) c' d' := by
  obtain ⟨q', di, g, dw, hs, rfl⟩ := h
  refine ⟨_, ⟨_, di, _, _, ⟨q', di, g, dw, ?_, rfl⟩, rfl⟩, rel_step R q' di g dw⟩
  rw [R.ihead, R.state, rel_read R]
  exact hs

/-- Compressed steps come from original steps. -/
theorem drop {c d d'} (R : Rel (m := m) (s := s) c d) (h : (comp m M).Next w d d') :
    ∃ c', M.Next w c c' ∧ Rel (m := m) (s := s) c' d' := by
  obtain ⟨p', di', y, dw', ⟨q', di, g, dw, hs, he⟩, rfl⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  refine ⟨_, ⟨q', _, g, dw, ?_, rfl⟩, rel_step R q' _ g dw⟩
  rw [← R.ihead, ← R.state, ← rel_read R]
  exact hs

/-- **The compressed machine accepts with `n` cells iff the original does with `k·n`.** -/
theorem acceptsIn_iff (M : NTM α Γ σ) (w : List α) (s : ℕ) :
    (comp m M).AcceptsIn w s ↔ M.AcceptsIn w ((m + 1) * s) := by
  constructor
  · rintro ⟨d, hr, hacc⟩
    have key : ∀ d', Relation.ReflTransGen ((comp m M).Next w) ((comp m M).init w s) d' →
        ∃ c, Relation.ReflTransGen (M.Next w) (M.init w _) c ∧ Rel (m := m) (s := s) c d' := by
      intro d' hd
      induction hd with
      | refl => exact ⟨_, .refl, rel_init M w s⟩
      | tail _ hn ih =>
        obtain ⟨c, hc, R⟩ := ih
        obtain ⟨c', hn', R'⟩ := drop R hn
        exact ⟨c', hc.tail hn', R'⟩
    obtain ⟨c, hc, R⟩ := key d hr
    refine ⟨c, hc, ?_⟩
    rw [← R.state]
    exact hacc
  · rintro ⟨c, hr, hacc⟩
    have key : ∀ c', Relation.ReflTransGen (M.Next w) (M.init w _) c' →
        ∃ d, Relation.ReflTransGen ((comp m M).Next w) ((comp m M).init w s) d ∧
          Rel (m := m) (s := s) c' d := by
      intro c' hc
      induction hc with
      | refl => exact ⟨_, .refl, rel_init M w s⟩
      | tail _ hn ih =>
        obtain ⟨d, hd, R⟩ := ih
        obtain ⟨d', hn', R'⟩ := lift R hn
        exact ⟨d', hd.tail hn', R'⟩
    obtain ⟨d, hd, R⟩ := key c hr
    refine ⟨d, hd, ?_⟩
    change d.state.1 ∈ M.accept
    rw [R.state]
    exact hacc

end Sim

theorem comp_lang_gen (M : NTM α Γ σ) (f : ℕ → ℕ) :
    (comp m M).lang f = M.lang (fun n => (m + 1) * f n) :=
  Set.ext fun w => acceptsIn_iff M w (f w.length)

theorem comp_lang (M : NTM α Γ σ) :
    (comp m M).lang (fun n => n) = M.lang (fun n => (m + 1) * n) :=
  comp_lang_gen m M _

/-! ## The theorems -/

/-- **Tape compression for any space bound, deterministic:**
`DSPACE(k·f) ⊆ DSPACE(f)`. -/
theorem dspace_compress_gen (α : Type) (m : ℕ) (f : ℕ → ℕ) :
    DSPACE α (fun n => (m + 1) * f n) ⊆ DSPACE α f := by
  rintro L ⟨Γ, σ, hΓ, hσ, D, rfl⟩
  refine ⟨_, _, inferInstance, inferInstance, compD m D, ?_⟩
  change (compD m D).toNTM.lang _ = D.toNTM.lang _
  rw [compD_toNTM]
  exact comp_lang_gen m D.toNTM f

/-- **Tape compression for any space bound, nondeterministic:**
`NSPACE(k·f) ⊆ NSPACE(f)`. -/
theorem nspace_compress_gen (α : Type) (m : ℕ) (f : ℕ → ℕ) :
    NSPACE α (fun n => (m + 1) * f n) ⊆ NSPACE α f := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, rfl⟩
  exact ⟨_, _, inferInstance, inferInstance, comp m M, comp_lang_gen m M f⟩

/-- **Linear space compression, nondeterministic.** -/
theorem nspace_compress (α : Type) (m : ℕ) :
    NSPACE α (fun n => (m + 1) * n) ⊆ NSPACE α (fun n => n) := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, rfl⟩
  exact ⟨_, _, inferInstance, inferInstance, comp m M, comp_lang m M⟩

/-- **Linear space compression, deterministic.** -/
theorem dspace_compress (α : Type) (m : ℕ) :
    DSPACE α (fun n => (m + 1) * n) ⊆ DSPACE α (fun n => n) := by
  rintro L ⟨Γ, σ, hΓ, hσ, D, rfl⟩
  refine ⟨_, _, inferInstance, inferInstance, compD m D, ?_⟩
  change (compD m D).toNTM.lang _ = D.toNTM.lang _
  rw [compD_toNTM]
  exact comp_lang m D.toNTM

/-- **`NSPACE(k·n) ⊆ CSL`.** -/
theorem nspace_mul_subset_csl (α : Type) (m : ℕ) :
    NSPACE α (fun n => (m + 1) * n) ⊆ CSL α := by
  rw [csl_eq_nspace]
  exact nspace_compress α m

/-- **`DSPACE(k·n) ⊆ DCSL`.** -/
theorem dspace_mul_subset_dcsl (α : Type) (m : ℕ) :
    DSPACE α (fun n => (m + 1) * n) ⊆ DCSL α := by
  rw [dcsl_eq_dspace]
  exact dspace_compress α m

end Automata.Space.Compress
