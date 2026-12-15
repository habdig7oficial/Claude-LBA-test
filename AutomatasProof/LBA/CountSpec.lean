/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import Mathlib.Tactic.DeriveFintype
import AutomatasProof.LBA.Counting

/-!
# The counting machine as a table of passes

A pass machine cannot run an arbitrary step of `Counting.Step`: in one pass it can only

* write each register in one of a few fixed ways (`Op`): keep it, clear it, add one,
  copy another register, write the start vertex, or write a guessed vertex;
* compute a few **tests** on the old registers (`Res`): "is register `r` the largest
  value?", "do registers `r` and `r'` differ?", "is there an edge `x → x'`?",
  "is there an edge `u → v`?", "is `u` accepting?";
* decide from the tests which program counter comes next, or fail (`finR`).

`wr` and `finR` are this table for the counting machine, and `SpecStep` is the step
relation they describe. The theorem `specStep_iff` shows that it is **exactly**
`Counting.Step`, so the tape-level construction only has to implement the table.
-/

namespace Automata.Counting

deriving instance Fintype for PC

/-- The eight registers. -/
inductive Reg
  | k | c | c2 | v | u | m | x | j
  deriving DecidableEq, Fintype

variable {N : ℕ}

/-- Reading a register. -/
def St.reg (st : St N) : Reg → Fin (N + 1)
  | .k => st.k
  | .c => st.c
  | .c2 => st.c2
  | .v => st.v
  | .u => st.u
  | .m => st.m
  | .x => st.x
  | .j => st.j

theorem St.ext_reg {st st' : St N} (hpc : st.pc = st'.pc) (hb : st.b = st'.b)
    (h : ∀ r, st.reg r = st'.reg r) : st = st' := by
  rcases st with ⟨pc, b, k, c, c2, v, u, m, x, j⟩
  rcases st' with ⟨pc', b', k', c', c2', v', u', m', x', j'⟩
  have := h .k; have := h .c; have := h .c2; have := h .v
  have := h .u; have := h .m; have := h .x; have := h .j
  simp only [St.reg] at *
  subst_vars
  rfl

/-- How a pass writes a register. -/
inductive Op
  | keep
  | zero
  | inc
  | copy (r : Reg)
  | init
  | guess

/-- **The write table**: program counter, flag `b`, choice, register ↦ operation. -/
def wr : PC → Bool → Bool → Reg → Op
  | .head, _, _, .c2 => .zero
  | .head, _, _, .v => .zero
  | .vstart _, _, _, .m => .zero
  | .vstart _, _, _, .u => .zero
  | .ustart _, _, true, .x => .init
  | .ustart _, _, true, .j => .zero
  | .path _, _, true, .x => .guess
  | .path _, _, true, .j => .inc
  | .claimed _, _, _, .m => .inc
  | .unext _, _, _, .u => .inc
  | .vend, _, _, .v => .inc
  | .vend, true, _, .c2 => .inc
  | .oend, _, _, .c => .copy .c2
  | .oend, _, _, .k => .inc
  | _, _, _, _ => .keep

/-- The results of the tests a pass computes. -/
structure Res where
  /-- register `r` holds the largest value -/
  last : Reg → Bool
  /-- registers `r` and `r'` differ -/
  ne : Reg → Reg → Bool
  /-- an edge from `x` to the guessed vertex -/
  e1 : Bool
  /-- an edge from `u` to `v` -/
  e2 : Bool
  /-- `u` is accepting -/
  acc : Bool

/-- **The control table**: the next program counter and flag, or `none` (the pass fails). -/
def finR : PC → Bool → Bool → Res → Option (PC × Bool)
  | .head, b, _, R => some (.vstart (R.last .k), b)
  | .vstart f, _, _, _ => some (.ustart f, false)
  | .ustart f, b, ch, _ => some (if ch then .path f else .unext f, b)
  | .path f, b, true, R =>
      if R.ne .j .k && !R.last .j && R.e1 then some (.path f, b) else none
  | .path f, b, false, R => if R.ne .x .u then none else some (.claimed f, b)
  | .claimed false, b, _, R =>
      if R.last .m then none else some (.unext false, b || !R.ne .u .v || R.e2)
  | .claimed true, b, _, R => if !R.last .m && !R.acc then some (.unext true, b) else none
  | .unext f, b, _, R => some (if R.last .u then (if f then .fend else .vend) else .ustart f, b)
  | .vend, b, _, R =>
      if !R.ne .m .c && (!b || !R.last .c2) then
        some (if R.last .v then .oend else .vstart false, b) else none
  | .oend, b, _, R => if R.last .k then none else some (.head, b)
  | .fend, b, _, R => if R.ne .m .c then none else some (.acc, b)
  | .acc, _, _, _ => none

variable (E : Fin (N + 1) → Fin (N + 1) → Prop) (s : Fin (N + 1)) (Acc : Fin (N + 1) → Prop)

open Classical in
/-- The true test results in state `st`, with guessed vertex `x'`. -/
noncomputable def resOf (st : St N) (x' : Fin (N + 1)) : Res where
  last r := decide (st.reg r = Fin.last N)
  ne r r' := decide (st.reg r ≠ st.reg r')
  e1 := decide (E st.x x')
  e2 := decide (E st.u st.v)
  acc := decide (Acc st.u)

/-- The value an operation writes into register `r`. -/
def newVal (st : St N) (x' : Fin (N + 1)) : Reg → Op → Fin (N + 1)
  | r, .keep => st.reg r
  | _, .zero => 0
  | r, .inc => st.reg r + 1
  | _, .copy r' => st.reg r'
  | _, .init => s
  | _, .guess => x'

/-- The step relation described by the tables. -/
def SpecStep (st st' : St N) : Prop :=
  ∃ ch x', finR st.pc st.b ch (resOf E Acc st x') = some (st'.pc, st'.b) ∧
    ∀ r, st'.reg r = newVal s st x' r (wr st.pc st.b ch r)

variable {E s Acc}

section
variable {st : St N} {x' : Fin (N + 1)} {r r' : Reg}

@[simp] theorem resOf_last : (resOf E Acc st x').last r = true ↔ st.reg r = Fin.last N := by
  simp [resOf]
@[simp] theorem resOf_last' : (resOf E Acc st x').last r = false ↔ st.reg r ≠ Fin.last N := by
  simp [resOf]
@[simp] theorem resOf_ne : (resOf E Acc st x').ne r r' = true ↔ st.reg r ≠ st.reg r' := by
  simp [resOf]
@[simp] theorem resOf_ne' : (resOf E Acc st x').ne r r' = false ↔ st.reg r = st.reg r' := by
  simp [resOf]
@[simp] theorem resOf_e1 : (resOf E Acc st x').e1 = true ↔ E st.x x' := by simp [resOf]
@[simp] theorem resOf_e1' : (resOf E Acc st x').e1 = false ↔ ¬ E st.x x' := by simp [resOf]
@[simp] theorem resOf_e2 : (resOf E Acc st x').e2 = true ↔ E st.u st.v := by simp [resOf]
@[simp] theorem resOf_e2' : (resOf E Acc st x').e2 = false ↔ ¬ E st.u st.v := by simp [resOf]
@[simp] theorem resOf_acc : (resOf E Acc st x').acc = true ↔ Acc st.u := by simp [resOf]
@[simp] theorem resOf_acc' : (resOf E Acc st x').acc = false ↔ ¬ Acc st.u := by simp [resOf]

end

theorem of_spec {st st' st'' : St N} (hpc : st'.pc = st''.pc) (hb : st'.b = st''.b)
    (hr : ∀ r, st'.reg r = st''.reg r) (h : Step E s Acc st st'') : Step E s Acc st st' := by
  rwa [St.ext_reg hpc hb hr]

/-- **The tables describe the counting machine exactly.** -/
theorem specStep_iff {st st' : St N} : SpecStep E s Acc st st' ↔ Step E s Acc st st' := by
  constructor
  · rintro ⟨ch, x', hf, hr⟩
    obtain ⟨pc, b, k, c, c2, v, u, m, x, j⟩ := st
    cases pc with
    | head =>
      simp only [finR, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨h1, h2⟩ := hf
      by_cases hk : k = Fin.last N
      · refine of_spec ?_ h2.symm ?_ (Step.headLast _ rfl hk)
        · rw [← h1]; simp [resOf, St.reg, hk]
        · intro r; rw [hr r]; cases r <;> rfl
      · refine of_spec ?_ h2.symm ?_ (Step.headGo _ rfl hk)
        · rw [← h1]; simp [resOf, St.reg, hk]
        · intro r; rw [hr r]; cases r <;> rfl
    | vstart f =>
      simp only [finR, Option.some.injEq, Prod.mk.injEq] at hf
      refine of_spec hf.1.symm hf.2.symm ?_ (Step.vstart _ f rfl)
      intro r; rw [hr r]; cases r <;> rfl
    | ustart f =>
      cases ch
      · simp only [finR, Option.some.injEq, Prod.mk.injEq] at hf
        refine of_spec hf.1.symm hf.2.symm ?_ (Step.skip _ f rfl)
        intro r; rw [hr r]; cases r <;> rfl
      · simp only [finR, Option.some.injEq, Prod.mk.injEq] at hf
        refine of_spec hf.1.symm hf.2.symm ?_ (Step.claim _ f rfl)
        intro r; rw [hr r]; cases r <;> rfl
    | path f =>
      cases ch
      · simp only [finR] at hf
        split_ifs at hf with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        have hxu : x = u := by simpa [St.reg] using hc
        refine of_spec hf.1.symm hf.2.symm ?_ (Step.stop _ f rfl hxu)
        intro r; rw [hr r]; cases r <;> rfl
      · simp only [finR] at hf
        split_ifs at hf with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        simp only [Bool.and_eq_true, resOf_ne, St.reg, ne_eq, Bool.not_eq_eq_eq_not,
          Bool.not_true, resOf_last', resOf_e1] at hc
        obtain ⟨⟨hjk, hjl⟩, he⟩ := hc
        refine of_spec hf.1.symm hf.2.symm ?_ (Step.step _ f x' rfl hjk hjl he)
        intro r; rw [hr r]; cases r <;> rfl
    | claimed f =>
      cases f
      · simp only [finR] at hf
        split_ifs at hf with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        have hm : m ≠ Fin.last N := by simpa [St.reg] using hc
        refine of_spec hf.1.symm ?_ ?_ (Step.claimedF _ st'.b rfl hm ?_)
        · rfl
        · intro r; rw [hr r]; cases r <;> rfl
        · rw [← hf.2]; simp [St.reg, or_assoc]
      · simp only [finR] at hf
        split_ifs at hf with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, resOf_last', St.reg,
          ne_eq, resOf_acc'] at hc
        refine of_spec hf.1.symm hf.2.symm ?_ (Step.claimedT _ rfl hc.1 hc.2)
        intro r; rw [hr r]; cases r <;> rfl
    | unext f =>
      simp only [finR, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨h1, h2⟩ := hf
      by_cases hu : u = Fin.last N
      · refine of_spec ?_ h2.symm ?_ (Step.unextEnd _ f rfl hu)
        · rw [← h1]; simp [St.reg, hu]
        · intro r; rw [hr r]; cases r <;> rfl
      · refine of_spec ?_ h2.symm ?_ (Step.unextGo _ f rfl hu)
        · rw [← h1]; simp [St.reg, hu]
        · intro r; rw [hr r]; cases r <;> rfl
    | vend =>
      simp only [finR] at hf
      split_ifs at hf with hc hv <;>
      · simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨h1, h2⟩ := hf
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, resOf_ne', St.reg,
          Bool.or_eq_true, resOf_last', ne_eq, resOf_last] at hc hv
        obtain ⟨hmc, hc2⟩ := hc
        have hc2' : b = true → c2 ≠ Fin.last N := by
          intro hb; rcases hc2 with h | h
          · simp [hb] at h
          · exact h
        first
        | refine of_spec h1.symm h2.symm ?_ (Step.vendEnd _ rfl hmc hc2' hv)
        | refine of_spec h1.symm h2.symm ?_ (Step.vendGo _ rfl hmc hc2' hv)
        intro r; rw [hr r]; cases b <;> cases r <;> rfl
    | oend =>
      simp only [finR] at hf
      split_ifs at hf with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      have hk : k ≠ Fin.last N := by simpa [St.reg] using hc
      refine of_spec hf.1.symm hf.2.symm ?_ (Step.oend _ rfl hk)
      intro r; rw [hr r]; cases r <;> rfl
    | fend =>
      simp only [finR] at hf
      split_ifs at hf with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      have hmc : m = c := by simpa [St.reg] using hc
      refine of_spec hf.1.symm hf.2.symm ?_ (Step.fend _ rfl hmc)
      intro r; rw [hr r]; cases r <;> rfl
    | acc => simp [finR] at hf
  · intro h
    cases h with
    | headLast hpc hk =>
      refine ⟨false, 0, by simp [hpc, finR, resOf, St.reg, hk], fun r => ?_⟩
      cases r <;> simp [hpc, wr, newVal, St.reg]
    | headGo hpc hk =>
      refine ⟨false, 0, by simp [hpc, finR, resOf, St.reg, hk], fun r => ?_⟩
      cases r <;> simp [hpc, wr, newVal, St.reg]
    | vstart f hpc =>
      refine ⟨false, 0, by simp [hpc, finR], fun r => ?_⟩
      cases r <;> simp [hpc, wr, newVal, St.reg]
    | skip f hpc =>
      refine ⟨false, 0, by simp [hpc, finR], fun r => ?_⟩
      cases r <;> simp [hpc, wr, newVal, St.reg]
    | claim f hpc =>
      refine ⟨true, 0, by simp [hpc, finR], fun r => ?_⟩
      cases r <;> simp [hpc, wr, newVal, St.reg]
    | stop f hpc hxu =>
      refine ⟨false, 0, by simp [hpc, finR, resOf, St.reg, hxu], fun r => ?_⟩
      cases r <;> simp [hpc, wr, newVal, St.reg]
    | step f x' hpc hjk hjl he =>
      refine ⟨true, x', by simp [hpc, finR, resOf, St.reg, hjk, hjl, he], fun r => ?_⟩
      cases r <;> simp [hpc, wr, newVal, St.reg]
    | claimedF b' hpc hm hb' =>
      refine ⟨false, 0, ?_, fun r => ?_⟩
      · have key : (st.b || !(resOf E Acc st 0).ne .u .v || (resOf E Acc st 0).e2) = b' := by
          rw [Bool.eq_iff_iff, hb']; simp [St.reg, or_assoc]
        simp [hpc, finR, St.reg, hm, key]
      · cases r <;> simp [hpc, wr, newVal, St.reg]
    | claimedT hpc hm hacc =>
      refine ⟨false, 0, by simp [hpc, finR, resOf, St.reg, hm, hacc], fun r => ?_⟩
      cases r <;> simp [hpc, wr, newVal, St.reg]
    | unextGo f hpc hu =>
      refine ⟨false, 0, by simp [hpc, finR, resOf, St.reg, hu], fun r => ?_⟩
      cases r <;> simp [hpc, wr, newVal, St.reg]
    | unextEnd f hpc hu =>
      refine ⟨false, 0, by simp [hpc, finR, resOf, St.reg, hu], fun r => ?_⟩
      cases r <;> simp [hpc, wr, newVal, St.reg]
    | vendGo hpc hmc hc2 hv =>
      refine ⟨false, 0, ?_, fun r => ?_⟩
      · cases hb : st.b
        · simp [hpc, finR, resOf, St.reg, hmc, hv]
        · simp [hpc, finR, resOf, St.reg, hmc, hv, hc2 hb]
      · cases hb : st.b <;> cases r <;> simp [hpc, wr, newVal, St.reg]
    | vendEnd hpc hmc hc2 hv =>
      refine ⟨false, 0, ?_, fun r => ?_⟩
      · cases hb : st.b
        · simp [hpc, finR, resOf, St.reg, hmc, hv]
        · simp [hpc, finR, resOf, St.reg, hmc, hv, hc2 hb]
      · cases hb : st.b <;> cases r <;> simp [hpc, wr, newVal, St.reg]
    | oend hpc hk =>
      refine ⟨false, 0, by simp [hpc, finR, resOf, St.reg, hk], fun r => ?_⟩
      cases r <;> simp [hpc, wr, newVal, St.reg]
    | fend hpc hmc =>
      refine ⟨false, 0, by simp [hpc, finR, resOf, St.reg, hmc], fun r => ?_⟩
      cases r <;> simp [hpc, wr, newVal, St.reg]

end Automata.Counting
