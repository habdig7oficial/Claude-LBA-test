/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.Sel
import AutomatasProof.Space.BlockProgN

/-!
# The nondeterministic simulator, part 2: its runs

The nondeterministic simulator is the block program `prog ι true` with the branching `chN`: at
`sel` it may `drop` a candidate move instead. One move of the NLBA `M` is simulated as

```
  chk ─→ sel ─(branch)→ drop ─→ sel ─ … ─→ sel ─→ look ─→ … ─→ chk
```

After `k` drops, `sel` keeps the state mark of move `k` only (`SelRep`, `keep_step`), so `look`
either finds move `k` and the simulator carries it out (`look_match`), or rejects
(`look_nomatch`).

* **Completeness** (`reach_acc`): if `M` accepts its code, some run of the simulator reaches
  `acc`. Choose the number of drops by the move that `M` makes.
* **Soundness** (`acc_sound`): every run that reaches `acc` comes from an accepting run of `M`.
  Every program state reached lies on an internal path (`SX`, no branching) to a *milestone*
  (`Mil`): a `chk` representing a reachable configuration, a `sel` after some drops, `rej`, or
  `acc` when `M` accepts. Between milestones the program is deterministic.
-/

namespace Automata.Space.QuadSim

open Automata.LBA (Dir NLBA move)
open Automata.Space.BlockProg

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ] {ι : Lt → α} {M : NLBA α Γ σ}

/-- **The nondeterministic simulator.** -/
noncomputable def simN (ι : Lt → α) : NTM α (W Cw) (Q Cw TS SI) :=
  ntm (prog ι true) chN .boot false Cw.z {.acc}

variable (ι M) in
/-- Its program steps on the code of `M`, with branching. -/
abbrev SN (S : ℕ) := HRn (prog ι true) chN (code ι M) S

theorem hr_eq {P : SI → Kind α Cw TS SI} {w : List α} {S : ℕ} {a b b' : HS Cw SI}
    (h : HR P w S a b) (h' : HR P w S a b') : b = b' :=
  Option.some.inj (h.symm.trans h')

variable (ι M) in
/-- `M` reaches `cf` on its code. -/
def Reach (cf : Automata.LBA.Config Γ σ (code ι M).length) : Prop :=
  Relation.ReflTransGen M.Next (M.init (code ι M)) cf

variable (ι M) in
/-- **The blocks at `sel` after `k` drops**: as at `chk` for `cf`, except that the state marks
of the moves before `k` are erased. -/
def SelRep (cf : Automata.LBA.Config Γ σ (code ι M).length) (k : ℕ) (F' : ℕ → ℕ → Cw) :
    Prop :=
  ∃ m F, Rep ι M cf m F ∧ cf.1 ∉ M.accept ∧ k ≤ (ents M).length ∧
    (∀ j, j ≠ (cf.2.1 : ℕ) → F' j = F j) ∧
    ∀ c < (code ι M).length + 2, F' cf.2.1 c =
      cel cf.2.1 c (per ι M (eG (cf.2.2 cf.2.1)) c) (per ι M (eS cf.1) c &&
        dk k ((c - 1) / PP Γ σ)) false false false

section Steps

variable (hι : Function.Injective ι) (S : ℕ)
  (hS : (code ι M).length + 2 ≤ nb (code ι M).length S)
include hι hS

open Classical in
/-- **`chk`**: at an accepting state it accepts, otherwise it goes to `sel` with no drop. -/
theorem chk_step {cf : Automata.LBA.Config Γ σ (code ι M).length} {m : ℕ} {F : ℕ → ℕ → Cw}
    (hR : Rep ι M cf m F) :
    HR (prog ι true) (code ι M) S ⟨.chk, cf.2.1, F⟩
      ⟨if cf.1 ∈ M.accept then .acc else .sel, cf.2.1, F⟩ ∧
    (cf.1 ∉ M.accept → SelRep ι M cf 0 F) := by
  classical
  obtain ⟨q, h, t⟩ := cf
  have hh : (h : ℕ) < nb (code ι M).length S := by have := h.isLt; omega
  have hF := rep_head hR
  have h1 := hr_ro (P := prog ι true) (w := code ι M) (S := S) (I := .chk) (j := h) (F := F)
    rfl hh (fun _ _ _ => rfl)
  rw [chk_f1 hι (F h) q (fun c hc => by rw [hF c hc]; rfl)] at h1
  refine ⟨?_, fun hacc => ⟨m, F, hR, hacc, Nat.zero_le _, fun _ _ => rfl, fun c hc => ?_⟩⟩
  · by_cases hq : q ∈ M.accept <;> simpa [hq] using h1
  · rw [hF c hc]
    simp only [dk_zero, Bool.and_true]

/-- **`drop`**, with a move left. -/
theorem drop_step {cf : Automata.LBA.Config Γ σ (code ι M).length} {k : ℕ} {F' : ℕ → ℕ → Cw}
    (hR : SelRep ι M cf k F') (hk : k < (ents M).length) :
    ∃ F'', HR (prog ι true) (code ι M) S ⟨.drop, cf.2.1, F'⟩ ⟨.sel, cf.2.1, F''⟩ ∧
      SelRep ι M cf (k + 1) F'' := by
  obtain ⟨q, h, t⟩ := cf
  obtain ⟨m, F, hR, hacc, -, hot, hF⟩ := hR
  have hh : (h : ℕ) < nb (code ι M).length S := by have := h.isLt; omega
  obtain ⟨hf, hout⟩ := drop_eff hι (F' h) q k hk (fun c hc => by rw [hF c hc]; rfl)
  have h1 := hr_pass (P := prog ι true) (w := code ι M) (S := S) (I := .drop) (j := h)
    (F := F') rfl hh
  rw [hf] at h1
  refine ⟨_, h1, m, F, hR, hacc, hk, fun j hj => ?_, fun c hc => ?_⟩
  · rw [Function.update_of_ne hj, hot j hj]
  · rw [Function.update_self, hout c hc, hF c hc]
    rfl

/-- **`drop`**, with no move left: reject. -/
theorem drop_rej {cf : Automata.LBA.Config Γ σ (code ι M).length} {k : ℕ} {F' : ℕ → ℕ → Cw}
    (hR : SelRep ι M cf k F') (hk : ¬ k < (ents M).length) :
    ∃ F'', HR (prog ι true) (code ι M) S ⟨.drop, cf.2.1, F'⟩ ⟨.rej, cf.2.1, F''⟩ := by
  obtain ⟨q, h, t⟩ := cf
  obtain ⟨m, F, hR, hacc, -, hot, hF⟩ := hR
  have hh : (h : ℕ) < nb (code ι M).length S := by have := h.isLt; omega
  have hf := drop_none (M := M) hι (F' h) q k (by omega) (fun c hc => by rw [hF c hc]; rfl)
  have h1 := hr_pass (P := prog ι true) (w := code ι M) (S := S) (I := .drop) (j := h)
    (F := F') rfl hh
  rw [hf] at h1
  exact ⟨_, h1⟩

/-- **`sel`**: keep the state mark of move `k` only, and go to `look`. -/
theorem keep_step {cf : Automata.LBA.Config Γ σ (code ι M).length} {k : ℕ} {F' : ℕ → ℕ → Cw}
    (hR : SelRep ι M cf k F') :
    ∃ m F F'', Rep ι M cf m F ∧
      HR (prog ι true) (code ι M) S ⟨.sel, cf.2.1, F'⟩ ⟨.look, cf.2.1, F''⟩ ∧
      (∀ j, j ≠ (cf.2.1 : ℕ) → F'' j = F j) ∧
      ∀ c < (code ι M).length + 2, F'' cf.2.1 c =
        cel cf.2.1 c (per ι M (eG (cf.2.2 cf.2.1)) c) (per ι M (eS cf.1) c &&
          kk k ((c - 1) / PP Γ σ)) false false false := by
  obtain ⟨q, h, t⟩ := cf
  obtain ⟨m, F, hR, hacc, -, hot, hF⟩ := hR
  have hh : (h : ℕ) < nb (code ι M).length S := by have := h.isLt; omega
  have hout := keep_eff hι (F' h) q k (fun c hc => by rw [hF c hc]; rfl)
  have h1 := hr_pass (P := prog ι true) (w := code ι M) (S := S) (I := .sel) (j := h)
    (F := F') rfl hh
  refine ⟨m, F, _, hR, h1, fun j hj => ?_, fun c hc => ?_⟩
  · rw [Function.update_of_ne hj, hot j hj]
  · rw [Function.update_self, hout c hc, hF c hc]
    rfl

/-- **`look`, when move `k` applies**: the simulator carries it out, and reaches `chk` with
the next configuration. -/
theorem look_match {q : σ} {h : Fin ((code ι M).length + 2)} {t : Fin _ → Γ} {m k : ℕ}
    {F F'' : ℕ → ℕ → Cw} (hR : Rep ι M (q, h, t) m F)
    (hot : ∀ j, j ≠ (h : ℕ) → F'' j = F j)
    (hF : ∀ c < (code ι M).length + 2, F'' h c =
      cel h c (per ι M (eG (t h)) c) (per ι M (eS q) c && kk k ((c - 1) / PP Γ σ))
        false false false)
    {q' : σ} {g' : Γ} {d : Dir} (hk : k < (ents M).length)
    (he : (ents M)[k] = (q, t h, q', g', d)) :
    ∃ m' F', Relation.ReflTransGen (SX ι true M S) ⟨.look, h, F''⟩
        ⟨.chk, (move h d : ℕ), F'⟩ ∧
      Rep ι M (q', move h d, Function.update t h g') m' F' := by
  have hh : (h : ℕ) < nb (code ι M).length S := by have := h.isLt; omega
  have hm : ∀ i, mtk M (kk k) q (t h) i ↔ i = k := by
    intro i
    constructor
    · rintro ⟨-, hi⟩
      simp only [kk, Bool.or_eq_true, decide_eq_true_eq] at hi
      omega
    · rintro rfl
      exact ⟨⟨hk, by rw [he], by rw [he]⟩, by simp [kk]⟩
  have hlk := look_one hι (F'' h) (kk k) q (t h) hk he hm (fun c hc => by rw [hF c hc]; rfl)
    (fun c hc => by rw [hF c hc]; rfl)
  obtain ⟨F4, sr4, h2, hot4, hF4⟩ := core_gen (nd := true) hι S h hh F'' _ (t h) hF
    ⟨k, hlk⟩
  obtain ⟨m', F', h3, hR'⟩ := after_core (nd := true) hι S hS hR
    (fun j hj => (hot4 j hj).trans (hot j hj)) hF4
  exact ⟨m', F', h2.trans h3, hR'⟩

/-- **`look`, when move `k` does not apply**: reject. -/
theorem look_nomatch {q : σ} {h : Fin ((code ι M).length + 2)} {t : Fin _ → Γ} {k : ℕ}
    {F'' : ℕ → ℕ → Cw}
    (hF : ∀ c < (code ι M).length + 2, F'' h c =
      cel h c (per ι M (eG (t h)) c) (per ι M (eS q) c && kk k ((c - 1) / PP Γ σ))
        false false false)
    (hno : ¬ mtc M q (t h) k) :
    HR (prog ι true) (code ι M) S ⟨.look, h, F''⟩ ⟨.rej, h,
      Function.update F'' h (mix (o1 (lookD ι) ts0 (zN (code ι M)) (F'' h)) (F'' h)
        ((code ι M).length + 2))⟩ := by
  have hh : (h : ℕ) < nb (code ι M).length S := by have := h.isLt; omega
  have hf := look_zero hι (F'' h) (kk k) q (t h)
    (fun i hmk => by
      obtain ⟨hmt, hi⟩ := hmk
      simp only [kk, Bool.or_eq_true, decide_eq_true_eq] at hi
      obtain rfl : i = k := by omega
      exact hno hmt)
    (fun c hc => by rw [hF c hc]; rfl) (fun c hc => by rw [hF c hc]; rfl)
  have h1 := hr_pass (P := prog ι true) (w := code ι M) (S := S) (I := .look) (j := h)
    (F := F'') rfl hh
  rw [hf] at h1
  exact h1

end Steps

/-! ## Soundness -/

variable (ι M) in
/-- **Milestones** of the nondeterministic simulator. -/
def Mil (y : HS Cw SI) : Prop :=
  (y.ins = .chk ∧ ∃ cf m, Reach ι M cf ∧ y.j = cf.2.1 ∧ Rep ι M cf m y.F) ∨
  (y.ins = .sel ∧ ∃ cf k, Reach ι M cf ∧ y.j = cf.2.1 ∧ SelRep ι M cf k y.F) ∨
  y.ins = .rej ∨ (y.ins = .acc ∧ code ι M ∈ M.accepts)

variable (ι M) in
/-- **On an internal path to a milestone.** -/
def Pre (S : ℕ) (y : HS Cw SI) : Prop :=
  ∃ z, Mil ι M z ∧ Relation.ReflTransGen (SX ι true M S) y z

section Sound

variable (hι : Function.Injective ι) (S : ℕ)
  (hS : (code ι M).length + 2 ≤ nb (code ι M).length S)
include hι hS

/-- **Every step out of a milestone leads on to a milestone.** -/
theorem mil_succ {y y' : HS Cw SI} (hy : Mil ι M y) (hs : SN ι M S y y') : Pre ι M S y' := by
  obtain ⟨I, j, F⟩ := y
  rcases hy with ⟨hI, cf, m, hr, hj, hR⟩ | ⟨hI, cf, k, hr, hj, hR⟩ | hI | ⟨hI, hacc⟩
  · -- `chk`
    simp only at hI hj
    subst hI hj
    rcases hs with hs | ⟨J, hJ, -⟩
    · obtain ⟨h1, h2⟩ := chk_step hι S hS hR
      obtain rfl := hr_eq hs h1
      by_cases ha : cf.1 ∈ M.accept
      · simp only [ha, ↓reduceIte]
        exact ⟨⟨.acc, cf.2.1, F⟩, Or.inr (Or.inr (Or.inr ⟨rfl, cf, hr, ha⟩)), .refl⟩
      · simp only [ha, ↓reduceIte]
        exact ⟨⟨.sel, cf.2.1, F⟩, Or.inr (Or.inl ⟨rfl, cf, 0, hr, rfl, h2 ha⟩), .refl⟩
    · cases hJ
  · -- `sel`
    simp only at hI hj
    subst hI hj
    rcases hs with hs | ⟨J, hJ, rfl⟩
    · obtain ⟨m, F0, F'', hR0, h1, hot, hF⟩ := keep_step hι S hS hR
      obtain rfl := hr_eq hs h1
      obtain ⟨q, h, t⟩ := cf
      by_cases hmt : mtc M q (t h) k
      · obtain ⟨hk, h1', h2'⟩ := hmt
        have he : (ents M)[k] = (q, t h, ((ents M)[k]).2.2.1, ((ents M)[k]).2.2.2.1,
            ((ents M)[k]).2.2.2.2) := Prod.ext h1' (Prod.ext h2' rfl)
        obtain ⟨m', F', hp, hR'⟩ := look_match hι S hS hR0 hot hF hk he
        have hmem := (mem_ents M _).1 (List.getElem_mem hk)
        rw [h1', h2'] at hmem
        exact ⟨_, Or.inl ⟨rfl, _, m', hr.tail ⟨_, _, _, hmem, rfl⟩, rfl, hR'⟩, hp⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), .single (ix (look_nomatch hι S hS hF hmt))⟩
    · simp only [chN, Option.some.injEq] at hJ
      subst hJ
      by_cases hk : k < (ents M).length
      · obtain ⟨F'', h1, hR''⟩ := drop_step hι S hS hR hk
        exact ⟨_, Or.inr (Or.inl ⟨rfl, cf, k + 1, hr, rfl, hR''⟩), .single (ix h1)⟩
      · obtain ⟨F'', h1⟩ := drop_rej hι S hS hR hk
        exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), .single (ix h1)⟩
  · -- `rej` is stuck
    simp only at hI
    subst hI
    rcases hs with hs | ⟨J, hJ, -⟩
    · simp [HR, hstep, prog] at hs
    · cases hJ
  · -- `acc` is stuck
    simp only at hI
    subst hI
    rcases hs with hs | ⟨J, hJ, -⟩
    · simp [HR, hstep, prog] at hs
    · cases hJ

/-- **The invariant is kept by every step.** Off the milestones the program does not
branch, so it follows its internal path. -/
theorem pre_succ {y y' : HS Cw SI} (hy : Pre ι M S y) (hs : SN ι M S y y') :
    Pre ι M S y' := by
  obtain ⟨z, hz, hp⟩ := hy
  rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨y1, h1, h2⟩
  · exact mil_succ hι S hS hz hs
  · rcases hs with hs | ⟨J, hJ, -⟩
    · obtain rfl := hr_eq hs h1.1
      exact ⟨z, hz, h2⟩
    · have hsel : y.ins = .sel := by
        revert hJ
        cases y.ins <;> simp [chN]
      exact absurd hsel h1.2

/-- **Every state reached is on the way to a milestone.** -/
theorem reach_pre {y : HS Cw SI} (h : Relation.ReflTransGen (SN ι M S) (d0 .boot Cw.z) y) :
    Pre ι M S y := by
  induction h with
  | refl =>
    obtain ⟨F, hb, hR⟩ := boot_rep (nd := true) hι S hS
    exact ⟨_, Or.inl ⟨rfl, _, 0, .refl, rfl, hR⟩, hb⟩
  | tail _ hs ih => exact pre_succ hι S hS ih hs

omit hι hS in
/-- A state on the way to a milestone, where the program is stuck, is that milestone. -/
theorem pre_stuck {y : HS Cw SI} (hy : Pre ι M S y)
    (hn : hstep (prog ι true) (code ι M) S y = none) :
    Mil ι M y := by
  obtain ⟨z, hz, hp⟩ := hy
  rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨y1, h1, -⟩
  · exact hz
  · have : hstep (prog ι true) (code ι M) S y = some y1 := h1.1
    rw [hn] at this
    cases this

/-- **Soundness**: the simulator reaches `acc` only if `M` accepts its code. -/
theorem acc_sound {y : HS Cw SI} (h : Relation.ReflTransGen (SN ι M S) (d0 .boot Cw.z) y)
    (hy : y.ins = .acc) : code ι M ∈ M.accepts := by
  have hn : hstep (prog ι true) (code ι M) S y = none := by
    obtain ⟨I, j, F⟩ := y
    simp only at hy
    subst hy
    simp [hstep, prog]
  rcases pre_stuck S (reach_pre hι S hS h) hn with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 | ⟨-, h⟩
  · rw [hy] at h1; cases h1
  · rw [hy] at h1; cases h1
  · rw [hy] at h1; cases h1
  · exact h

/-- **The program gets stuck only at `stop`.** -/
theorem stuck_stop (d : HS Cw SI) (h : Relation.ReflTransGen (SN ι M S) (d0 .boot Cw.z) d)
    (hn : hstep (prog ι true) (code ι M) S d = none) : prog ι true d.ins = .stop := by
  obtain ⟨I, j, F⟩ := d
  rcases pre_stuck S (reach_pre hι S hS h) hn with
    ⟨hI, cf, m, -, hj, hR⟩ | ⟨hI, cf, k, -, hj, hR⟩ | hI | ⟨hI, -⟩
  · simp only at hI hj
    subst hI hj
    have h1 := (chk_step hι S hS hR).1
    simp only [HR] at h1
    rw [hn] at h1
    cases h1
  · simp only at hI hj
    subst hI hj
    obtain ⟨_, _, _, _, h1, _, _⟩ := keep_step hι S hS hR
    simp only [HR] at h1
    rw [hn] at h1
    cases h1
  · simp only at hI
    subst hI
    rfl
  · simp only at hI
    subst hI
    rfl

end Sound

/-! ## Completeness -/

section Complete

variable (hι : Function.Injective ι) (S : ℕ)
  (hS : (code ι M).length + 2 ≤ nb (code ι M).length S)
include hι hS

omit hι hS in
theorem sx_sn {a b : HS Cw SI} (h : Relation.ReflTransGen (SX ι true M S) a b) :
    Relation.ReflTransGen (SN ι M S) a b :=
  Relation.ReflTransGen.mono (fun _ _ h => Or.inl h.1) _ _ h

/-- `k` drops. -/
theorem drops {cf : Automata.LBA.Config Γ σ (code ι M).length} {F : ℕ → ℕ → Cw}
    (hR : SelRep ι M cf 0 F) :
    ∀ k ≤ (ents M).length, ∃ F', Relation.ReflTransGen (SN ι M S) ⟨.sel, cf.2.1, F⟩
      ⟨.sel, cf.2.1, F'⟩ ∧ SelRep ι M cf k F' := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨F, .refl, hR⟩
  | succ k ih =>
    intro hk
    obtain ⟨F', hp, hR'⟩ := ih (by omega)
    obtain ⟨F'', h1, hR''⟩ := drop_step hι S hS hR' (by omega)
    exact ⟨F'', (hp.tail (Or.inr ⟨.drop, rfl, rfl⟩)).tail (Or.inl h1), hR''⟩

/-- **The run of the simulator follows the run of `M`**, until `M` is in an accepting
state. -/
theorem reach_claim : ∀ cf, Reach ι M cf →
    (∃ m F, Relation.ReflTransGen (SN ι M S) (d0 .boot Cw.z) ⟨.chk, cf.2.1, F⟩ ∧
      Rep ι M cf m F) ∨
    ∃ y, Relation.ReflTransGen (SN ι M S) (d0 .boot Cw.z) y ∧ y.ins = .acc := by
  classical
  intro cf hc
  induction hc with
  | refl =>
    obtain ⟨F, hb, hR⟩ := boot_rep (nd := true) hι S hS
    exact Or.inl ⟨0, F, sx_sn S hb, hR⟩
  | @tail b c' _ hbc ih =>
    rcases ih with ⟨m, F, hrun, hR⟩ | hacc
    · obtain ⟨h1, h2⟩ := chk_step hι S hS hR
      by_cases ha : b.1 ∈ M.accept
      · simp only [ha, ↓reduceIte] at h1
        exact Or.inr ⟨_, hrun.tail (Or.inl h1), rfl⟩
      · simp only [ha, ↓reduceIte] at h1
        obtain ⟨q, h, t⟩ := b
        obtain ⟨q', g', d, hm, rfl⟩ := hbc
        obtain ⟨k, hk, he⟩ := List.getElem_of_mem ((mem_ents M (q, t h, q', g', d)).2 hm)
        obtain ⟨F', hp, hR'⟩ := drops hι S hS (h2 ha) k hk.le
        obtain ⟨m0, F0, F'', hR0, h3, hot, hF⟩ := keep_step hι S hS hR'
        obtain ⟨m', F5, hp5, hR5⟩ := look_match hι S hS hR0 hot hF hk he
        exact Or.inl ⟨m', F5, ((hrun.tail (Or.inl h1)).trans hp).tail (Or.inl h3) |>.trans
          (sx_sn S hp5), hR5⟩
    · exact Or.inr hacc

end Complete

/-- **Correctness of the nondeterministic simulator**: on the code of an NLBA `M`, with
enough space, it accepts exactly when `M` does. -/
theorem simN_correct (hι : Function.Injective ι) (S : ℕ)
    (hS : (code ι M).length + 2 ≤ nb (code ι M).length S) :
    (simN ι).AcceptsIn (code ι M) S ↔ code ι M ∈ M.accepts := by
  have hn := code_pos ι M
  rw [simN, accepts_iff_n _ _ _ _ _ _ _ _ hn (by omega) (stuck_stop hι S hS)]
  constructor
  · rintro ⟨d, hd, hI⟩
    exact acc_sound hι S hS hd hI
  · rintro hA
    obtain ⟨c, hc, hca⟩ := id hA
    rcases reach_claim hι S hS c hc with ⟨m, F, hrun, hR⟩ | ⟨y, hy, hya⟩
    · have h1 := (chk_step hι S hS hR).1
      simp only [hca, ↓reduceIte] at h1
      exact ⟨_, hrun.tail (Or.inl h1), rfl⟩
    · exact ⟨y, hy, hya⟩

end Automata.Space.QuadSim
