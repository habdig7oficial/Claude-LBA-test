/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.BlockProg
import AutomatasProof.Space.Compress

/-!
# The program API: from a deterministic block program to `DSPACE` and `DCSL`

`AutomatasProof/Space/BlockProg.lean` compiles a **block program** into a deterministic
space-bounded machine (`dtm`) and proves that the machine follows the program (`accepts_iff`).
This file turns that into a ready-to-use interface. To show `L ∈ DSPACE α f`, or
`L ∈ DCSL α`, it is enough to

1. write a block program `P` (finite instruction, cell and transducer types);
2. prove it **decides** `L` with `K n` blocks (`Decides`): on every nonempty input, given at
   least `K n` blocks, it reaches an accepting instruction iff `w ∈ L`, and it only gets
   stuck at `stop`.

No machine configurations, head positions or tape layouts are involved: the proof obligation
is about the program's own step relation `HR`, whose steps have closed forms (`hr_pass`,
`hr_copy`, `hr_right`, `hr_left`, `hr_ro` in BlockProg.lean).

Results:

* `dspace_of_decides`: `K n · (n + 2) ≤ f n` for `n ≥ 1` gives `L ∈ DSPACE α f`;
* `dcsl_of_decides`: a constant number `K` of blocks gives `L ∈ DCSL α`, a deterministic LBA.

The empty input is handled by the compiler itself (`accepts_nil`), so `Decides` only talks
about nonempty inputs.
-/

namespace Automata.Space.ProgAPI

open Automata.LBA BlockProg

variable {α Cw TS Ins : Type}

/-- **`P` decides `L` with `K n` blocks** (on inputs of length `n ≥ 1`). -/
def Decides (P : Ins → Kind α Cw TS Ins) (I0 : Ins) (dflt : Cw) (accI : Set Ins)
    (K : ℕ → ℕ) (L : Set (List α)) : Prop :=
  ∀ w : List α, 1 ≤ w.length → ∀ S : ℕ, K w.length ≤ nb w.length S →
    ((∃ d, Relation.ReflTransGen (HR P w S) (d0 I0 dflt) d ∧ d.ins ∈ accI) ↔ w ∈ L) ∧
    ∀ d, Relation.ReflTransGen (HR P w S) (d0 I0 dflt) d → hstep P w S d = none →
      P d.ins = .stop

theorem nb_ge {n S k : ℕ} (h : k * (n + 2) ≤ S) : k ≤ nb n S :=
  (Nat.le_div_iff_mul_le (by omega)).2 h

open Classical in
/-- **The compiler, as a theorem.** A block program deciding `L` with `K n ≥ 1` blocks, where
`K n` blocks fit into `f n` work cells, puts `L` into `DSPACE α f`. -/
theorem dspace_of_decides [Finite Cw] [Finite TS] [Finite Ins]
    {P : Ins → Kind α Cw TS Ins} {I0 : Ins} {dflt : Cw} {accI : Set Ins}
    {K : ℕ → ℕ} {L : Set (List α)} {f : ℕ → ℕ} (hP : Decides P I0 dflt accI K L)
    (hK : ∀ n, 1 ≤ n → 1 ≤ K n) (hf : ∀ n, 1 ≤ n → K n * (n + 2) ≤ f n) :
    L ∈ DSPACE α f := by
  have := Fintype.ofFinite Cw
  have := Fintype.ofFinite TS
  have := Fintype.ofFinite Ins
  refine ⟨_, _, inferInstance, inferInstance, dtm P I0 (decide ([] ∈ L)) dflt accI, ?_⟩
  ext w
  change (dtm P I0 (decide ([] ∈ L)) dflt accI).toNTM.AcceptsIn w (f w.length) ↔ w ∈ L
  by_cases hw : w = []
  · subst hw
    rw [accepts_nil P I0 _ dflt accI [] _ rfl]
    simp
  · have hn : 1 ≤ w.length := List.length_pos_iff.2 hw
    have hb : K w.length ≤ nb w.length (f w.length) := nb_ge (hf _ hn)
    obtain ⟨hiff, hst⟩ := hP w hn (f w.length) hb
    rw [accepts_iff P I0 _ dflt accI w _ hn (le_trans (hK _ hn) hb) hst]
    exact hiff

/-- **Constant many blocks give a deterministic LBA.** -/
theorem dcsl_of_decides [Finite Cw] [Finite TS] [Finite Ins]
    {P : Ins → Kind α Cw TS Ins} {I0 : Ins} {dflt : Cw} {accI : Set Ins}
    {K : ℕ} {L : Set (List α)} (hP : Decides P I0 dflt accI (fun _ => K) L) (hK : 1 ≤ K) :
    L ∈ DCSL α := by
  have h : L ∈ DSPACE α (fun n => (3 * K - 1 + 1) * n) :=
    dspace_of_decides hP (fun _ _ => hK) fun n hn => by
      have : 3 * K - 1 + 1 = 3 * K := by omega
      rw [this]
      nlinarith
  exact Compress.dspace_mul_subset_dcsl α (3 * K - 1) h

/-! ## Reusing a program inside a bigger one -/

/-- Rename the instructions of a `Kind`. -/
def _root_.Automata.Space.BlockProg.Kind.map {Ins' : Type} (g : Ins → Ins') :
    Kind α Cw TS Ins → Kind α Cw TS Ins'
  | .pass s0 δ k => .pass s0 δ (g ∘ k)
  | .copy s0 δ k => .copy s0 δ (g ∘ k)
  | .right J => .right (g J)
  | .left J => .left (g J)
  | .stop => .stop

/-- Rename the instruction of a program state. -/
def liftHS {Ins' : Type} (g : Ins → Ins') (d : HS Cw Ins) : HS Cw Ins' := ⟨g d.ins, d.j, d.F⟩

theorem hstep_map {Ins' : Type} {P : Ins → Kind α Cw TS Ins} {P' : Ins' → Kind α Cw TS Ins'}
    {g : Ins → Ins'} {w : List α} {S : ℕ} (d : HS Cw Ins)
    (hP : P' (g d.ins) = (P d.ins).map g) :
    hstep P' w S (liftHS g d) = (hstep P w S d).map (liftHS g) := by
  obtain ⟨I, j, F⟩ := d
  simp only [hstep, liftHS] at hP ⊢
  rw [hP]
  cases P I with
  | pass s0 δ k => by_cases h : j < nb w.length S <;> simp [Kind.map, h, liftHS]
  | copy s0 δ k => by_cases h : j + 1 < nb w.length S <;> simp [Kind.map, h, liftHS]
  | right J => by_cases h : j + 1 < nb w.length S <;> simp [Kind.map, h, liftHS]
  | left J => by_cases h : 1 ≤ j ∧ j < nb w.length S <;> simp [Kind.map, h, liftHS]
  | stop => rfl

/-- **Embedding a program.** If `P'` contains `P` (renamed by `g`) on the instructions
satisfying `G`, and `P` never leaves `G`, then every run of `P` is a run of `P'`. -/
theorem rtg_map {Ins' : Type} {P : Ins → Kind α Cw TS Ins} {P' : Ins' → Kind α Cw TS Ins'}
    {g : Ins → Ins'} {w : List α} {S : ℕ} (G : Ins → Prop)
    (hP : ∀ I, G I → P' (g I) = (P I).map g)
    (hG : ∀ d d', HR P w S d d' → G d.ins → G d'.ins) {d e : HS Cw Ins}
    (h : Relation.ReflTransGen (HR P w S) d e) (hd : G d.ins) :
    Relation.ReflTransGen (HR P' w S) (liftHS g d) (liftHS g e) := by
  have key : ∀ x, Relation.ReflTransGen (HR P w S) d x →
      G x.ins ∧ Relation.ReflTransGen (HR P' w S) (liftHS g d) (liftHS g x) := by
    intro x hx
    induction hx with
    | refl => exact ⟨hd, .refl⟩
    | @tail y z _ hyz ih =>
      refine ⟨hG _ _ hyz ih.1, ih.2.tail ?_⟩
      change hstep P' w S (liftHS g y) = some (liftHS g z)
      rw [hstep_map y (hP _ ih.1)]
      change hstep P w S y = some z at hyz
      rw [hyz]
      rfl
  exact (key e h).2

/-- The instructions an instruction can continue with. -/
def _root_.Automata.Space.BlockProg.Kind.targets : Kind α Cw TS Ins → Set Ins
  | .pass _ _ k => Set.range k
  | .copy _ _ k => Set.range k
  | .right J => {J}
  | .left J => {J}
  | .stop => ∅

/-- A step continues with one of the targets of the instruction. -/
theorem hstep_targets {P : Ins → Kind α Cw TS Ins} {w : List α} {S : ℕ} {d d' : HS Cw Ins}
    (h : HR P w S d d') : d'.ins ∈ (P d.ins).targets := by
  obtain ⟨I, j, F⟩ := d
  change hstep P w S ⟨I, j, F⟩ = some d' at h
  simp only [hstep] at h ⊢
  cases hk : P I with
  | pass s0 δ k => rw [hk] at h; split_ifs at h <;> cases h <;> exact ⟨_, rfl⟩
  | copy s0 δ k => rw [hk] at h; split_ifs at h <;> cases h <;> exact ⟨_, rfl⟩
  | right J => rw [hk] at h; split_ifs at h <;> cases h <;> rfl
  | left J => rw [hk] at h; split_ifs at h <;> cases h <;> rfl
  | stop => rw [hk] at h; cases h

/-! ## A minimal example -/

/-- The one-instruction program `stop`, accepting at once. -/
def stopP (α : Type) : Unit → Kind α Unit Unit Unit := fun _ => .stop

/-- It decides "all words" with one block, so (trivially) `Set.univ ∈ DCSL`. -/
theorem stopP_decides : Decides (stopP α) () () Set.univ (fun _ => 1) Set.univ :=
  fun _ _ _ _ => ⟨⟨fun _ => trivial, fun _ => ⟨_, .refl, trivial⟩⟩, fun _ _ _ => rfl⟩

example : (Set.univ : Set (List α)) ∈ DCSL α := dcsl_of_decides stopP_decides le_rfl

end Automata.Space.ProgAPI
