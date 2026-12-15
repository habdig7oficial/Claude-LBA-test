/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Savitch

/-!
# Space-bounded Turing machines – the shared foundation

LBAs use exactly the cells of their input. To talk about **other** space bounds
(`log n`, `n²`, …), which Savitch, padding, and the link to `L` vs `NL` all need,
we use the standard *offline* model with **two tapes**:

```
  input tape (read-only, n + 2 cells):   ⊢ w₁ w₂ … wₙ ⊣
                                            ▲ input head
  work tape (read/write, s + 2 cells):   ⊢ _ _ … _ ⊣
                                            ▲ work head
```

* The input tape can only be **read**. It does *not* count as used space,
  which is what makes sublinear bounds like `s(n) = log n` meaningful.
* The work tape has exactly `s(n)` cells between two endmarkers. The heads can
  never leave their tapes (same clamped `move` as for LBAs), so the space bound
  holds **by construction**.

This file contains:

* **Part 1** – nondeterministic machines (`NTM`), configurations, steps, acceptance.
* **Part 2** – deterministic machines (`DTM`) and `DSPACE f ⊆ NSPACE f`.
* **Part 3** – configuration counting: `#configs = |σ|·(n+2)·(s+2)·|Γ|^(s+2)`,
  so a configuration fits in `O(s + log n)` bits.
* **Part 4** – Savitch for these machines: acceptance is decided by `savitch`
  with a recursion stack of `O((s + log n)²)` bits. For `s = n` this is `O(n²)`;
  for `s = log n` it is `O(log² n)` (the classic `NL ⊆ L²`).
* **Part 5** – a reusable tool: when a machine has exactly one move, its step
  relation is a function (`next_iff_of_step_eq_singleton`). Later machine
  constructions use this.
-/

namespace Automata.Space

open Automata.LBA (Dir move)
open Automata.Savitch

/-- What the input head can see: the left endmarker, a letter, or the right endmarker. -/
inductive InSym (α : Type)
  | lend
  | sym (a : α)
  | rend

/-- Is this the right endmarker? (A `Bool` test, so that machines can branch on it
without needing decidable equality on the alphabet.) -/
def InSym.isRend {α : Type} : InSym α → Bool
  | .rend => true
  | _ => false

/-- Is this the left endmarker? -/
def InSym.isLend {α : Type} : InSym α → Bool
  | .lend => true
  | _ => false

variable {α Γ σ : Type}

/-- The content of cell `i` of the input tape `⊢ w ⊣`. -/
def inputAt (w : List α) (i : Fin (w.length + 2)) : InSym α :=
  if (i : ℕ) = 0 then .lend
  else if h : (i : ℕ) - 1 < w.length then .sym (w.get ⟨i - 1, h⟩)
  else .rend

/-- Cell `0` holds `⊢`. -/
theorem inputAt_zero (w : List α) : (inputAt w 0).isLend = true := by
  simp [inputAt, InSym.isLend]

/-- Only cell `0` holds `⊢`. -/
theorem inputAt_isLend (w : List α) (i : Fin (w.length + 2)) :
    (inputAt w i).isLend = true ↔ (i : ℕ) = 0 := by
  unfold inputAt
  split_ifs with h0 h1 <;> simp_all [InSym.isLend]

/-- Only the last cell, `n + 1`, holds `⊣`. -/
theorem inputAt_isRend (w : List α) (i : Fin (w.length + 2)) :
    (inputAt w i).isRend = true ↔ (i : ℕ) = w.length + 1 := by
  unfold inputAt
  split_ifs with h0 h1 <;> simp [InSym.isRend] <;> omega

/-! ## Part 1 – Nondeterministic space-bounded machines -/

/-- A nondeterministic offline Turing machine: input alphabet `α`, work alphabet
`Γ`, states `σ`. The space bound is *not* part of the machine; it is chosen
when the machine runs (`AcceptsIn w s`) or recognizes a language (`lang f`). -/
structure NTM (α Γ σ : Type) where
  /-- the initial content of the work cells -/
  blank : Γ
  /-- the left endmarker of the work tape -/
  wl : Γ
  /-- the right endmarker of the work tape -/
  wr : Γ
  /-- possible moves: in state `q`, seeing `x` on the input tape and `g` on the
  work tape, the machine may pick any `(q', di, g', dw) ∈ step q x g`: go to state
  `q'`, move the input head by `di`, write `g'`, move the work head by `dw` -/
  step : σ → InSym α → Γ → Set (σ × Dir × Γ × Dir)
  /-- the initial state -/
  start : σ
  /-- the accepting states -/
  accept : Set σ

/-- A configuration on an input of length `n` with `s` work cells. -/
@[ext] structure Config (Γ σ : Type) (n s : ℕ) where
  /-- current state -/
  state : σ
  /-- position of the input head -/
  ihead : Fin (n + 2)
  /-- position of the work head -/
  whead : Fin (s + 2)
  /-- content of the work tape -/
  tape : Fin (s + 2) → Γ

namespace NTM

variable (M : NTM α Γ σ)

/-- The initial work tape: `⊢ blank … blank ⊣`. -/
def workInit (s : ℕ) : Fin (s + 2) → Γ := fun i =>
  if (i : ℕ) = 0 then M.wl else if (i : ℕ) = s + 1 then M.wr else M.blank

/-- The initial configuration: start state, both heads on their left endmarkers. -/
def init (w : List α) (s : ℕ) : Config Γ σ w.length s := ⟨M.start, 0, 0, M.workInit s⟩

/-- One step on input `w`. -/
def Next (w : List α) {s : ℕ} (c c' : Config Γ σ w.length s) : Prop :=
  ∃ q' di g dw, (q', di, g, dw) ∈ M.step c.state (inputAt w c.ihead) (c.tape c.whead) ∧
    c' = ⟨q', move c.ihead di, move c.whead dw, Function.update c.tape c.whead g⟩

/-- `M` accepts `w` using `s` work cells: some run reaches an accepting state. -/
def AcceptsIn (w : List α) (s : ℕ) : Prop :=
  ∃ c : Config Γ σ w.length s,
    Relation.ReflTransGen (M.Next w) (M.init w s) c ∧ c.state ∈ M.accept

/-- The language of `M` under the space bound `f`: on inputs of length `n`, the
work tape has `f n` cells. -/
def lang (f : ℕ → ℕ) : Set (List α) := {w | M.AcceptsIn w (f w.length)}

end NTM

/-! ## Part 2 – Deterministic machines and the classes `DSPACE`, `NSPACE` -/

/-- A deterministic offline Turing machine: at most one move (`none` = halt). -/
structure DTM (α Γ σ : Type) where
  /-- the initial content of the work cells -/
  blank : Γ
  /-- the left endmarker of the work tape -/
  wl : Γ
  /-- the right endmarker of the work tape -/
  wr : Γ
  /-- the unique move, if any -/
  step : σ → InSym α → Γ → Option (σ × Dir × Γ × Dir)
  /-- the initial state -/
  start : σ
  /-- the accepting states -/
  accept : Set σ

namespace DTM

variable (M : DTM α Γ σ)

/-- A deterministic machine is a nondeterministic machine with at most one move. -/
def toNTM : NTM α Γ σ where
  blank := M.blank
  wl := M.wl
  wr := M.wr
  step q x g := {y | M.step q x g = some y}
  start := M.start
  accept := M.accept

/-- The language of a deterministic machine under the space bound `f`. -/
def lang (f : ℕ → ℕ) : Set (List α) := M.toNTM.lang f

/-- Determinism, formally: at most one successor configuration. -/
theorem next_unique {w : List α} {s : ℕ} {c c₁ c₂ : Config Γ σ w.length s}
    (h₁ : M.toNTM.Next w c c₁) (h₂ : M.toNTM.Next w c c₂) : c₁ = c₂ := by
  obtain ⟨q₁, i₁, g₁, d₁, hm₁, rfl⟩ := h₁
  obtain ⟨q₂, i₂, g₂, d₂, hm₂, rfl⟩ := h₂
  have e₁ : M.step c.state (inputAt w c.ihead) (c.tape c.whead) = some (q₁, i₁, g₁, d₁) := hm₁
  have e₂ : M.step c.state (inputAt w c.ihead) (c.tape c.whead) = some (q₂, i₂, g₂, d₂) := hm₂
  rw [e₁] at e₂
  cases e₂
  rfl

end DTM

/-- `NSPACE α f`: languages recognized by a finite nondeterministic machine
with `f n` work cells on inputs of length `n`. -/
def NSPACE (α : Type) (f : ℕ → ℕ) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NTM α Γ σ), M.lang f = L}

/-- `DSPACE α f`: the same with a deterministic machine. -/
def DSPACE (α : Type) (f : ℕ → ℕ) : Set (Set (List α)) :=
  {L | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : DTM α Γ σ), M.lang f = L}

/-- Determinism is a special case of nondeterminism: `DSPACE f ⊆ NSPACE f`. -/
theorem dspace_subset_nspace (α : Type) (f : ℕ → ℕ) : DSPACE α f ⊆ NSPACE α f := by
  rintro L ⟨Γ, σ, hΓ, hσ, M, hM⟩
  exact ⟨Γ, σ, hΓ, hσ, M.toNTM, hM⟩

/-! ## Part 3 – Counting configurations -/

/-- A configuration is just a 4-tuple. -/
def Config.equivProd (n s : ℕ) :
    Config Γ σ n s ≃ σ × Fin (n + 2) × Fin (s + 2) × (Fin (s + 2) → Γ) where
  toFun c := (c.state, c.ihead, c.whead, c.tape)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype Γ] [Fintype σ] (n s : ℕ) : Fintype (Config Γ σ n s) :=
  Fintype.ofEquiv _ (Config.equivProd n s).symm

/-- **Configuration count**: `|σ| · (n+2) · (s+2) · |Γ|^(s+2)`. -/
theorem config_card [Fintype Γ] [Fintype σ] (n s : ℕ) :
    Fintype.card (Config Γ σ n s) =
      Fintype.card σ * ((n + 2) * ((s + 2) * Fintype.card Γ ^ (s + 2))) := by
  rw [Fintype.card_congr (Config.equivProd n s)]
  simp [Fintype.card_prod, Fintype.card_fin]

/-- **A configuration fits in `O(s + log n)` bits:**
`⌈log₂ #configs⌉ ≤ (s + 2) · c + ⌈log₂ (n + 2)⌉`, where `c = ⌈log₂ (2·|σ|·|Γ|)⌉`
depends only on the machine. The `log n` term is the input-head position. -/
theorem clog_config_card_le [Fintype Γ] [Fintype σ] (n s : ℕ) :
    Nat.clog 2 (Fintype.card (Config Γ σ n s)) ≤
      (s + 2) * Nat.clog 2 (2 * Fintype.card σ * Fintype.card Γ) + Nat.clog 2 (n + 2) := by
  set q := Fintype.card σ
  set g := Fintype.card Γ
  set c := Nat.clog 2 (2 * q * g)
  set L := Nat.clog 2 (n + 2)
  -- #configs ≤ (n+2) · (2·q·g)^(s+2)
  have hcard : Fintype.card (Config Γ σ n s) ≤ (n + 2) * (2 * q * g) ^ (s + 2) := by
    rw [config_card, mul_pow, mul_pow]
    have h1 : q ≤ q ^ (s + 2) := Nat.le_self_pow (by omega) q
    have h2 : s + 2 ≤ 2 ^ (s + 2) := Nat.lt_two_pow_self.le
    calc q * ((n + 2) * ((s + 2) * g ^ (s + 2)))
        = (n + 2) * ((s + 2) * q * g ^ (s + 2)) := by ring
      _ ≤ (n + 2) * (2 ^ (s + 2) * q ^ (s + 2) * g ^ (s + 2)) := by gcongr
  -- (n+2) ≤ 2^L and (2·q·g)^(s+2) ≤ 2^((s+2)·c)
  have hn : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) _
  have hK : (2 * q * g) ^ (s + 2) ≤ 2 ^ ((s + 2) * c) := by
    rw [Nat.mul_comm (s + 2) c, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by norm_num) _) _
  apply Nat.clog_le_of_le_pow
  calc Fintype.card (Config Γ σ n s) ≤ (n + 2) * (2 * q * g) ^ (s + 2) := hcard
    _ ≤ 2 ^ L * 2 ^ ((s + 2) * c) := Nat.mul_le_mul hn hK
    _ = 2 ^ ((s + 2) * c + L) := by rw [← pow_add, Nat.add_comm]

/-! ## Part 4 – Savitch for space-bounded machines -/

open Classical in
/-- Acceptance of a space-bounded NTM is decided by Savitch's deterministic
procedure on its configuration graph. -/
theorem NTM.acceptsIn_iff_savitch [Fintype Γ] [Fintype σ] (M : NTM α Γ σ)
    (w : List α) (s : ℕ) :
    M.AcceptsIn w s ↔ ∃ c : Config Γ σ w.length s,
      savitch (M.Next w) (Nat.clog 2 (Fintype.card (Config Γ σ w.length s)))
        (M.init w s) c = true ∧ c.state ∈ M.accept :=
  exists_congr fun _ => and_congr_left' (reflTransGen_iff_savitch _ _)

/-- **Savitch's space bound for space-`s` machines:** the recursion stack uses at
most `3 · ((c+1)(s+2) + ⌈log₂ (n+2)⌉)²` bits, i.e. `O((s + log n)²)`.

* `s = n` (LBAs): `O(n²)`.
* `s = log n`: `O(log² n)`, which is the classical `NL ⊆ DSPACE(log² n)`. -/
theorem savitch_space_tm [Fintype Γ] [Fintype σ] (n s : ℕ) :
    let D := Nat.clog 2 (Fintype.card (Config Γ σ n s))
    savitchSpace D D ≤
      3 * ((Nat.clog 2 (2 * Fintype.card σ * Fintype.card Γ) + 1) * (s + 2)
            + Nat.clog 2 (n + 2)) ^ 2 := by
  intro D
  set c := Nat.clog 2 (2 * Fintype.card σ * Fintype.card Γ)
  set B := (c + 1) * (s + 2) + Nat.clog 2 (n + 2)
  have hD : D ≤ (s + 2) * c + Nat.clog 2 (n + 2) := clog_config_card_le n s
  have h1 : D + 1 ≤ B := by simp only [B]; nlinarith
  have h2 : D ≤ B := by omega
  calc savitchSpace D D = (D + 1) * (3 * D) := rfl
    _ ≤ B * (3 * B) := by gcongr
    _ = 3 * B ^ 2 := by ring

/-! ## Part 5 – A tool for machine constructions

When a machine has **exactly one** possible move in a configuration, the step
relation is a function: the successor is determined. Every concrete machine we
build later is proven correct this way, one configuration at a time. -/

/-- If the move set in configuration `c` is the single move `(q', di, g, dw)`,
then the only successor of `c` is the configuration that move produces. -/
theorem NTM.next_iff_of_step_eq_singleton (M : NTM α Γ σ) {w : List α} {s : ℕ}
    {c : Config Γ σ w.length s} {q' : σ} {di : Dir} {g : Γ} {dw : Dir}
    (h : M.step c.state (inputAt w c.ihead) (c.tape c.whead) = {(q', di, g, dw)})
    (c' : Config Γ σ w.length s) :
    M.Next w c c' ↔
      c' = ⟨q', move c.ihead di, move c.whead dw, Function.update c.tape c.whead g⟩ := by
  unfold Next
  rw [h]
  constructor
  · rintro ⟨q₁, i₁, g₁, d₁, hm, rfl⟩
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    rfl
  · rintro rfl
    exact ⟨q', di, g, dw, rfl, rfl⟩

end Automata.Space
