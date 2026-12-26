/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Catalytic.Reach
import Mathlib.Tactic.Linarith

/-!
# C3: every CSL is decided in linear workspace with a borrowed exponential tape

This file applies the catalytic Savitch algorithm (`Catalytic.Register`, `Catalytic.Reach`) to
the configuration graph of an NLBA on inputs of length `n`. Write `N` for the number of
configurations and `D = ⌈log₂ N⌉ = O(n)`.

**Theorem (`accepts_iff_catalytic`).** `w ∈ M.accepts` iff some accepting configuration `c` and
some modulus `q ≤ B` make the catalytic test `test (adjMod M.Next q) D (init w) c` return a
nonzero value. This holds for **every** initial contents of the borrowed memory, and every
test restores it.

**Accounting (`catalytic_space`)**, in the convention of `savitch_space_lba`:
* *Workspace* (`catWork D b m = 3D + 3b + 3m`):
  * the position in the program `P D`: per level, the phase (1, 2 or 3) and the direction
    (forward or inverse), at most 3 bits;
  * the current base instruction's edge `(u, v)` and the loop variable `c`, each a vertex
    of `b` bits;
  * the modulus `q`, the saved register reading `r` and one temporary, each `m` bits.

  With `b = D` and `m = ⌈log₂ B⌉ ≤ 2D + 3`, this is at most `(12c + 9)(n + 2)` bits, where `c`
  depends only on the machine. That is **linear**.
* *Catalyst* (`catSize D N m = (D + 2) · N · m`): `D + 2` blocks of `N` registers of `m` bits
  each. That is `2^{O(n)}`.

Compare `savitch_space_lba`: `O(n²)` workspace and no catalyst. The catalytic version moves the
midpoints of Savitch's stack into borrowed memory as linear-algebra garbage that cancels.

**Removing the crutch (`accepts_iff_zero_catalyst`).** The test is correct for every initial
memory, in particular for the all-zero one. So the procedure is an ordinary deterministic one
whose space is workspace plus catalyst. **A catalyst of size `O(n)` would therefore prove
DCSL = CSL.** See `Frontier` (C4) for why the known ways of shrinking the catalyst give back
exactly Savitch's `n²`.
-/

namespace Automata.LBA

open Automata.Savitch Automata.Catalytic

variable {α Γ σ : Type} [Fintype Γ] [Fintype σ]

open Classical in
/-- **NLBA acceptance by catalytic tests.** Fix any contents `cat q` of the borrowed memory.
The depth is `D = ⌈log₂ #configs⌉`, and the moduli range over `q ≤ B`. -/
theorem NLBA.accepts_iff_catalytic (M : NLBA α Γ σ) (w : List α)
    (cat : ∀ q : ℕ, Mem (ZMod q) (Config Γ σ w.length)) :
    let N := Fintype.card (Config Γ σ w.length)
    let D := Nat.clog 2 N
    w ∈ M.accepts ↔ ∃ c : Config Γ σ w.length, c.1 ∈ M.accept ∧
      ∃ q ∈ Finset.Icc 1 (modB (2 ^ D) N),
        (test (adjMod (M.Next (n := w.length)) q) D (M.init w) c (cat q)).1 ≠ 0 := by
  intro N D
  refine exists_congr fun c => ?_
  rw [and_comm, ← within_iff_test]
  refine and_congr_right' ⟨fun h => ?_, Within.reflTransGen⟩
  exact (reflTransGen_iff_within_card.mp h).mono (Nat.le_pow_clog (by norm_num) _)

open Classical in
/-- **The catalyst can be all zeros.** The same procedure, started on an all-zero borrowed
memory, is an ordinary deterministic decision procedure. Its space is workspace plus catalyst. -/
theorem NLBA.accepts_iff_zero_catalyst (M : NLBA α Γ σ) (w : List α) :
    let N := Fintype.card (Config Γ σ w.length)
    let D := Nat.clog 2 N
    w ∈ M.accepts ↔ ∃ c : Config Γ σ w.length, c.1 ∈ M.accept ∧
      ∃ q ∈ Finset.Icc 1 (modB (2 ^ D) N),
        (test (adjMod (M.Next (n := w.length)) q) D (M.init w) c 0).1 ≠ 0 :=
  M.accepts_iff_catalytic w fun _ => 0

/-- Workspace bits of the catalytic test: program position (`3D`), three vertices (`3b`) and
three small numbers (`3m`). -/
def catWork (D b m : ℕ) : ℕ := 3 * D + 3 * b + 3 * m

/-- Catalyst bits: `D + 2` blocks of `N` registers of `m` bits. -/
def catSize (D N m : ℕ) : ℕ := (D + 2) * N * m

theorem clog_modB_le (D : ℕ) : Nat.clog 2 (modB (2 ^ D) (2 ^ D)) ≤ 2 * D + 3 := by
  apply Nat.clog_le_of_le_pow
  have h1 : Nat.clog 2 (2 ^ D) = D := Nat.clog_pow 2 D (by norm_num)
  have h2 : D ≤ 2 ^ D := Nat.lt_two_pow_self.le
  have h3 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  simp only [modB, h1]
  calc 2 ^ D * D + 7 ≤ 2 ^ D * 2 ^ D * 8 := by nlinarith
    _ = 2 ^ (2 * D + 3) := by ring

/-- **Catalytic space for LBAs.** On inputs of length `n`, with `D = ⌈log₂ #configs⌉`:
* the workspace is at most `(12c + 9)(n + 2)` bits, which is linear, with `c` depending only on
  the machine;
* the catalyst is at most `(2D + 3)² · 2^D` bits, with `D ≤ c(n + 2)`.

The modulus bound is computed for `2^D` vertices, which is at least `#configs`, so it covers
every configuration count. -/
theorem catalytic_space (n : ℕ) :
    let c := Nat.clog 2 (2 * Fintype.card σ * Fintype.card Γ)
    let D := Nat.clog 2 (Fintype.card (Config Γ σ n))
    let m := Nat.clog 2 (modB (2 ^ D) (2 ^ D))
    catWork D D m ≤ (12 * c + 9) * (n + 2) ∧
      catSize D (2 ^ D) m ≤ (2 * D + 3) ^ 2 * 2 ^ D ∧ D ≤ c * (n + 2) := by
  intro c D m
  have hD : D ≤ (n + 2) * c := clog_config_card_le n
  have hm : m ≤ 2 * D + 3 := clog_modB_le D
  refine ⟨?_, ?_, by linarith⟩
  · simp only [catWork]; nlinarith
  · simp only [catSize]
    calc (D + 2) * 2 ^ D * m ≤ (2 * D + 3) * 2 ^ D * (2 * D + 3) := by gcongr <;> omega
      _ = _ := by ring

end Automata.LBA
