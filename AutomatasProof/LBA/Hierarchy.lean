/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Complete
import AutomatasProof.Space.ToLBA
import AutomatasProof.Space.Savitch.Main
import AutomatasProof.Space.QuadSim.MainN

/-!
# B3: diagonalization, the space hierarchy, and why it stops short of the LBA problem

The **space hierarchy theorem** says `DSPACE(n) ⊊ DSPACE(n²)`. Its classical proof has two
halves:

1. **The diagonal half.** Write every machine `M` down as a word `code M`. The diagonal
   language `{code M | M rejects code M}` differs from the language of every machine on that
   machine's own code, so no machine of the class accepts it.
2. **The simulation half.** A machine with quadratic space can read `code M` and run `M` on it.

This file proves half 1 **completely**, for deterministic *and* nondeterministic LBAs. In the
deterministic case half 2 is proven too (`Space/QuadSim/`), for a diagonal language chosen to
fit the simulator: `QDiag`, the language of a quadratic-space machine that reads the code of a
DLBA `M` (in the code alphabet `Lt`, written in `In` by `ltIn`) and runs `M` on it. It answers
the opposite of `M` on the codes of the DLBAs that always halt, which is enough, since every
DCSL language has such a DLBA (`DetCompl`). So no step clock is needed.

In the nondeterministic case the simulator `simN` (`Space/QuadSim/RunN.lean`) answers **like**
the NLBA whose code it reads; it guesses the moves. Its language `QAccN` is not
context-sensitive: otherwise its complement would be (Immerman–Szelepcsényi), by some NLBA,
which errs on its own code. So the complement is taken outside the machine, not inside it.

## The codes

The universal NLBA of `AutomatasProof/LBA/Universal/` already writes machines down: an NLBA
`M` over the alphabet `In` and an input `w` become the word `enc M w`. We take

  `code M = enc M allIn`,

the encoding of `M` on the word listing every letter of `In` once. This word holds `M`'s
prefix and suffix blocks and the block of **every** letter, so it fixes `enc M w` for every `w`
(`enc_eq_of_code_eq`). By the universal machine, it therefore fixes `M`'s language
(`accepts_of_code_eq`). Different machines can share a code, but only if they accept the same
words, which is all that diagonalization needs.

## Results

* `diagD_not_dcsl`: the diagonal language against DLBAs is not deterministic
  context-sensitive.
* `diag_not_csl`: the diagonal language against NLBAs is not context-sensitive.
* `dspace_sq_not_subset`: **the deterministic space hierarchy** `DSPACE(n²) ⊄ DSPACE(n)`,
  unconditionally.
* `nspace_sq_not_subset`: **the nondeterministic space hierarchy** `NSPACE(n²) ⊄ NSPACE(n)`,
  unconditionally.

## Why this cannot settle `DCSL = CSL` (the limitation)

* The diagonal against NLBAs is never context-sensitive (`diag_not_csl`), so it cannot lie in
  `CSL \ DCSL`.
* The diagonal against DLBAs separates the classes **exactly when** it is context-sensitive
  (`diagD_csl_iff`), which is as hard as the problem itself. The same holds for `QDiag`.
* Savitch's theorem (`savitchTM`, proven for machines in `Space/Savitch/`) puts `CSL` inside
  `DSPACE(n²)`. Then the hierarchy gap
  `DCSL ⊊ DSPACE(n²)` (now proven) must lie in at least one of the two steps of
  `DCSL ⊆ CSL ⊆ DSPACE(n²)`. Diagonalization alone does not say which one
  (`hierarchy_gap`, unconditional).
* **Relativization (documented, not formalized).** Diagonalization relativizes: it works the
  same for machines with an oracle. For space-bounded oracle machines there are oracle worlds
  in which the deterministic and nondeterministic classes are equal, and others in which they
  differ. This depends on the oracle-access model (Ladner–Lynch; Ruzzo–Simon–Tompa). So no
  argument that only uses simulation and diagonalization can settle the question.
-/

namespace Automata.Hierarchy

open Automata.LBA Automata.Space Automata.Universal

instance : Finite In :=
  Finite.of_injective
    (fun x : In => (x.tag, x.kind, x.first, x.last, x.mQ, x.mG, x.mQ', x.mG', x.acc, x.dir))
    (by
      rintro ⟨_, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl)

noncomputable instance : Fintype In := Fintype.ofFinite In

/-- Every letter of the universal alphabet, once. -/
noncomputable def allIn : List In := (Finset.univ : Finset In).toList

theorem mem_allIn (a : In) : a ∈ allIn := Finset.mem_toList.mpr (Finset.mem_univ a)

/-! ## Codes determine languages -/

/-- Equal-length blocks can be read back from their concatenation. -/
theorem flatten_inj {β : Type} {B : ℕ} : ∀ {l l' : List (List β)}, l.length = l'.length →
    (∀ x ∈ l, x.length = B) → (∀ x ∈ l', x.length = B) → l.flatten = l'.flatten →
    l = l'
  | [], [], _, _, _, _ => rfl
  | a :: l, a' :: l', hl, h1, h2, h => by
    simp only [List.flatten_cons] at h
    obtain ⟨rfl, h'⟩ := List.append_inj h
      (by rw [h1 a List.mem_cons_self, h2 a' List.mem_cons_self])
    rw [flatten_inj (by simpa using hl) (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) h']

variable {Γ σ Γ' σ' : Type} [Fintype Γ] [Fintype σ] [Fintype Γ'] [Fintype σ']

/-- **The code of an NLBA over `In`.** -/
noncomputable def code (M : NLBA In Γ σ) : List In := enc M allIn

theorem flat_len (M : NLBA In Γ σ) (w : List In) :
    ((w.map (hblk M)).flatten).length = w.length * (BB M - 1 + 1) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.flatten_cons, List.length_append, ih, hblk_len, List.length_cons,
      Nat.succ_mul]
    omega

theorem code_len (M : NLBA In Γ σ) :
    (code M).length = (BB M - 1) + allIn.length * (BB M - 1 + 1) + (BB M - 1) := by
  rw [code, enc, List.length_append, List.length_append, pre_len, suf_len, flat_len]

/-- Two machines with the same code have the same block length. -/
theorem bb_eq_of_code_eq {M : NLBA In Γ σ} {M' : NLBA In Γ' σ'} (h : code M = code M') :
    BB M - 1 = BB M' - 1 := by
  have hl := congrArg List.length h
  rw [code_len, code_len] at hl
  rcases lt_trichotomy (BB M - 1) (BB M' - 1) with hlt | heq | hgt
  · have := Nat.mul_le_mul_left allIn.length (show BB M - 1 + 1 ≤ BB M' - 1 + 1 by omega)
    omega
  · exact heq
  · have := Nat.mul_le_mul_left allIn.length (show BB M' - 1 + 1 ≤ BB M - 1 + 1 by omega)
    omega

/-- **A code fixes the encoding of every input.** -/
theorem enc_eq_of_code_eq {M : NLBA In Γ σ} {M' : NLBA In Γ' σ'} (h : code M = code M')
    (w : List In) : enc M w = enc M' w := by
  have hb := bb_eq_of_code_eq h
  have h' := h
  rw [code, code, enc, enc] at h'
  obtain ⟨h1, hsuf⟩ := List.append_inj h' (by
    rw [List.length_append, List.length_append, pre_len, pre_len, flat_len, flat_len, hb])
  obtain ⟨hpre, hfl⟩ := List.append_inj h1 (by rw [pre_len, pre_len, hb])
  have hmap : allIn.map (hblk M) = allIn.map (hblk M') := by
    refine flatten_inj (B := BB M - 1 + 1) (by simp) ?_ ?_ hfl
    · intro x hx
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      exact hblk_len M a
    · intro x hx
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      rw [hblk_len, hb]
  have hh : hblk M = hblk M' :=
    funext fun a => (List.map_inj_left.mp hmap) a (mem_allIn a)
  rw [enc, enc, hpre, hsuf, hh]

/-- **A code fixes the language** (through the universal machine). -/
theorem accepts_of_code_eq {M : NLBA In Γ σ} {M' : NLBA In Γ' σ'} (h : code M = code M')
    (w : List In) : w ∈ M.accepts ↔ w ∈ M'.accepts := by
  rw [universal M w, universal M' w, enc_eq_of_code_eq h]

/-! ## The diagonal half (proven) -/

/-- **The diagonal language against NLBAs**: codes of machines that reject their own code. -/
def Diag : Set (List In) :=
  {x | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : NLBA In Γ σ),
    code M = x ∧ x ∉ M.accepts}

/-- **The diagonal language against DLBAs.** -/
def DiagD : Set (List In) :=
  {x | ∃ (Γ σ : Type) (_ : Fintype Γ) (_ : Fintype σ) (M : DLBA In Γ σ),
    code M.toNLBA = x ∧ x ∉ M.accepts}

/-- **No NLBA accepts the diagonal language.** Run any candidate `M` on its own code. -/
theorem diag_not_csl : Diag ∉ CSL In := by
  rintro ⟨Γ, σ, hΓ, hσ, M, hM⟩
  have key : code M ∈ Diag ↔ code M ∉ Diag := by
    constructor
    · rintro ⟨Γ', σ', _, _, M', hc, hn⟩
      rw [← hM]
      exact fun hm => hn ((accepts_of_code_eq hc _).mpr hm)
    · intro hn
      exact ⟨Γ, σ, hΓ, hσ, M, rfl, by rw [hM]; exact hn⟩
  exact iff_not_self key

/-- **No DLBA accepts the deterministic diagonal language.** -/
theorem diagD_not_dcsl : DiagD ∉ DCSL In := by
  rintro ⟨Γ, σ, hΓ, hσ, M, hM⟩
  have key : code M.toNLBA ∈ DiagD ↔ code M.toNLBA ∉ DiagD := by
    constructor
    · rintro ⟨Γ', σ', _, _, M', hc, hn⟩
      rw [← hM]
      exact fun hm => hn ((accepts_of_code_eq hc _).mpr hm)
    · intro hn
      exact ⟨Γ, σ, hΓ, hσ, M, rfl, by rw [hM]; exact hn⟩
  exact iff_not_self key

/-! ## The simulation half -/

/-- The kind of a code segment, as a tag and a kind of `In`. -/
def skIn : Automata.Space.QuadSim.SK → DetCompl.Tag × Kind
  | .st => (.L, .cfg)
  | .ac => (.L, .ent)
  | .lm => (.L, .pad)
  | .rm => (.M, .cfg)
  | .em => (.M, .ent)
  | .ent => (.M, .pad)

theorem skIn_inj : Function.Injective skIn := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by simp [skIn])

/-- **The code alphabet, written in `In`.** -/
def ltIn (b : Automata.Space.QuadSim.Lt) : In :=
  ⟨(skIn b.k).1, (skIn b.k).2, b.fst, b.lst, b.m1, b.m2, b.m3, b.m4, false, b.dir⟩

theorem ltIn_inj : Function.Injective ltIn := by
  rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ h
  simp only [ltIn, In.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10⟩ := h
  have h0 := skIn_inj (Prod.ext h1 h2)
  subst h0 h3 h4 h5 h6 h7 h8 h10
  rfl

/-- **The quadratic diagonal language** over `In`: the language of the simulator of
`Space/QuadSim/` with `9n²` work cells. -/
noncomputable abbrev QDiagIn : Set (List In) := Automata.Space.QuadSim.QDiag ltIn

/-- **The simulation half (proven).** `QDiagIn ∈ DSPACE(n²)`. -/
theorem qdiag_dspace : QDiagIn ∈ DSPACE In (fun n => n * n) :=
  Automata.Space.QuadSim.qdiag_dspace ltIn

/-- **The diagonal half for `QDiagIn`**: no DLBA accepts it. -/
theorem qdiag_not_dcsl : QDiagIn ∉ DCSL In :=
  Automata.Space.QuadSim.qdiag_not_dcsl ltIn_inj

/-- **The deterministic space hierarchy**: `DSPACE(n²) ⊄ DSPACE(n)`. -/
theorem dspace_sq_not_subset : ¬ DSPACE In (fun n => n * n) ⊆ DSPACE In (fun n => n) :=
  Automata.Space.QuadSim.dspace_sq_not_subset ltIn_inj

/-- **The language of the nondeterministic simulator** over `In`, with `9n²` work cells. -/
noncomputable abbrev QAccNIn : Set (List In) := Automata.Space.QuadSim.QAccN ltIn

/-- `QAccNIn ∈ NSPACE(n²)`. -/
theorem qaccN_nspace : QAccNIn ∈ NSPACE In (fun n => n * n) :=
  Automata.Space.QuadSim.qaccN_nspace ltIn

/-- `QAccNIn` is not context-sensitive. -/
theorem qaccN_not_csl : QAccNIn ∉ CSL In :=
  Automata.Space.QuadSim.qaccN_not_csl ltIn_inj

/-- **The nondeterministic space hierarchy**: `NSPACE(n²) ⊄ NSPACE(n)`. -/
theorem nspace_sq_not_subset : ¬ NSPACE In (fun n => n * n) ⊆ NSPACE In (fun n => n) :=
  Automata.Space.QuadSim.nspace_sq_not_subset ltIn_inj

/-! ## The limitation -/

/-- **The deterministic diagonal separates `DCSL` from `CSL` exactly when it is
context-sensitive.** -/
theorem diagD_csl_iff : DiagD ∈ CSL In ↔ DiagD ∈ CSL In \ DCSL In :=
  ⟨fun h => ⟨h, diagD_not_dcsl⟩, fun h => h.1⟩

/-- If the deterministic diagonal is context-sensitive, nondeterminism is strictly
stronger. -/
theorem strict_of_diagD_csl (h : DiagD ∈ CSL In) : LBAStrict In :=
  Set.ssubset_iff_subset_ne.mpr ⟨dcsl_subset_csl In, fun he => diagD_not_dcsl (he ▸ h)⟩

/-- … so proving that it is context-sensitive is at least as hard as Path B. Under
`LBAEqual` it is not context-sensitive. -/
theorem diagD_not_csl_of_equal (h : LBAEqual In) : DiagD ∉ CSL In := by
  intro hD
  have : DCSL In = CSL In := h
  exact diagD_not_dcsl (this ▸ hD)

/-- **Savitch at the machine level**: `NSPACE(n) ⊆ DSPACE(n²)`. -/
def SavitchTM : Prop := NSPACE In (fun n => n) ⊆ DSPACE In (fun n => n * n)

/-- `SavitchTM` holds: the deterministic block-program machine of `Space/Savitch/` runs
Savitch's recursion in quadratic space (`nspace_subset_dspace_sq`). -/
theorem savitchTM : SavitchTM :=
  Automata.Space.SavitchTM.nspace_subset_dspace_sq In

/-- **Where the hierarchy gap sits.** By Savitch and the space hierarchy,
`DCSL ⊆ CSL ⊆ DSPACE(n²)` and `DCSL ≠ DSPACE(n²)`. So one of the two inclusions is strict,
but diagonalization does not tell which: either nondeterminism helps in linear space, or
quadratic deterministic space beats linear nondeterministic space. -/
theorem hierarchy_gap : LBAStrict In ∨ CSL In ⊂ DSPACE In (fun n => n * n) := by
  by_cases hD : QDiagIn ∈ CSL In
  · exact Or.inl (Set.ssubset_iff_subset_ne.mpr
      ⟨dcsl_subset_csl In, fun he => qdiag_not_dcsl (he ▸ hD)⟩)
  · refine Or.inr (Set.ssubset_iff_subset_ne.mpr ⟨?_, fun he => hD (he ▸ qdiag_dspace)⟩)
    rw [csl_eq_nspace]
    exact savitchTM

end Automata.Hierarchy
