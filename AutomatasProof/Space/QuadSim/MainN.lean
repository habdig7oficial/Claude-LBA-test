/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.QuadSim.RunN
import AutomatasProof.Space.QuadSim.Main
import AutomatasProof.LBA.Complement

/-!
# The nondeterministic space hierarchy: `NSPACE(n²) ⊄ NSPACE(n)`

The language `QAccN ι` of the nondeterministic simulator `simN ι`, with `9n²` work cells, lies
in `NSPACE(n²)` by construction (`qaccN_nspace`). On the code of every NLBA `M` it answers
**like** `M` (`simN_correct`), so it is no diagonal language by itself. The complement does
the diagonalization, outside the machine: if `QAccN ι` were context-sensitive, so would be its
complement (Immerman–Szelepcsényi, `csl_compl`), by some NLBA `M`. On the code of `M`,

```
  code M ∈ QAccN  ↔  code M ∈ M.accepts  =  QAccNᶜ,
```

a contradiction (`qaccN_not_csl`). Hence **`NSPACE(n²) ⊄ NSPACE(n)`**
(`nspace_sq_not_subset`), for every alphabet into which the code alphabet `Lt` injects.
-/

namespace Automata.Space.QuadSim

open Automata.LBA (NLBA CSL)

variable {α : Type}

/-- **The language of the nondeterministic simulator** with `9n²` work cells: the codes of the
NLBAs that accept their own code. -/
noncomputable def QAccN (ι : Lt → α) : Set (List α) :=
  (simN ι).lang (fun n => (8 + 1) * (n * n))

/-- `QAccN ι` is accepted in nondeterministic space `n²`. -/
theorem qaccN_nspace (ι : Lt → α) : QAccN ι ∈ NSPACE α (fun n => n * n) :=
  Compress.nspace_compress_gen α 8 (fun n => n * n)
    ⟨_, _, inferInstance, inferInstance, simN ι, rfl⟩

/-- **`QAccN ι` is not context-sensitive.** -/
theorem qaccN_not_csl {ι : Lt → α} (hι : Function.Injective ι) : QAccN ι ∉ CSL α := by
  intro h
  obtain ⟨Γ, σ, hΓ, hσ, M, hM⟩ := Automata.LBA.csl_compl h
  have key := simN_correct (M := M) hι _ (space_ok (code_pos ι M))
  change code ι M ∈ QAccN ι ↔ _ at key
  rw [hM] at key
  exact iff_not_self key

/-- **`NSPACE(n²) ⊄ NSPACE(n)`**, for every alphabet into which `Lt` injects. -/
theorem nspace_sq_not_subset {ι : Lt → α} (hι : Function.Injective ι) :
    ¬ NSPACE α (fun n => n * n) ⊆ NSPACE α (fun n => n) := by
  intro hs
  exact qaccN_not_csl hι (by rw [csl_eq_nspace]; exact hs (qaccN_nspace ι))

end Automata.Space.QuadSim
