/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Budget
import Mathlib.Tactic.Linarith

/-!
# G: the guess budget costs `n · log (f / n)` deterministic space

`Replay.dcsl_of_budget`: budget `b · n` gives a DLBA. `Replay.budget_exp`: every NLBA has
budget `2^O(n)`, where the only known deterministic simulation is Savitch's, in space `n²`.
This file interpolates between the two.

**Block edges** (`BE s u v`): from configuration `u`, replaying at most `s` choices leads to `v`
(`Replay.RS`). Replay is deterministic once the choices are fixed (`rs_det`), so an edge is
tested by trying every list of `≤ s` choices. For `s = n + 2` the list fits in `O(n)` cells.

**Theorem (`accepts_iff_savitch_BE`).** If `Budget M f`, then `w` is accepted iff Savitch's
procedure on block edges, with recursion depth `D = ⌈log₂ (f n / s + 1)⌉`, reaches an
accepting configuration. An accepting run is cut into `f n / s + 1` blocks of `≤ s` choices
(`within_BE`).

**Space (`budget_savitch_space`, accounting as in `LBA.savitch_space_lba`).** The recursion
stores `D + 1` levels of `O(n)` bits. The edge test stores one choice list of `s = n + 2`
moves, and one configuration plus a step counter to stop a looping replay (`O(n)` bits). In
total `O(n · (log₂ (f n / n) + 1))`:

| budget `f` | deterministic space |
|---|---|
| `b · n` | `O(n)` (also `Replay.dcsl_of_budget`, as a real DLBA) |
| `n · (log n)^c` | `O(n log log n)` |
| `n^c` | `O(n log n)` |
| `2^O(n)` (every NLBA) | `O(n²)` (Savitch) |

So `DCSL = CSL` says exactly that the factor `log₂ (f / n)` disappears at `f = 2^O(n)`. The
deterministic simulation of the remaining search is directed reachability among `2^O(n)`
configurations, Savitch's problem.

The space count is an accounting of the recursion stack, like `savitch_space_lba`, not a
machine. The edge test is justified by `rs_det`. Once the choice list is fixed, replay is a
function, so `BE s u v` is decided by trying the `≤ |moves|^s` lists one by one. Each replay is
stopped after `#configs · (s + 1)` steps, the size of its state space.

**No machine version (gate G3 failed).** In the real Savitch machine
(`Space/Savitch/Prog.lean`), the base case `base` is a single transducer pass (`baseD`) that
checks one step locally. Testing a block edge instead needs a loop that enumerates choice
lists and replays them. That needs new fields in the cell type `Cw` that every proof of
`Prog.lean` depends on, so it would mean rewriting that file.

**Can the factor be removed? (G4, literature.)** Removing `log₂ (f / n)` at `f = 2^O(n)` is
deterministic linear-space reachability on configuration graphs. Hartmanis–Chang–Kadin–
Mitchell (Lemma 7) state this as `DSPACE(n) = NSPACE(n) ⟺ GAP ∩ KS[log m, log m] ∈ L`:
reachability on graphs with exponentially shorter descriptions. Savitch's `log²` bound for
directed reachability has never been improved. Better bounds are known only for special
graphs: undirected (Reingold, `L`), reach-unambiguous (Allender–Lange,
`log² / log log`), balanced. Configuration graphs of LBAs are general, so no known technique
applies, and the gap stays exactly Savitch's factor.
-/

namespace Automata.LBA.Replay

open Relation Automata.Savitch

variable {α Γ σ : Type} {M : NLBA α Γ σ} {n : ℕ}

/-! ## Replay is deterministic, and splits at any point of the choice list -/

theorem rs_det {a b b' : Config Γ σ n × List (Option (Mv σ Γ))} (h : RS M a b) (h' : RS M a b') :
    b = b' := by
  cases h with
  | det hq hx =>
    cases h' with
    | det _ hx' =>
      rw [hx] at hx'
      rw [Set.singleton_eq_singleton_iff.1 hx']
    | br _ hb _ => exact absurd ⟨_, hx⟩ (br_not_one hb)
  | br hq hb hx =>
    cases h' with
    | det _ hx' => exact absurd ⟨_, hx'⟩ (br_not_one hb)
    | br _ _ _ => rfl

/-- **Splitting a replay** where the first part of the choice list is used up. -/
theorem rs_split {c d : Config Γ σ n} :
    ∀ {A Y : List (Option (Mv σ Γ))}, ReflTransGen (RS M) (c, A ++ Y) (d, []) →
      ∃ e, ReflTransGen (RS M) (c, A) (e, []) ∧ ReflTransGen (RS M) (e, Y) (d, []) := by
  intro A Y h
  generalize hx : ((c, A ++ Y) : Config Γ σ n × List (Option (Mv σ Γ))) = x at h
  induction h using ReflTransGen.head_induction_on generalizing c A with
  | refl =>
    simp only [Prod.mk.injEq, List.append_eq_nil_iff] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact ⟨c, .refl, .refl⟩
  | head hs hr ih =>
    subst hx
    cases A with
    | nil => exact ⟨c, .refl, .head hs hr⟩
    | cons a A =>
      cases hs with
      | det hq hx =>
        obtain ⟨e, h1, h2⟩ := ih (c := ap c _) (A := a :: A) rfl
        exact ⟨e, .head (RS.det hq hx) h1, h2⟩
      | br hq hb hx =>
        obtain ⟨e, h1, h2⟩ := ih (A := A) rfl
        exact ⟨e, .head (RS.br hq hb hx) h1, h2⟩

/-! ## Block edges -/

variable (M) in
/-- **A block edge**: replaying at most `s` choices leads from `u` to `v`. -/
def BE (s : ℕ) (u v : Config Γ σ n) : Prop :=
  ∃ cs : List (Mv σ Γ), cs.length ≤ s ∧ ReflTransGen (RS M) (u, cs.map some) (v, [])

theorem BE.rtg {s : ℕ} {u v : Config Γ σ n} (h : BE M s u v) : ReflTransGen M.Next u v := by
  obtain ⟨cs, -, hr⟩ := h
  exact rs_sound hr

/-- **A replay of `≤ (m + 1) · s` choices is a path of `≤ m + 1` block edges.** -/
theorem within_BE {s : ℕ} :
    ∀ (m : ℕ) {c d : Config Γ σ n} (cs : List (Mv σ Γ)), cs.length ≤ (m + 1) * s →
      ReflTransGen (RS M) (c, cs.map some) (d, []) → Within (BE M s) (m + 1) c d
  | 0, c, d, cs, hl, hr => Or.inr ⟨c, rfl, cs, by simpa using hl, hr⟩
  | m + 1, c, d, cs, hl, hr => by
    by_cases hs : cs.length ≤ s
    · exact (show Within (BE M s) 1 c d from Or.inr ⟨c, rfl, cs, hs, hr⟩).mono (by omega)
    · have hsplit := cs.take_append_drop (cs.length - s)
      rw [← hsplit, List.map_append] at hr
      obtain ⟨e, h1, h2⟩ := rs_split hr
      refine Or.inr ⟨e, within_BE m _ ?_ h1, _, ?_, h2⟩
      · simp only [List.length_take]
        rw [Nat.add_mul] at hl
        omega
      · simp only [List.length_drop]
        omega

theorem rtg_of_BE {s : ℕ} {u v : Config Γ σ n} (h : ReflTransGen (BE M s) u v) :
    ReflTransGen M.Next u v := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.trans he.rtg

/-! ## Acceptance through block edges -/

/-- **An accepting run is a path of `f n / s + 1` block edges.** -/
theorem accepts_iff_within {f : ℕ → ℕ} (hB : Budget M f) {s : ℕ} (hs : 0 < s) (w : List α) :
    w ∈ M.accepts ↔
      ∃ v, Within (BE M s) (f w.length / s + 1) (M.init w) v ∧ v.1 ∈ M.accept := by
  constructor
  · intro hw
    obtain ⟨k, c, hc, hca, hk⟩ := hB w hw
    obtain ⟨cs, hcs, H⟩ := replay_of_crun hc hca
    obtain ⟨d, hr, hd⟩ := H []
    rw [List.append_nil] at hr
    have h1 := Nat.lt_div_mul_add (a := f w.length) hs
    refine ⟨d, within_BE _ cs ?_ hr, hd⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · rintro ⟨v, hv, ha⟩
    exact ⟨v, rtg_of_BE hv.reflTransGen, ha⟩

open Classical in
/-- **Savitch on block edges decides a budgeted NLBA**, with recursion depth
`⌈log₂ (f n / s + 1)⌉`. -/
theorem accepts_iff_savitch_BE [Fintype Γ] [Fintype σ] {f : ℕ → ℕ} (hB : Budget M f) {s : ℕ}
    (hs : 0 < s) (w : List α) :
    w ∈ M.accepts ↔ ∃ v, savitch (BE M s) (Nat.clog 2 (f w.length / s + 1)) (M.init w) v = true ∧
      v.1 ∈ M.accept := by
  constructor
  · intro hw
    obtain ⟨v, hv, ha⟩ := (accepts_iff_within hB hs w).1 hw
    exact ⟨v, (savitch_iff _ _ _).2 (hv.mono (Nat.le_pow_clog (by norm_num) _)), ha⟩
  · rintro ⟨v, hv, ha⟩
    exact ⟨v, rtg_of_BE ((savitch_iff _ _ _).1 hv).reflTransGen, ha⟩

/-! ## The space count -/

/-- Bits of the edge test: a list of `s` choices, one configuration and a step counter. -/
def edgeSpace (s b mv : ℕ) : ℕ := s * mv + 2 * b

/-- **The space count.** Savitch on block edges of size `n + 2`, with `D` levels for budget
`f`, uses at most `C · (n + 2) · (D + 1)` bits, where `C` depends only on the machine. With
`D = ⌈log₂ (f n / (n + 2) + 1)⌉` this is `O(n · (log (f n / n) + 1))`. -/
theorem budget_savitch_space [Fintype Γ] [Fintype σ] (f : ℕ → ℕ) (n : ℕ) :
    let D := Nat.clog 2 (f n / (n + 2) + 1)
    let B := Nat.clog 2 (Fintype.card (Config Γ σ n))
    let c := Nat.clog 2 (2 * Fintype.card σ * Fintype.card Γ)
    let mv := Nat.clog 2 (Fintype.card (Option (Mv σ Γ)))
    savitchSpace D B + edgeSpace (n + 2) B mv ≤ (5 * c + mv) * (n + 2) * (D + 1) := by
  intro D B c mv
  have hB : B ≤ (n + 2) * c := clog_config_card_le n
  simp only [savitchSpace, edgeSpace]
  have h1 : (D + 1) * (3 * B) ≤ (D + 1) * (3 * ((n + 2) * c)) := by gcongr
  have h2 : (n + 2) * mv + 2 * B ≤ ((n + 2) * mv + 2 * ((n + 2) * c)) * (D + 1) := by
    have : (n + 2) * mv + 2 * B ≤ (n + 2) * mv + 2 * ((n + 2) * c) := by omega
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  nlinarith

end Automata.LBA.Replay
