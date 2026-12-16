/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.Space.Savitch.Main
import AutomatasProof.Space.ProgAPI

/-!
# Short runs need only `O(n log n)` deterministic space

Savitch's simulation (`nspace_subset_dspace_sq`) uses `O(n)` recursion levels because a run of
a linear-space machine may be exponentially long. If every accepting input has an accepting
run of **polynomial** length `≤ (n + 2)^c` (`ShortRuns M c`), then `O(log n)` levels are
enough, and the language is in

  `DSPACE( ((c + 1)(⌈log₂ (n + 2)⌉ + 1) + 1) · (n + 2) ) = DSPACE(n log n)`

(`short_dspace`). This is the "short paths" case of the frontier: such languages sit between
`DSPACE(n)` and `DSPACE(n log n)`, and whether they are in `DSPACE(n)` is open
(`ShortRunsLinear`).

## The program

It is the Savitch program `prog M K` (Space/Savitch/Prog.lean) with a new start, built through
the program API (`Space/ProgAPI.lean`, `rtg_map`):

* `none` – **halving**: kill every second live cell of block `0` (live = `ph = false`), and
  add `K` to the level (raise the first level digit `0` to `K`). Repeat while something was
  killed. Starting from `n + 2` live cells, the loop runs `⌈log₂(n+2)⌉ + 1` times
  (`half_loop`), so the level becomes `L = K · (⌈log₂(n+2)⌉ + 1)`.
* `some .init` – like Savitch's `init`, but it keeps the level.
* `some I` – Savitch's instruction `I`.

Then Savitch's `root` search runs with recursion depth `L`, i.e. it finds the runs of length
`≤ 2^(L-1)`, which covers `(n + 2)^c` for `K = c + 1`.
-/

namespace Automata.Space.SavitchTM

open Automata.LBA (Dir move)
open Automata.Space.BlockProg Automata.Space.ProgAPI Automata.Savitch

variable {α Γ σ : Type}

/-! ## The program -/

section Program

variable [Fintype Γ] [Fintype σ] (M : NTM α Γ σ) (K : ℕ)

/-- **Halving.** `b1`: the next live cell is kept; `b2`: the level digit was placed; `pv`
becomes `some _` once a cell is killed. -/
def halfD (s : TS Γ σ) (_ : InSym α) (x : Cw Γ σ K) : TS Γ σ × Cw Γ σ K :=
  ({ s with
      b1 := if x.ph then s.b1 else !s.b1
      b2 := s.b2 || (!s.b2 && decide (x.lv.val = 0))
      pv := if !x.ph && !s.b1 then some (x.A, x.A) else s.pv },
    { x with
      ph := x.ph || (!x.ph && !s.b1)
      lv := if !s.b2 && decide (x.lv.val = 0) then Fin.last K else x.lv })

/-- `init`, keeping the level. -/
noncomputable def initSD (s : TS Γ σ) (z : InSym α) (x : Cw Γ σ K) : TS Γ σ × Cw Γ σ K :=
  (s, { x with
    A := ⟨initG M z, true, true, M.start⟩
    Md := zeroC M
    rt := true
    ph := false })

/-- **The short-run Savitch program.** -/
noncomputable def progS : Option SI → Kind α (Cw Γ σ K) (TS Γ σ) (Option SI)
  | none => .pass ts1 (halfD K) fun s => if s.pv.isSome then none else some .init
  | some .init => .pass ts1 (initSD M K) fun _ => some .rootTry
  | some I => (prog M K I).map some

end Program

/-! ## Halving, in closed form -/

section Half

variable {K : ℕ}

/-- The number of live cells among `0, …, k - 1`. -/
def cnt (b : ℕ → Cw Γ σ K) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cnt b k + if (b k).ph then 0 else 1

theorem cnt_mono (b : ℕ → Cw Γ σ K) {j k : ℕ} (h : j ≤ k) : cnt b j ≤ cnt b k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp only [cnt]; omega)

variable (w : List α)

/-- The scan state before cell `k`. -/
theorem half_scan (hK : 1 ≤ K) (b : ℕ → Cw Γ σ K) (p : ℕ)
    (hlv : ∀ i < w.length + 2, (b i).lv.val = if i < p then K else 0) :
    ∀ k ≤ w.length + 2, (sc1 (halfD K) ts1 (zN w) b k).b1 = decide (cnt b k % 2 = 0) ∧
      (sc1 (halfD K) ts1 (zN w) b k).b2 = decide (p < k) ∧
      (sc1 (halfD K) ts1 (zN w) b k).pv.isSome = decide (2 ≤ cnt b k) := by
  intro k hk
  induction k with
  | zero => simp [sc1, ts1, cnt]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hl := hlv k (by omega)
    simp only [sc1, halfD, cnt]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]
      rcases Nat.mod_two_eq_zero_or_one (cnt b k) with hc | hc <;>
        by_cases hp : (b k).ph = true <;> simp [hp, hc, Nat.add_mod]
    · rw [h2]
      by_cases hkp : k < p <;> simp only [hkp, ↓reduceIte] at hl <;>
        by_cases hpk : p < k <;> simp [hl, hpk] <;> omega
    · by_cases hp : (b k).ph = true
      · simp [hp, h3]
      · by_cases hc : cnt b k % 2 = 0 <;> simp [hp, hc, h3, h1] <;> omega

/-- The cell after halving. -/
theorem half_out (hK : 1 ≤ K) (b : ℕ → Cw Γ σ K) (p : ℕ)
    (hlv : ∀ i < w.length + 2, (b i).lv.val = if i < p then K else 0) (i : ℕ)
    (hi : i < w.length + 2) :
    (o1 (halfD K) ts1 (zN w) b i).ph = ((b i).ph || decide (cnt b i % 2 = 1)) ∧
      (o1 (halfD K) ts1 (zN w) b i).lv.val = if i < p + 1 then K else 0 := by
  obtain ⟨h1, h2, -⟩ := half_scan w hK b p hlv i hi.le
  have hl := hlv i hi
  simp only [o1, halfD, h1, h2]
  refine ⟨?_, ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one (cnt b i) with hc | hc <;>
      by_cases hp : (b i).ph = true <;> simp [hp, hc]
  · have hK0 : K ≠ 0 := by omega
    by_cases hip : i < p <;> simp only [hip, ↓reduceIte] at hl <;>
      by_cases hpi : p < i <;> simp [hl, hpi, hK0] <;> omega

/-- Live cells after halving: `⌈a / 2⌉` of `a`. -/
theorem cnt_half (b b' : ℕ → Cw Γ σ K) (m : ℕ)
    (h : ∀ i < m, (b' i).ph = ((b i).ph || decide (cnt b i % 2 = 1))) :
    cnt b' m = (cnt b m + 1) / 2 := by
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [cnt, cnt, ih fun i hi => h i (by omega), h m (by omega)]
    rcases Nat.mod_two_eq_zero_or_one (cnt b m) with hc | hc <;>
      by_cases hp : (b m).ph = true <;> simp [hp, hc] <;> omega

/-- The level sum of the shape "`K` before `p`, `0` after". -/
theorem sum_shape (m p : ℕ) :
    ∑ i ∈ Finset.range m, (if i < p then K else 0) = K * min p m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : m < p
    · simp only [h, ↓reduceIte]
      rw [min_eq_right h.le, min_eq_right (by omega)]; ring
    · simp only [h, ↓reduceIte]
      rw [min_eq_left (by omega), min_eq_left (by omega)]; ring

/-- Live cells after `p` halvings of `m`. -/
def aP (m p : ℕ) : ℕ := (m + 2 ^ p - 1) / 2 ^ p

theorem aP_succ (m p : ℕ) (hm : 1 ≤ m) : (aP m p + 1) / 2 = aP m (p + 1) := by
  unfold aP
  have hp : 0 < 2 ^ p := by positivity
  rw [← Nat.add_div_right _ hp, Nat.div_div_eq_div_mul, ← pow_succ]
  congr 1
  rw [pow_succ]
  omega

theorem aP_le_one (m p : ℕ) (hm : 1 ≤ m) : aP m p ≤ 1 ↔ m ≤ 2 ^ p := by
  unfold aP
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
  omega

end Half

/-! ## The halving loop -/

section Loop

variable [Fintype Γ] [Fintype σ] (M : NTM α Γ σ) (K : ℕ) (w : List α) (S : ℕ)

/-- Block `0` after `p` halvings. -/
def HInv (p : ℕ) (b : ℕ → Cw Γ σ K) : Prop :=
  (∀ i < w.length + 2, (b i).lv.val = if i < p then K else 0) ∧
    cnt b (w.length + 2) = aP (w.length + 2) p

theorem clog_lt (m : ℕ) (hm : 1 ≤ m) : Nat.clog 2 m < m := by
  have h : m ≤ 2 ^ (m - 1) := by
    have := Nat.lt_two_pow_self (n := m - 1)
    omega
  have := Nat.clog_le_of_le_pow h
  omega

variable {M K w S}

/-- One halving pass. -/
theorem half_step (hK : 1 ≤ K) (hS : 1 ≤ nb w.length S) {p : ℕ} (_hp : p < w.length + 2)
    (F : ℕ → ℕ → Cw Γ σ K) (hI : HInv K w p (F 0)) :
    ∃ F', HR (progS M K) w S ⟨none, 0, F⟩
      ⟨if 2 ≤ aP (w.length + 2) p then none else some .init, 0, F'⟩ ∧ HInv K w (p + 1) (F' 0) := by
  obtain ⟨hlv, hc⟩ := hI
  have h := hr_pass (P := progS M K) (w := w) (S := S) (I := none) (j := 0) (F := F) rfl
    (by omega)
  obtain ⟨-, -, h3⟩ := half_scan w hK (F 0) p hlv (w.length + 2) le_rfl
  have hk : (if (sc1 (halfD K) ts1 (zN w) (F 0) (w.length + 2)).pv.isSome then none
      else some SI.init) = if 2 ≤ aP (w.length + 2) p then none else some .init := by
    rw [h3, hc]
    by_cases h2 : 2 ≤ aP (w.length + 2) p <;> simp [h2]
  rw [hk] at h
  refine ⟨_, h, ?_⟩
  simp only [Function.update_self]
  have ho := half_out w hK (F 0) p hlv
  refine ⟨fun i hi => by rw [mix_lt hi]; exact (ho i hi).2, ?_⟩
  rw [cnt_half (F 0) _ _ fun i hi => by rw [mix_lt hi]; exact (ho i hi).1, hc,
    aP_succ _ _ (by omega)]

/-- **The halving loop** ends after `⌈log₂(n+2)⌉ + 1` passes. -/
theorem half_loop (hK : 1 ≤ K) (hS : 1 ≤ nb w.length S) :
    ∀ r p, Nat.clog 2 (w.length + 2) - p = r → p ≤ Nat.clog 2 (w.length + 2) →
    ∀ F : ℕ → ℕ → Cw Γ σ K, HInv K w p (F 0) →
    ∃ F', Relation.ReflTransGen (HR (progS M K) w S) ⟨none, 0, F⟩ ⟨some .init, 0, F'⟩ ∧
      HInv K w (Nat.clog 2 (w.length + 2) + 1) (F' 0) := by
  have hcl := clog_lt (w.length + 2) (by omega)
  intro r
  induction r with
  | zero =>
    intro p hr hp F hI
    obtain rfl : p = Nat.clog 2 (w.length + 2) := by omega
    obtain ⟨F', h, hI'⟩ := half_step (M := M) hK hS hcl F hI
    have : ¬ 2 ≤ aP (w.length + 2) (Nat.clog 2 (w.length + 2)) := by
      have := (aP_le_one (w.length + 2) (Nat.clog 2 (w.length + 2)) (by omega)).2
        (Nat.le_pow_clog (by norm_num) _)
      omega
    simp only [this, ↓reduceIte] at h
    exact ⟨F', .single h, hI'⟩
  | succ r ih =>
    intro p hr _ F hI
    obtain ⟨F', h, hI'⟩ := half_step (M := M) hK hS (by omega) F hI
    have : 2 ≤ aP (w.length + 2) p := by
      have hn : ¬ (w.length + 2 ≤ 2 ^ p) := fun h' =>
        absurd (Nat.clog_le_of_le_pow h') (by omega)
      have := (aP_le_one (w.length + 2) p (by omega)).not.2 hn
      omega
    simp only [this, ↓reduceIte] at h
    obtain ⟨F'', h', hI''⟩ := ih (p + 1) (by omega) (by omega) F' hI'
    exact ⟨F'', .head h h', hI''⟩

end Loop

/-! ## Init, and Savitch's search inside `progS` -/

section Run

variable [Fintype Γ] [Fintype σ] {M : NTM α Γ σ} {K : ℕ} {w : List α} {S : ℕ}

/-- **`init`** of `progS`: as Savitch's, but the level stays. -/
theorem initS_eff (b : ℕ → Cw Γ σ K) :
    let b' := mix (o1 (initSD M K) ts1 (zN w) b) b (w.length + 2)
    (∀ i < w.length + 2, (b' i).A = enc (M.init w w.length) i) ∧ idx w (vM K w b') = 0 ∧
    (∀ i < w.length + 2, (b' i).rt = true ∧ (b' i).ph = false) ∧
    lvs K w b' = lvs K w b := by
  intro b'
  have hb : ∀ i < w.length + 2, b' i = (initSD M K ts1 (zN w i) (b i)).2 := fun i hi => by
    simp only [b', mix_lt hi, o1, sc1_const (δ := initSD M K) (fun _ _ _ => rfl)]
  refine ⟨fun i hi => ?_, idx_zero (M := M) fun i => ?_, fun i hi => ?_, ?_⟩
  · rw [hb i hi]
    simp only [initSD, enc, NTM.init, NTM.workInit, initG]
    have hl := zN_isLend w (show i ≤ w.length + 1 by omega)
    have hr := zN_isRend w (show i ≤ w.length + 1 by omega)
    rw [fn_val _ _ (by omega)]
    congr 1
    split_ifs <;> simp_all
  · simp only [vM]; rw [hb i i.isLt]; rfl
  · rw [hb i hi]; exact ⟨rfl, rfl⟩
  · exact Finset.sum_congr rfl fun i hi => by rw [hb i (Finset.mem_range.1 hi)]; rfl

/-- Savitch's program never returns to `init`. -/
theorem not_init (d d' : HS (Cw Γ σ K) SI) (h : HR (prog M K) w S d d') (_ : d.ins ≠ .init) :
    d'.ins ≠ .init := by
  have ht := hstep_targets h
  obtain ⟨I, j, F⟩ := d
  intro he
  rw [he] at ht
  cases I <;> simp [prog, Kind.targets, retK, ite_eq_iff] at ht

/-- Savitch's runs are runs of `progS`. -/
theorem lift_run {d e : HS (Cw Γ σ K) SI} (h : Relation.ReflTransGen (HR (prog M K) w S) d e)
    (hd : d.ins ≠ .init) :
    Relation.ReflTransGen (HR (progS M K) w S) (liftHS some d) (liftHS some e) :=
  rtg_map (fun I => I ≠ .init) (fun I hI => by cases I <;> first | rfl | exact absurd rfl hI)
    (fun d d' h hd => not_init d d' h hd) h hd

end Run

/-! ## Bounded runs and the search -/

section Search

variable [Fintype Γ] [Fintype σ] (M : NTM α Γ σ) (w : List α)

omit [Fintype Γ] [Fintype σ] in
/-- One step of the block graph is one step of `M`. -/
theorem ev_step {c : Config Γ σ w.length w.length} {v : V Γ σ w.length}
    (he : EV M w (toV (enc c)) v) : ∃ d, v = toV (enc d) ∧ M.Next w c d := by
  have he' : Ebl M w (enc c) (ofV v) :=
    (ebl_congr (a := ofV (toV (enc c))) (a' := enc c) (ofV_toV _) (fun _ _ => rfl)).1 he
  obtain ⟨d, d', hd, hd', hn⟩ := next_of_ebl he'
  obtain rfl := enc_inj hd
  refine ⟨d', ?_, hn⟩
  rw [← toV_ofV v]
  funext i
  exact hd' i i.isLt

omit [Fintype Γ] [Fintype σ] in
theorem next_ev {c d : Config Γ σ w.length w.length} (hn : M.Next w c d) :
    EV M w (toV (enc c)) (toV (enc d)) :=
  (ebl_congr (ofV_toV _) (ofV_toV _)).2 (ebl_of_next M w hn)

omit [Fintype Γ] [Fintype σ] in
/-- **Bounded reachability** in the block graph is bounded reachability of `M`. -/
theorem within_ev_iff (c0 : Config Γ σ w.length w.length) (k : ℕ) :
    ∀ t, Within (EV M w) k (toV (enc c0)) t ↔
      ∃ c, t = toV (enc c) ∧ Within (M.Next w) k c0 c := by
  induction k with
  | zero =>
    intro t
    simp only [within_zero]
    constructor
    · rintro rfl
      exact ⟨c0, rfl, rfl⟩
    · rintro ⟨c, rfl, rfl⟩
      rfl
  | succ k ih =>
    intro t
    rw [within_succ]
    constructor
    · rintro (h | ⟨m, hm, he⟩)
      · obtain ⟨c, rfl, hc⟩ := (ih t).1 h
        exact ⟨c, rfl, Or.inl hc⟩
      · obtain ⟨c, rfl, hc⟩ := (ih m).1 hm
        obtain ⟨d, rfl, hn⟩ := ev_step M w he
        exact ⟨d, rfl, Or.inr ⟨c, hc, hn⟩⟩
    · rintro ⟨c, rfl, hc | ⟨m, hm, hn⟩⟩
      · exact Or.inl ((ih _).2 ⟨c, rfl, hc⟩)
      · exact Or.inr ⟨toV (enc m), (ih _).2 ⟨m, rfl, hm⟩, next_ev M w hn⟩

/-- **Short runs:** every accepted input has an accepting run of length `≤ (n + 2)^c`. -/
def ShortRuns (c : ℕ) : Prop :=
  ∀ w : List α, M.AcceptsIn w w.length → ∃ e,
    Within (M.Next w) ((w.length + 2) ^ c) (M.init w w.length) e ∧ e.state ∈ M.accept

variable {M}

open Classical in
/-- With short runs, Savitch's search with `2^(L-1) ≥ (n+2)^c` finds exactly the accepted
inputs. -/
theorem search_short {c : ℕ} (hM : ShortRuns M c) (L : ℕ)
    (hL : (w.length + 2) ^ c ≤ 2 ^ (L - 1)) :
    (∃ t : V Γ σ w.length, (t 0).st ∈ M.accept ∧
      Savitch.savitch (EV M w) (L - 1) (toV (enc (M.init w w.length))) t = true) ↔
      M.AcceptsIn w w.length := by
  simp only [Savitch.savitch_iff]
  constructor
  · rintro ⟨t, ht, hw⟩
    obtain ⟨e, rfl, he⟩ := (within_ev_iff M w _ _ t).1 hw
    exact ⟨e, he.reflTransGen, by simpa [toV, enc] using ht⟩
  · intro h
    obtain ⟨e, he, ha⟩ := hM w h
    exact ⟨toV (enc e), by simpa [toV, enc] using ha,
      (within_ev_iff M w _ _ _).2 ⟨e, rfl, he.mono hL⟩⟩

end Search

/-! ## The theorem -/

section Final

variable [Fintype Γ] [Fintype σ] {M : NTM α Γ σ}

omit [Fintype Γ] [Fintype σ] in
theorem cnt_all {K : ℕ} (b : ℕ → Cw Γ σ K) (h : ∀ i, (b i).ph = false) (m : ℕ) :
    cnt b m = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [cnt, ih, h]

/-- The depth: `K · (⌈log₂(n+2)⌉ + 1)` with `K = c + 1`. -/
def depth (c n : ℕ) : ℕ := (c + 1) * (Nat.clog 2 (n + 2) + 1)

theorem pow_le_depth (c n : ℕ) : (n + 2) ^ c ≤ 2 ^ (depth c n - 1) := by
  have h1 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  calc (n + 2) ^ c ≤ (2 ^ Nat.clog 2 (n + 2)) ^ c := Nat.pow_le_pow_left h1 _
    _ = 2 ^ (Nat.clog 2 (n + 2) * c) := by rw [← pow_mul]
    _ ≤ 2 ^ (depth c n - 1) := by
      apply Nat.pow_le_pow_right (by norm_num)
      unfold depth
      have : Nat.clog 2 (n + 2) * c + Nat.clog 2 (n + 2) + c + 1 =
          (c + 1) * (Nat.clog 2 (n + 2) + 1) := by ring
      omega

open Classical in
/-- **The short-run program decides `M`'s language** with `depth + 1` blocks. -/
theorem progS_decides {c : ℕ} (hM : ShortRuns M c) :
    Decides (progS M (c + 1)) none (dfltW M (c + 1)) {some .acc}
      (fun n => depth c n + 1) {w | M.AcceptsIn w w.length} := by
  intro w hn S hb
  set K := c + 1 with hK
  set L := depth c w.length with hL
  have hK1 : 1 ≤ K := by omega
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hb' : depth c w.length + 1 ≤ nb w.length S := hb
  have hS : 1 ≤ nb w.length S := by omega
  have hcl := clog_lt (w.length + 2) (by omega)
  -- halving
  set F0 : ℕ → ℕ → Cw Γ σ K := fun _ _ => dfltW M K with hF0
  have hI0 : HInv K w 0 (F0 0) := by
    refine ⟨fun i _ => rfl, ?_⟩
    rw [cnt_all _ (fun _ => rfl)]
    simp [aP]
  obtain ⟨F1, hr1, hI1⟩ := half_loop (M := M) hK1 hS _ 0 rfl (Nat.zero_le _) F0 hI0
  -- init
  have h2 := hr_pass (P := progS M K) (w := w) (S := S) (I := some .init) (j := 0) (F := F1) rfl
    (by omega)
  obtain ⟨iA, iI, iRP, iL⟩ := initS_eff (M := M) (K := K) (w := w) (F1 0)
  set F2 := Function.update F1 0 (mix (o1 (initSD M K) ts1 (zN w) (F1 0)) (F1 0)
    (w.length + 2)) with hF2
  have hF2j : F2 0 = mix (o1 (initSD M K) ts1 (zN w) (F1 0)) (F1 0) (w.length + 2) :=
    Function.update_self _ _ _
  set a : V Γ σ w.length := toV (enc (M.init w w.length)) with ha
  have hA : vA K w (F2 0) = a := funext fun i => by
    simp only [vA, a, toV]; rw [hF2j]; exact iA i i.isLt
  have hlvs : lvs K w (F2 0) = L := by
    rw [hF2j, iL]
    simp only [lvs]
    rw [Finset.sum_congr rfl fun i hi => hI1.1 i (Finset.mem_range.1 hi), sum_shape,
      min_eq_left (by omega)]
    simp only [hL, hK, depth]
  -- Savitch's search
  obtain ⟨F', hr⟩ := root M K w S L hL1 (by omega) a _ F2 rfl hA hlvs
    (fun i hi => by rw [hF2j]; exact iRP i hi)
  rw [hF2j, iI] at hr
  simp only [Nat.zero_le, true_and] at hr
  set P := ∃ t : V Γ σ w.length, (t 0).st ∈ M.accept ∧
    Savitch.savitch (EV M w) (L - 1) a t = true with hP
  set z : HS (Cw Γ σ K) (Option SI) := ⟨some (if P then .acc else .rej), 0, F'⟩ with hz
  have hr' := lift_run hr (by simp)
  have hrun : Relation.ReflTransGen (HR (progS M K) w S) (d0 none (dfltW M K)) z :=
    hr1.trans (.head h2 hr')
  have hfun : ∀ x y y', HR (progS M K) w S x y → HR (progS M K) w S x y' → y = y' :=
    fun x y y' h h' => Option.some.inj (h.symm.trans h')
  have hzstop : progS M K z.ins = .stop := by
    by_cases hp : P <;> simp [z, hp, progS, prog, Kind.map]
  have hzs : ∀ y, ¬ HR (progS M K) w S z y := fun y h => by
    have := hstep_targets h
    rw [hzstop] at this
    exact this
  have hend := det_to_end hfun hrun hzs
  have hdz : ∀ d, Relation.ReflTransGen (HR (progS M K) w S) (d0 none (dfltW M K)) d →
      hstep (progS M K) w S d = none → d = z := fun d hd hnone =>
    det_stuck_eq (hend d hd) fun y h => by simp [HR, hnone] at h
  have hsearch := search_short w hM L (pow_le_depth c w.length)
  refine ⟨⟨?_, fun hp => ⟨z, hrun, ?_⟩⟩, fun d hd hnone => by rw [hdz d hd hnone]; exact hzstop⟩
  · rintro ⟨d, hd, hdi⟩
    rw [Set.mem_singleton_iff] at hdi
    have hstop : hstep (progS M K) w S d = none := by
      rcases hh : hstep (progS M K) w S d with _ | d'
      · rfl
      · have := hstep_targets (show HR (progS M K) w S d d' from hh)
        rw [hdi] at this
        simp [progS, prog, Kind.map, Kind.targets] at this
    have := hdz d hd hstop
    rw [this] at hdi
    by_cases hp : P
    · exact hsearch.1 hp
    · simp [z, hp] at hdi
  · have : P := hsearch.2 hp
    simp [z, this]

end Final

/-- **Short runs need only `O(n log n)` deterministic space.** If every accepted input of the
linear-space machine `M` has an accepting run of length `≤ (n + 2)^c`, then `M`'s language is
in `DSPACE((depth + 1)(n + 2))`, where `depth = (c + 1)(⌈log₂(n+2)⌉ + 1)`. -/
theorem short_dspace [Finite Γ] [Finite σ] {M : NTM α Γ σ} {c : ℕ}
    (hM : ShortRuns M c) :
    M.lang (fun n => n) ∈ DSPACE α (fun n => (depth c n + 1) * (n + 2)) :=
  have := Fintype.ofFinite Γ
  have := Fintype.ofFinite σ
  dspace_of_decides (progS_decides hM) (fun _ _ => by omega) (fun _ _ => le_rfl)


end Automata.Space.SavitchTM
