/-
Copyright (c) 2026 Mateus Felipe da Silveira Vieira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateus Felipe da Silveira Vieira
-/
import AutomatasProof.LBA.Reach

/-!
# Acceptance as reachability between two fixed configurations

To reduce acceptance to the reachability problem `ReachL` (`AutomatasProof/LBA/Reach.lean`),
an NLBA `N` is put into a **normal form** `norm N` whose accepting runs all end in one
configuration that depends only on the tape length:

* every cell carries a **tag** `L`, `M` or `R` (left end, inside, right end), never changed;
* `norm N` starts in state `s0` on cell `1`, steps left onto cell `0` and becomes `N`;
* once `N` is in an accepting state, `norm N` may walk to the left end (`goL`), sweep right
  writing `N.lmark` on every inside cell (`er`), restore `N.rmark` on the right end, walk back
  (`back`) and stop on cell `1` in state `fin`.

So for nonempty `x`, `N` accepts `x` iff the configuration `(s0, 1, ⊢ x ⊣)` reaches the
configuration `(fin, 1, ⊢ ⊢…⊢ ⊣)` (`mem_reach_iff`). Both are described by a word that is a
**letter-by-letter image** of `x`, `x.map (fx N)`: every letter carries both marks, and the
head of a track is its first marked cell.
-/

namespace Automata.LBA.Reach.Norm

open Relation

variable {α Γ σ : Type}

/-- The position tag of a cell. -/
inductive Tg
  | L
  | M
  | R
  deriving DecidableEq, Fintype

/-- The states of `norm N`. -/
inductive NS (σ : Type)
  /-- the start, on cell `1` -/
  | s0
  /-- run `N` in state `q` -/
  | sim (q : σ)
  /-- walk to the left end -/
  | goL
  /-- sweep right, erasing -/
  | er
  /-- walk back to the left end -/
  | back
  /-- done, on cell `1` -/
  | fin
  deriving Fintype

/-- The tag of cell `j`. -/
def tagOf {n : ℕ} (j : Fin (n + 2)) : Tg :=
  if (j : ℕ) = 0 then .L else if (j : ℕ) = n + 1 then .R else .M

/-- The moves of `norm N`. Every move writes the tag it read. -/
def nstep (N : NLBA α Γ σ) : NS σ → Γ × Tg → Set (NS σ × (Γ × Tg) × Dir)
  | .s0, c => {(.sim N.start, c, .left)}
  | .sim q, c => {y | (∃ q' g' d, (q', g', d) ∈ N.step q c.1 ∧ y = (.sim q', (g', c.2), d)) ∨
      (q ∈ N.accept ∧ y = (.goL, c, .stay))}
  | .goL, c => {y | (c.2 = .L ∧ y = (.er, (N.lmark, c.2), .right)) ∨
      (c.2 ≠ .L ∧ y = (.goL, c, .left))}
  | .er, c => {y | (c.2 = .R ∧ y = (.back, (N.rmark, c.2), .left)) ∨
      (c.2 ≠ .R ∧ y = (.er, (N.lmark, c.2), .right))}
  | .back, c => {y | (c.2 = .L ∧ y = (.fin, c, .right)) ∨ (c.2 ≠ .L ∧ y = (.back, c, .left))}
  | .fin, _ => ∅

/-- **The normal form of `N`.** -/
def norm (N : NLBA α Γ σ) : NLBA α (Γ × Tg) (NS σ) where
  embed a := (N.embed a, .M)
  lmark := (N.lmark, .L)
  rmark := (N.rmark, .R)
  step := nstep N
  start := .s0
  accept := {.fin}

/-- A tape of `N`, tagged. -/
def tl {n : ℕ} (t : Fin (n + 2) → Γ) : Fin (n + 2) → Γ × Tg := fun j => (t j, tagOf j)

variable (N : NLBA α Γ σ) {n : ℕ}

theorem tl_update (t : Fin (n + 2) → Γ) (h : Fin (n + 2)) (g : Γ) :
    Function.update (tl t) h (g, tagOf h) = tl (Function.update t h g) := by
  funext j
  by_cases hj : j = h
  · subst hj
    simp [tl]
  · simp [tl, Function.update_of_ne hj]

theorem tl_self (t : Fin (n + 2) → Γ) (h : Fin (n + 2)) :
    Function.update (tl t) h (tl t h) = tl t :=
  Function.update_eq_self _ _

theorem tag_L (j : Fin (n + 2)) : tagOf j = .L ↔ (j : ℕ) = 0 := by
  unfold tagOf
  split_ifs <;> simp_all

theorem tag0 (h : 0 < n + 2) : tagOf (⟨0, h⟩ : Fin (n + 2)) = .L := rfl

theorem tagLast (h : n + 1 < n + 2) : tagOf (⟨n + 1, h⟩ : Fin (n + 2)) = .R := by
  simp [tagOf]

theorem tag_R (j : Fin (n + 2)) : tagOf j = .R ↔ (j : ℕ) = n + 1 := by
  have := j.isLt
  unfold tagOf
  split_ifs <;> simp_all

/-- `N` accepts from the start configuration on tape `T₀`. -/
def Acc (T₀ : Fin (n + 2) → Γ) : Prop :=
  ∃ c, ReflTransGen N.Next (N.start, 0, T₀) c ∧ c.1 ∈ N.accept

/-! ## Soundness -/

/-- What every configuration reachable from `(s0, 1, tl T₀)` satisfies. -/
def Inv (T₀ : Fin (n + 2) → Γ) (c : Config (Γ × Tg) (NS σ) n) : Prop :=
  ∃ t, c.2.2 = tl t ∧ match c.1 with
  | .s0 => t = T₀ ∧ (c.2.1 : ℕ) = 1
  | .sim q => ReflTransGen N.Next (N.start, 0, T₀) (q, c.2.1, t)
  | _ => Acc N T₀

theorem inv_step {T₀ : Fin (n + 2) → Γ} {c c' : Config (Γ × Tg) (NS σ) n}
    (hc : Inv N T₀ c) (hn : (norm N).Next c c') : Inv N T₀ c' := by
  obtain ⟨s, h, T⟩ := c
  obtain ⟨t, hT, hI⟩ := hc
  simp only at hT
  subst hT
  obtain ⟨s', g', d, hm, rfl⟩ := hn
  change (s', g', d) ∈ nstep N s (t h, tagOf h) at hm
  cases s with
  | s0 =>
    dsimp only at hI
    obtain ⟨rfl, h1⟩ := hI
    simp only [nstep, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    refine ⟨t, tl_self t h, ?_⟩
    dsimp only
    have : (move h .left : Fin (n + 2)) = 0 := Fin.ext (by
      change (h : ℕ) - 1 = 0
      omega)
    rw [this]
  | sim q =>
    dsimp only at hI
    dsimp only [nstep, Set.mem_ofPred_eq] at hm
    rcases hm with ⟨q', g, d, hs, he⟩ | ⟨hq, he⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨Function.update t h g, tl_update t h g, hI.tail ⟨q', g, d, hs, rfl⟩⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨t, tl_self t h, _, hI, hq⟩
  | goL =>
    dsimp only at hI
    dsimp only [nstep, Set.mem_ofPred_eq] at hm
    rcases hm with ⟨-, he⟩ | ⟨-, he⟩ <;> simp only [Prod.mk.injEq] at he <;>
      obtain ⟨rfl, rfl, rfl⟩ := he
    · exact ⟨_, tl_update t h _, hI⟩
    · exact ⟨t, tl_self t h, hI⟩
  | er =>
    dsimp only at hI
    dsimp only [nstep, Set.mem_ofPred_eq] at hm
    rcases hm with ⟨-, he⟩ | ⟨-, he⟩ <;> simp only [Prod.mk.injEq] at he <;>
      obtain ⟨rfl, rfl, rfl⟩ := he
    · exact ⟨_, tl_update t h _, hI⟩
    · exact ⟨_, tl_update t h _, hI⟩
  | back =>
    dsimp only at hI
    dsimp only [nstep, Set.mem_ofPred_eq] at hm
    rcases hm with ⟨-, he⟩ | ⟨-, he⟩ <;> simp only [Prod.mk.injEq] at he <;>
      obtain ⟨rfl, rfl, rfl⟩ := he
    · exact ⟨t, tl_self t h, hI⟩
    · exact ⟨t, tl_self t h, hI⟩
  | fin => simp [nstep] at hm

/-- **Soundness:** reaching `fin` from the start means `N` accepts. -/
theorem sound {T₀ : Fin (n + 2) → Γ} {h : Fin (n + 2)} (h1 : (h : ℕ) = 1)
    {c : Config (Γ × Tg) (NS σ) n} (hr : ReflTransGen (norm N).Next (.s0, h, tl T₀) c)
    (hc : c.1 = .fin) : Acc N T₀ := by
  have hI : Inv N T₀ c := by
    clear hc
    induction hr with
    | refl => exact ⟨T₀, rfl, rfl, h1⟩
    | tail _ hn ih => exact inv_step N ih hn
  obtain ⟨s, h, T⟩ := c
  simp only at hc
  subst hc
  obtain ⟨t, -, hI⟩ := hI
  exact hI

/-! ## Completeness -/

variable {N}

theorem nx' {s s' : NS σ} {h h' : Fin (n + 2)} {t : Fin (n + 2) → Γ} {d : Dir}
    (hm : (s', tl t h, d) ∈ nstep N s (tl t h)) (hh : (move h d : ℕ) = h') :
    (norm N).Next (s, h, tl t) (s', h', tl t) := by
  have : (norm N).Next (s, h, tl t) (s', move h d, Function.update (tl t) h (tl t h)) :=
    ⟨s', _, d, hm, rfl⟩
  rw [tl_self, Fin.ext hh] at this
  exact this

theorem walkL {s : NS σ} {t : Fin (n + 2) → Γ} {a b : ℕ} (hab : a ≤ b) (hb : b < n + 2)
    (hs : ∀ j : Fin (n + 2), a < (j : ℕ) → (j : ℕ) ≤ b →
      (s, tl t j, Dir.left) ∈ nstep N s (tl t j)) :
    ReflTransGen (norm N).Next (s, ⟨b, hb⟩, tl t) (s, ⟨a, by omega⟩, tl t) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact .refl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact .refl
    · refine (ReflTransGen.single (nx' (hs ⟨b + 1, hb⟩ (by simp only; omega) le_rfl) ?_)).trans
        (ih (by omega) (by omega) fun j h1 h2 => hs j h1 (by omega))
      rfl

theorem move_right_eq {h : Fin (n + 2)} (hh : (h : ℕ) + 1 < n + 2) :
    (move h .right : ℕ) = h + 1 := by
  simp only [move, hh, ↓reduceDIte]

theorem lift {c c' : Config Γ σ n} (h : N.Next c c') :
    (norm N).Next (.sim c.1, c.2.1, tl c.2.2) (.sim c'.1, c'.2.1, tl c'.2.2) := by
  obtain ⟨q', g', d, hs, rfl⟩ := h
  have : (norm N).Next (.sim c.1, c.2.1, tl c.2.2)
      (.sim q', move c.2.1 d, Function.update (tl c.2.2) c.2.1 (g', tagOf c.2.1)) :=
    ⟨_, _, d, Or.inl ⟨q', g', d, hs, rfl⟩, rfl⟩
  rwa [tl_update] at this

theorem lift_star {c c' : Config Γ σ n} (h : ReflTransGen N.Next c c') :
    ReflTransGen (norm N).Next (.sim c.1, c.2.1, tl c.2.2) (.sim c'.1, c'.2.1, tl c'.2.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hn ih => exact ih.tail (lift hn)

/-- The tape after erasing the cells `1, …, k - 1`. -/
def ers (N : NLBA α Γ σ) (t : Fin (n + 2) → Γ) (k : ℕ) : Fin (n + 2) → Γ := fun j =>
  if 1 ≤ (j : ℕ) ∧ (j : ℕ) < k then N.lmark else t j

theorem erase (t : Fin (n + 2) → Γ) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n + 1) :
    ReflTransGen (norm N).Next (.er, ⟨1, by omega⟩, tl t) (.er, ⟨k, by omega⟩, tl (ers N t k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk1 with h | h
    · obtain rfl : k = 0 := by omega
      have : ers N t 1 = t := funext fun j => by
        simp only [ers, show ¬(1 ≤ (j : ℕ) ∧ (j : ℕ) < 1) by omega, ↓reduceIte]
      rw [this]
    · refine (ih (by omega) (by omega)).tail ?_
      have hR : tagOf (⟨k, by omega⟩ : Fin (n + 2)) ≠ .R := by
        rw [Ne, tag_R]
        simp only
        omega
      have hn : (norm N).Next (.er, ⟨k, by omega⟩, tl (ers N t k))
          (.er, move ⟨k, by omega⟩ .right,
            Function.update (tl (ers N t k)) ⟨k, by omega⟩
              (N.lmark, tagOf (⟨k, by omega⟩ : Fin (n + 2)))) :=
        ⟨_, _, _, Or.inr ⟨hR, rfl⟩, rfl⟩
      have e1 : Function.update (ers N t k) ⟨k, by omega⟩ N.lmark = ers N t (k + 1) := by
        funext j
        rcases j with ⟨j, hj⟩
        by_cases hjk : j = k
        · subst hjk
          simp [ers, show 1 ≤ j by omega]
        · rw [Function.update_of_ne (fun e => hjk (Fin.mk.inj_iff.mp e))]
          simp only [ers]
          split_ifs <;> first | rfl | omega
      have hm : move (⟨k, by omega⟩ : Fin (n + 2)) .right = ⟨k + 1, by omega⟩ :=
        Fin.ext (move_right_eq (by simp only; omega))
      rw [tl_update, e1, hm] at hn
      exact hn

/-- The final tape: `N.lmark` everywhere except `N.rmark` on the right end. -/
def fTape (N : NLBA α Γ σ) (n : ℕ) : Fin (n + 2) → Γ := fun j =>
  if (j : ℕ) = n + 1 then N.rmark else N.lmark

/-- **Completeness:** if `N` accepts, the final configuration is reached. -/
theorem complete {T₀ : Fin (n + 2) → Γ} (hn : 1 ≤ n) (ha : Acc N T₀) :
    ReflTransGen (norm N).Next (.s0, ⟨1, by omega⟩, tl T₀)
      (.fin, ⟨1, by omega⟩, tl (fTape N n)) := by
  obtain ⟨⟨q, h, t⟩, hr, hq⟩ := ha
  -- become `N`
  refine (ReflTransGen.single (nx' (s' := .sim N.start) (h' := 0) (d := .left)
    (Set.mem_singleton _) rfl)).trans ?_
  refine (lift_star hr).trans ?_
  -- accept: walk to the left end
  refine (ReflTransGen.single (nx' (s := .sim q) (s' := .goL) (h := h) (d := .stay) (t := t)
    (Or.inr ⟨hq, rfl⟩) rfl)).trans ?_
  refine (walkL (s := .goL) (t := t) (a := 0) (b := h) (by omega) h.isLt
    fun j hj1 _ => Or.inr ⟨?_, rfl⟩).trans ?_
  · change tagOf j ≠ .L
    rw [Ne, tag_L]
    omega
  -- erase
  have h0 : (norm N).Next (.goL, ⟨0, by omega⟩, tl t)
      (.er, move ⟨0, by omega⟩ .right,
        Function.update (tl t) ⟨0, by omega⟩ (N.lmark, tagOf (⟨0, by omega⟩ : Fin (n + 2)))) :=
    ⟨_, _, _, Or.inl ⟨tag0 (n := n) (by omega), rfl⟩, rfl⟩
  have hm : move (⟨0, by omega⟩ : Fin (n + 2)) .right = ⟨1, by omega⟩ :=
    Fin.ext (move_right_eq (by simp only; omega))
  rw [tl_update, hm] at h0
  refine (ReflTransGen.single h0).trans ((erase _ (n + 1) (by omega) le_rfl).trans ?_)
  -- restore the right end and walk back
  have hR : (norm N).Next (.er, ⟨n + 1, by omega⟩, tl (ers N (Function.update t 0 N.lmark) (n + 1)))
      (.back, move ⟨n + 1, by omega⟩ .left,
        Function.update (tl (ers N (Function.update t 0 N.lmark) (n + 1))) ⟨n + 1, by omega⟩
          (N.rmark, tagOf (⟨n + 1, by omega⟩ : Fin (n + 2)))) :=
    ⟨_, _, _, Or.inl ⟨tagLast (n := n) (by omega), rfl⟩, rfl⟩
  rw [tl_update] at hR
  have ef : Function.update (ers N (Function.update t 0 N.lmark) (n + 1)) ⟨n + 1, by omega⟩ N.rmark
      = fTape N n := by
    funext j
    rcases j with ⟨j, hj⟩
    by_cases hjn : j = n + 1
    · subst hjn
      simp [fTape]
    · rw [Function.update_of_ne (fun e => hjn (Fin.mk.inj_iff.mp e))]
      simp only [ers, fTape, hjn, ↓reduceIte]
      split_ifs with h1
      · rfl
      · obtain rfl : j = 0 := by omega
        simp
  rw [ef] at hR
  refine (ReflTransGen.single hR).trans ?_
  refine (walkL (s := .back) (t := fTape N n) (a := 0) (b := n) (by omega) (by omega)
    fun j hj1 _ => Or.inr ⟨?_, rfl⟩).trans ?_
  · change tagOf j ≠ .L
    rw [Ne, tag_L]
    omega
  exact ReflTransGen.single (nx' (s := .back) (s' := .fin) (h := ⟨0, by omega⟩) (d := .right)
    (Or.inl ⟨tag0 (n := n) (by omega), rfl⟩) (move_right_eq (by simp only; omega)))

end Automata.LBA.Reach.Norm
