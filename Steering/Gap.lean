module

public import Steering.Defs

/-!
# Paths in gap coordinates

The gap of a learner action is the distance of its cumulative payoff from the best one. Paths
become sequences of steps in gap coordinates, with a nonnegative amount of each optimizer action.
-/

@[expose] public section

noncomputable section

open scoped PNat

namespace Steering

variable {m N : ℕ+} {G : Game m N}

/-- The gaps at a state: the best cumulative payoff minus the others. -/
def gap (P : State N) : State N :=
  fun i ↦ Finset.univ.sup' Finset.univ_nonempty P - P i

theorem sup_eq {P : State N} {j : Fin N} (h : P ∈ S j) :
    Finset.univ.sup' Finset.univ_nonempty P = P j :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ h i) (Finset.le_sup' P (Finset.mem_univ j))

theorem gap_eq {P : State N} {j : Fin N} (h : P ∈ S j) (i : Fin N) : gap P i = P j - P i := by
  rw [gap, sup_eq h]

theorem gap_nonneg (P : State N) (i : Fin N) : 0 ≤ gap P i :=
  sub_nonneg.2 (Finset.le_sup' P (Finset.mem_univ i))

theorem mem_S_iff {P : State N} {j : Fin N} : P ∈ S j ↔ gap P j = 0 := by
  constructor
  · intro h
    rw [gap_eq h, sub_self]
  · intro h i
    rw [← sub_eq_zero.1 h]
    exact Finset.le_sup' P (Finset.mem_univ i)

theorem exists_mem_S (P : State N) : ∃ j, P ∈ S j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty P
  exact ⟨j, mem_S_iff.2 (by rw [gap, hj, sub_self])⟩

@[simp] theorem gap_zero : gap (0 : State N) = 0 := by
  ext i
  rw [gap_eq (j := i) (fun _ ↦ le_rfl)]
  simp

theorem gap_smul {r : ℝ} (hr : 0 ≤ r) (P : State N) : gap (r • P) = r • gap P := by
  obtain ⟨j, hj⟩ := exists_mem_S P
  have : r • P ∈ S j := fun i ↦ mul_le_mul_of_nonneg_left (hj i) hr
  ext i
  rw [gap_eq this, Pi.smul_apply (r) (gap P), gap_eq hj]
  simp [mul_sub]

/-- The gaps after playing each action `a` for time `s a` in region `j`. -/
def move (G : Game m N) (x : State N) (s : Fin m → ℝ) (j : Fin N) : State N :=
  fun i ↦ x i + ∑ a, s a * (G.uL a j - G.uL a i)

/-- `Reach G x n y T R`: some path of `n` steps leads from the gaps `x` to the gaps `y`, with
total duration `T` and total payoff `R`. -/
inductive Reach (G : Game m N) (x : State N) : ℕ → State N → ℝ → ℝ → Prop
  | nil : Reach G x 0 x 0 0
  | snoc {n : ℕ} {y : State N} {T R : ℝ} (h : Reach G x n y T R) (s : Fin m → ℝ)
      (hs : ∀ a, 0 ≤ s a) (j : Fin N) (hj : y j = 0) (hy : ∀ i, 0 ≤ move G y s j i) :
      Reach G x (n + 1) (move G y s j) (T + ∑ a, s a) (R + ∑ a, s a * G.uO a j)

theorem move_self (x : State N) (s : Fin m → ℝ) (j : Fin N) : move G x s j j = x j := by
  simp [move]

theorem gap_add {P : State N} {s : Fin m → ℝ} {j : Fin N} (h : P ∈ S j)
    (h' : (fun i ↦ P i + ∑ a, s a * G.uL a i) ∈ S j) :
    gap (fun i ↦ P i + ∑ a, s a * G.uL a i) = move G (gap P) s j := by
  ext i
  rw [gap_eq h', move, gap_eq h]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem Reach.scale {x y : State N} {n : ℕ} {T R : ℝ} (h : Reach G x n y T R) {r : ℝ}
    (hr : 0 ≤ r) : Reach G (r • x) n (r • y) (r * T) (r * R) := by
  induction h with
  | nil => simpa using Reach.nil
  | @snoc n y T R h s hs j hj hy ih =>
    have e : move G (r • y) (fun a ↦ r * s a) j = r • move G y s j := by
      ext i
      simp [move, mul_add, Finset.mul_sum, mul_assoc]
    have := ih.snoc (fun a ↦ r * s a) (fun a ↦ mul_nonneg hr (hs a)) j (by simp [hj])
      (fun i ↦ by rw [e]; exact mul_nonneg hr (hy i))
    rw [e] at this
    convert this using 1 <;> simp [mul_add, Finset.mul_sum, mul_assoc]

theorem Reach.time_nonneg {x y : State N} {n : ℕ} {T R : ℝ} (h : Reach G x n y T R) : 0 ≤ T := by
  induction h with
  | nil => exact le_rfl
  | snoc _ s hs _ _ _ ih => exact add_nonneg ih (Finset.sum_nonneg fun a _ ↦ hs a)

theorem Reach.nonneg {x y : State N} {n : ℕ} {T R : ℝ} (h : Reach G x n y T R)
    (hx : ∀ i, 0 ≤ x i) (i : Fin N) : 0 ≤ y i := by
  cases h with
  | nil => exact hx i
  | snoc _ _ _ _ _ hy => exact hy i

/-- The steps of a path, read in gap coordinates. -/
theorem reach_of_steps {P : State N} (k : ℕ) (state : Fin (k + 1) → State N) (h0 : state 0 = P)
    (step : (i : Fin k) → Step G (state i.castSucc) (state i.succ)) :
    Reach G (gap P) k (gap (state (Fin.last k))) (∑ i, (step i).t)
      (∑ i, (step i).t * mixed G.uO (step i).α (step i).j) := by
  induction k with
  | zero =>
    have : state (Fin.last 0) = P := h0
    rw [this]
    simpa using Reach.nil (G := G) (x := gap P)
  | succ k ih =>
    have hk := ih (fun i ↦ state i.castSucc) h0 (fun i ↦ step i.castSucc)
    let σ := step (Fin.last k)
    have hQ : state (Fin.last k).succ =
        fun i ↦ state (Fin.last k).castSucc i + ∑ a, (σ.t * σ.α.weights a) * G.uL a i := by
      refine σ.move.trans ?_
      ext i
      simp [mixed, Finset.mul_sum, mul_assoc]
    have hend : (fun i ↦ state (Fin.last k).castSucc i +
        ∑ a, (σ.t * σ.α.weights a) * G.uL a i) ∈ S σ.j := by
      rw [← hQ]
      exact σ.end_mem
    have hg := gap_add σ.start_mem hend
    have := hk.snoc (fun a ↦ σ.t * σ.α.weights a)
      (fun a ↦ mul_nonneg σ.nonneg (σ.α.nonneg a)) σ.j (mem_S_iff.1 σ.start_mem)
      (fun i ↦ by rw [← hg]; exact gap_nonneg _ i)
    rw [← hg, ← hQ] at this
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have e1 : ∑ a, σ.t * σ.α.weights a = σ.t := by
      rw [← Finset.mul_sum, Convexity.StdSimplex.total_of_fintype, mul_one]
    have e2 : ∑ a, σ.t * σ.α.weights a * G.uO a σ.j = σ.t * mixed G.uO σ.α σ.j := by
      simp [mixed, Finset.mul_sum, mul_assoc]
    rw [e1, e2] at this
    exact this

theorem Path.reach {P : State N} (p : Path G P) :
    Reach G (gap P) p.k (gap (p.state (Fin.last p.k))) 1 p.payoff := by
  have := reach_of_steps p.k p.state p.start p.step
  rwa [p.duration] at this

/-- Some mixed action has the given nonnegative amounts, up to their sum. -/
theorem exists_mixed (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) :
    ∃ α : Mixed m, ∀ a, (∑ b, s b) * α.weights a = s a := by
  rcases (Finset.sum_nonneg fun a _ ↦ hs a : 0 ≤ ∑ b, s b).eq_or_lt with h | h
  · refine ⟨.single 0, fun a ↦ ?_⟩
    rw [← h, zero_mul, (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hs a).1 h.symm a
      (Finset.mem_univ a)]
  · refine ⟨⟨Finsupp.equivFunOnFinite.symm fun a ↦ s a / ∑ b, s b, fun a ↦ ?_, ?_⟩, fun a ↦ ?_⟩
    · exact div_nonneg (hs a) h.le
    · rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [← Finset.sum_div, div_self h.ne']
    · simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      field_simp

/-- Every sequence of steps in gap coordinates comes from a sequence of steps of states. -/
theorem Reach.exists_steps {P : State N} {n : ℕ} {y : State N} {T R : ℝ}
    (h : Reach G (gap P) n y T R) :
    ∃ state : Fin (n + 1) → State N, state 0 = P ∧ gap (state (Fin.last n)) = y ∧
      ∃ step : (i : Fin n) → Step G (state i.castSucc) (state i.succ),
        ∑ i, (step i).t = T ∧
        ∑ i, (step i).t * mixed G.uO (step i).α (step i).j = R := by
  induction h with
  | nil => exact ⟨fun _ ↦ P, rfl, rfl, fun i ↦ i.elim0, by simp, by simp⟩
  | @snoc n y T R h s hs j hj hy ih =>
    obtain ⟨state, h0, hy', step, hT, hR⟩ := ih
    obtain ⟨α, hα⟩ := exists_mixed s hs
    subst hy'
    have hS := mem_S_iff.2 hj
    have hend : (fun i ↦ state (Fin.last n) i + ∑ a, s a * G.uL a i) ∈ S j := by
      intro i
      have := hy i
      rw [move, gap_eq hS] at this
      simp only [mul_sub, Finset.sum_sub_distrib] at this
      dsimp only
      linarith
    let Q : State N := fun i ↦ state (Fin.last n) i + ∑ a, s a * G.uL a i
    let σ : Step G (state (Fin.last n)) Q :=
      { α := α
        t := ∑ a, s a
        nonneg := Finset.sum_nonneg fun a _ ↦ hs a
        j := j
        move := by
          ext i
          simp only [Q, mixed, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum (s := Finset.univ) (a := ∑ a, s a), ← mul_assoc, hα]
        start_mem := hS
        end_mem := hend }
    let state' : Fin (n + 1 + 1) → State N := Fin.snoc state Q
    have hc : ∀ i : Fin (n + 1), state' i.castSucc = state i := fun i ↦ Fin.snoc_castSucc ..
    have hl : state' (Fin.last (n + 1)) = Q := Fin.snoc_last ..
    let step' : (i : Fin (n + 1)) → Step G (state' i.castSucc) (state' i.succ) :=
      Fin.lastCases
        (cast (by rw [hc, Fin.succ_last, hl]) σ)
        (fun i ↦ cast (by rw [hc, Fin.succ_castSucc, hc]) (step i))
    have hcast : ∀ {A B A' B' : State N} (τ : Step G A B) (hA : A = A') (hB : B = B')
        (e : Step G A B = Step G A' B'), (cast e τ).t = τ.t ∧ (cast e τ).α = τ.α ∧
          (cast e τ).j = τ.j := by
      intro A B A' B' τ hA hB e
      subst hA hB
      exact ⟨rfl, rfl, rfl⟩
    have h1 := hcast σ (A' := state' (Fin.last n).castSucc) (B' := state' (Fin.last n).succ)
      (hc (Fin.last n)).symm (by rw [Fin.succ_last, hl]) (by rw [hc, Fin.succ_last, hl])
    have h2 := fun i : Fin n ↦ hcast (step i) (A' := state' i.castSucc.castSucc)
      (B' := state' i.castSucc.succ) (hc i.castSucc).symm
      (by rw [Fin.succ_castSucc, hc]) (by rw [hc, Fin.succ_castSucc, hc])
    refine ⟨state', ?_, ?_, step', ?_, ?_⟩
    · rw [← Fin.castSucc_zero, hc, h0]
    · rw [hl]
      exact gap_add hS hend
    · rw [Fin.sum_univ_castSucc]
      simp only [step', Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [h1.1]
      simp only [(h2 _).1, hT, σ]
    · rw [Fin.sum_univ_castSucc]
      simp only [step', Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [h1.1, h1.2.1, h1.2.2]
      simp only [(h2 _).1, (h2 _).2.1, (h2 _).2.2, hR, σ]
      simp only [mixed, Finset.mul_sum (s := Finset.univ) (a := ∑ a, s a), ← mul_assoc, hα]

/-- A sequence of steps of positive duration, scaled to duration one, is a strategy. -/
theorem Reach.exists_strategy {n : ℕ} {y : State N} {T R : ℝ} (h : Reach G 0 n y T R)
    (hT : 0 < T) : ∃ p : Strategy G, p.k = n ∧ p.payoff = R / T := by
  have := h.scale (r := T⁻¹) (by positivity)
  rw [smul_zero, ← gap_zero] at this
  obtain ⟨state, h0, -, step, ht, hR⟩ := this.exists_steps
  exact ⟨⟨n, state, h0, step, by rw [ht, inv_mul_cancel₀ hT.ne']⟩, rfl,
    by rw [Path.payoff, hR, inv_mul_eq_div]⟩

/-! ## The value -/

theorem exists_bound (G : Game m N) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a j, |G.uO a j| ≤ B := by
  refine ⟨∑ a, ∑ j, |G.uO a j|, by positivity, fun a j ↦ ?_⟩
  refine (Finset.single_le_sum (f := fun j ↦ |G.uO a j|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun a ↦ ∑ j, |G.uO a j|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)

theorem Reach.reward_le {x y : State N} {n : ℕ} {T R B : ℝ} (h : Reach G x n y T R)
    (hB : ∀ a j, |G.uO a j| ≤ B) : R ≤ B * T := by
  induction h with
  | nil => simp
  | snoc _ s hs j _ _ ih =>
    rw [mul_add, Finset.mul_sum]
    refine add_le_add ih (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB a j)) (hs a)

theorem bddAbove_payoff (G : Game m N) :
    BddAbove (Set.range (fun p : Strategy G ↦ Path.payoff p)) := by
  obtain ⟨B, -, hB⟩ := exists_bound G
  refine ⟨B, ?_⟩
  rintro _ ⟨p, rfl⟩
  simpa using p.reach.reward_le hB

theorem le_Ustar {n : ℕ} {y : State N} {T R : ℝ} (h : Reach G 0 n y T R) (hT : 0 < T) :
    R / T ≤ Ustar G := by
  obtain ⟨p, -, hp⟩ := h.exists_strategy hT
  rw [← hp]
  exact le_csSup (bddAbove_payoff G) ⟨p, rfl⟩

/-- One pure action, played from the origin in the region of a best response. -/
theorem exists_strategy (G : Game m N) : Nonempty (Strategy G) := by
  obtain ⟨j, hj⟩ := exists_mem_S (G.uL 0)
  have := (Reach.nil (G := G) (x := 0)).snoc (fun a ↦ if a = 0 then 1 else 0)
    (fun a ↦ by split_ifs <;> simp) j rfl (fun i ↦ by simpa [move] using hj i)
  obtain ⟨p, -⟩ := this.exists_strategy (by simp)
  exact ⟨p⟩

theorem Ustar_le {u : ℝ} (h : ∀ n y R, Reach G 0 n y 1 R → R ≤ u) : Ustar G ≤ u := by
  obtain ⟨p⟩ := exists_strategy G
  refine csSup_le ⟨_, p, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  have := p.reach
  rw [gap_zero] at this
  exact h _ _ _ this

end Steering
