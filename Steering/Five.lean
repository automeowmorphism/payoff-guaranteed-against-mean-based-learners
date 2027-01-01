module

public import Steering.FiveDefs
public import Steering.Assumptions
public import Steering.Gap

/-!
# A game whose optimal value is not reached in a bounded number of steps
-/

@[expose] public section

noncomputable section

open scoped PNat

namespace Steering.Five

/-- The gap vectors, written out. -/
def table : Fin 13 → Fin 5 → ℚ :=
  ![![1, 0, 0, 0, 0], ![-1, 1 / 2, 1, 0, 0], ![1 / 2, -1, 1, 0, 0],
    ![1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, -1, 0, 0, 0],
    ![0, 0, 1, 0, 0], ![0, 0, -1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 1], ![0, 0, 0, 0, -1]]

/-- The matrix `gaps`, with plain natural numbers as dimensions. -/
def gapsNat : Fin 13 → Fin 5 → ℚ :=
  let e (i j : Fin 5) : ℚ := if i = j then 1 else 0
  ![![1, 0, 0, 0, 0],
    ![-1, (1 / 2 : ℚ), 1, 0, 0],
    ![(1 / 2 : ℚ), -1, 1, 0, 0],
    e 0, -(e 0),
    e 1, -(e 1),
    e 2, -(e 2),
    e 3, -(e 3),
    e 4, -(e 4)]

theorem gapsNat_eq (a : Fin 13) (j : Fin 5) : gapsNat a j = table a j := by
  fin_cases a <;> fin_cases j <;> simp [gapsNat, table]

theorem uL_eq (a : Fin 13) (j : Fin 5) : game.uL a j = -(table a j : ℝ) := by
  rw [← gapsNat_eq]
  exact Rat.cast_neg _

theorem uO_eq (a : Fin 13) (j : Fin 5) : game.uO a j =
    if a = 0 ∧ j = 2 then 0 else if (a = 1 ∧ j = 3) ∨ (a = 2 ∧ j = 4) then 1 else -10 := by
  change (((if a = 0 ∧ j = 2 then 0 else if (a = 1 ∧ j = 3) ∨ (a = 2 ∧ j = 4) then 1
    else -10 : ℚ)) : ℝ) = _
  split_ifs <;> simp

theorem generatesAll : GeneratesAll game.uL := by
  refine generatesAll_of_units fun (i : Fin 5) ↦ ?_
  constructor
  · refine ⟨(⟨4 + 2 * i, by lia⟩ : Fin 13), ?_⟩
    funext (j : Fin 5)
    change _ = (Pi.single i 1 : Fin 5 → ℝ) j
    rw [uL_eq]
    fin_cases i <;> fin_cases j <;> simp [table]
  · refine ⟨(⟨3 + 2 * i, by lia⟩ : Fin 13), ?_⟩
    funext (j : Fin 5)
    change _ = -(Pi.single i 1 : Fin 5 → ℝ) j
    rw [uL_eq]
    fin_cases i <;> fin_cases j <;> simp [table]

theorem sum_eq (f : Fin 13 → ℝ) : ∑ a, f a = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
    f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp [Fin.sum_univ_succ]
  ring_nf

theorem move_eq (x : State 5) (s : Fin 13 → ℝ) (j i : Fin 5) :
    move game x s j i = x i + ∑ a : Fin 13, s a * (table a i - table a j) := by
  change x i + _ = _
  congr 1
  refine Finset.sum_congr rfl fun (a : Fin 13) _ ↦ ?_
  rw [uL_eq, uL_eq]
  ring

/-- What one step can do. `I` and `W` are the times of the actions in their designated regions,
and `E` is the remaining time. -/
theorem step_facts (x : State 5) (s : Fin 13 → ℝ) (j : Fin 5) (hs : ∀ a, 0 ≤ s a)
    (hx : ∀ i, 0 ≤ x i) (hj : x j = 0) (hy : ∀ i, 0 ≤ move game x s j i) :
    ∃ I : ℝ, 0 ≤ I ∧ ∃ W : ℝ, 0 ≤ W ∧ ∃ E : ℝ, 0 ≤ E ∧ ∑ a, s a = I + W + E ∧
      ∑ a : Fin 13, s a * game.uO a j = W - 10 * E ∧
      move game x s j (0 : Fin 5) + move game x s j (1 : Fin 5) ≤
        x (0 : Fin 5) + x (1 : Fin 5) + I - W / 2 + 4 * E ∧
      x (2 : Fin 5) + W - 2 * E ≤ move game x s j (2 : Fin 5) ∧
      ((W = 0 ∧ (I = 0 ∨ x (2 : Fin 5) = 0) ∧ x (0 : Fin 5) + x (1 : Fin 5) + I - 4 * E ≤
          move game x s j (0 : Fin 5) + move game x s j (1 : Fin 5)) ∨
        (I = 0 ∧ (x (0 : Fin 5) + x (1 : Fin 5)) / 2 - 5 * E ≤
          move game x s j (0 : Fin 5) + move game x s j (1 : Fin 5))) := by
  have h0 := hy (0 : Fin 5)
  have h1 := hy (1 : Fin 5)
  have hx0 := hx (0 : Fin 5)
  have hx1 := hx (1 : Fin 5)
  simp only [move_eq, uO_eq, sum_eq] at h0 h1 ⊢
  have g0 := hs 0
  have g1 := hs 1
  have g2 := hs 2
  have g3 := hs 3
  have g4 := hs 4
  have g5 := hs 5
  have g6 := hs 6
  have g7 := hs 7
  have g8 := hs 8
  have g9 := hs 9
  have g10 := hs 10
  have g11 := hs 11
  have g12 := hs 12
  fin_cases j
  · simp [table] at h0 h1 ⊢
    refine ⟨0, le_rfl, 0, le_rfl, s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 + s 7 + s 8 + s 9 +
      s 10 + s 11 + s 12,
      by positivity, by ring, ?_, ?_, ?_, .inl ⟨rfl, .inl rfl, ?_⟩⟩ <;> linarith
  · simp [table] at h0 h1 ⊢
    refine ⟨0, le_rfl, 0, le_rfl, s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 + s 7 + s 8 + s 9 +
      s 10 + s 11 + s 12,
      by positivity, by ring, ?_, ?_, ?_, .inl ⟨rfl, .inl rfl, ?_⟩⟩ <;> linarith
  · simp [table] at h0 h1 ⊢
    refine ⟨s 0, g0, 0, le_rfl, s 1 + s 2 + s 3 + s 4 + s 5 + s 6 + s 7 + s 8 + s 9 +
      s 10 + s 11 + s 12,
      by positivity, by ring, ?_, ?_, ?_, .inl ⟨rfl, .inr hj, ?_⟩⟩ <;> linarith
  · simp [table] at h0 h1 ⊢
    refine ⟨0, le_rfl, s 1, g1, s 0 + s 2 + s 3 + s 4 + s 5 + s 6 + s 7 + s 8 + s 9 +
      s 10 + s 11 + s 12,
      by positivity, by ring, ?_, ?_, ?_, .inr ⟨rfl, ?_⟩⟩ <;> linarith
  · simp [table] at h0 h1 ⊢
    refine ⟨0, le_rfl, s 2, g2, s 0 + s 1 + s 3 + s 4 + s 5 + s 6 + s 7 + s 8 + s 9 +
      s 10 + s 11 + s 12,
      by positivity, by ring, ?_, ?_, ?_, .inr ⟨rfl, ?_⟩⟩ <;> linarith

/-- What a whole path can do, from gaps `x` to gaps `y`. -/
theorem path_facts {x y : State 5} {n : ℕ} {T R : ℝ} (h : Reach game x n y T R)
    (hx : ∀ i, 0 ≤ x i) :
    ∃ I : ℝ, 0 ≤ I ∧ ∃ W : ℝ, 0 ≤ W ∧ ∃ E : ℝ, 0 ≤ E ∧ T = I + W + E ∧ R = W - 10 * E ∧
      y (0 : Fin 5) + y (1 : Fin 5) ≤ x (0 : Fin 5) + x (1 : Fin 5) + I - W / 2 + 4 * E ∧
      x (2 : Fin 5) + W - 2 * E ≤ y (2 : Fin 5) ∧
      (I = 0 ∨ x (2 : Fin 5) ≤ 2 * E) ∧
      (n = 0 → I = 0 ∧ W = 0) ∧ (n ≤ 1 → I = 0 ∨ W = 0) ∧
      2 * (1 / 2) ^ n * I - 5 * E ≤ y (0 : Fin 5) + y (1 : Fin 5) := by
  induction h with
  | nil =>
    refine ⟨0, le_rfl, 0, le_rfl, 0, le_rfl, ?_⟩
    have h0 := hx (0 : Fin 5)
    have h1 := hx (1 : Fin 5)
    simp
    positivity
  | @snoc n y T R h s hs j hj hy ih =>
    obtain ⟨I, hI, W, hW, E, hE, rfl, rfl, h1, h2, h3, h4, h5, h6⟩ := ih
    have hy0 := h.nonneg hx
    obtain ⟨i, hi, w, hw, e, he, g1, g2, g3, g4, g5⟩ := step_facts y s j hs hy0 hj hy
    have hM : 0 ≤ y (0 : Fin 5) + y (1 : Fin 5) := add_nonneg (hy0 _) (hy0 _)
    refine ⟨I + i, by positivity, W + w, by positivity, E + e, by positivity, ?_, ?_, ?_, ?_, ?_,
      by simp, ?_, ?_⟩
    · exact (congrArg _ g1).trans (by ring)
    · exact (congrArg _ g2).trans (by ring)
    · linarith
    · linarith
    · rcases g5 with ⟨-, h | h, -⟩ | ⟨h, -⟩
      · exact h3.imp (fun h' ↦ by linarith) (fun h' ↦ by linarith)
      · exact .inr (by linarith)
      · exact h3.imp (fun h' ↦ by linarith) (fun h' ↦ by linarith)
    · intro hn
      obtain ⟨rfl, rfl⟩ := h4 (by lia)
      rcases g5 with ⟨h, -⟩ | ⟨h, -⟩
      · exact .inr (by linarith)
      · exact .inl (by linarith)
    · rcases g5 with ⟨-, -, h⟩ | ⟨h, h'⟩
      · have hp : (1 / 2 : ℝ) ^ n * i ≤ i := mul_le_of_le_one_left hi (pow_le_one₀ (by norm_num)
          (by norm_num))
        have hq : 0 ≤ (1 / 2 : ℝ) ^ n * I := by positivity
        have e : 2 * (1 / 2 : ℝ) ^ (n + 1) * (I + i) = (1 / 2) ^ n * I + (1 / 2) ^ n * i := by ring
        rw [e]
        linarith
      · have e : 2 * (1 / 2 : ℝ) ^ (n + 1) * (I + i) = (1 / 2) ^ n * I + (1 / 2) ^ n * i := by ring
        rw [e, h, mul_zero]
        linarith

/-- The bound for paths with at most `K` steps, in gap coordinates. -/
theorem reward_le {x y : State 5} {n K : ℕ} {R : ℝ} (h : Reach game x n y 1 R)
    (hx : ∀ i, 0 ≤ x i) (hn : n ≤ K) (hK : 1 ≤ K)
    (hxy : x = 0 ∨ ∃ r : ℝ, 1 ≤ r ∧ y = r • x) :
    R ≤ (2 - 2 * (2 * (1 / 2) ^ K)) / (3 - 2 * (2 * (1 / 2) ^ K)) := by
  obtain ⟨I, hI, W, hW, E, hE, hT, rfl, h1, h2, h3, h4, h5, h6⟩ := path_facts h hx
  have hy := h.nonneg hx
  have hz : ∀ i : Fin 5, (0 : State 5) i = 0 := fun _ ↦ rfl
  have hs : ∀ (r : ℝ) (i : Fin 5), (r • x) i = r * x i := fun _ _ ↦ rfl
  have hMx : 0 ≤ x (0 : Fin 5) + x (1 : Fin 5) := add_nonneg (hx _) (hx _)
  have hMy : 0 ≤ y (0 : Fin 5) + y (1 : Fin 5) := add_nonneg (hy _) (hy _)
  have hx2 := hx (2 : Fin 5)
  have hle : x (0 : Fin 5) + x (1 : Fin 5) ≤ y (0 : Fin 5) + y (1 : Fin 5) := by
    rcases hxy with rfl | ⟨r, hr, rfl⟩
    · rw [hz, hz, add_zero]
      exact hMy
    · have := le_mul_of_one_le_left hMx hr
      rw [hs, hs]
      linarith
  have hc0 : (0 : ℝ) < 2 * (1 / 2) ^ K := by positivity
  have hcK : 2 * (1 / 2 : ℝ) ^ K ≤ 1 := by
    have : (1 / 2 : ℝ) ^ K ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
    linarith
  have hcn : 2 * (1 / 2 : ℝ) ^ K * I ≤ 2 * (1 / 2) ^ n * I := by
    have : (1 / 2 : ℝ) ^ K ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    gcongr
  have hc2 : 2 ≤ K → 2 * (1 / 2 : ℝ) ^ K ≤ 1 / 2 := by
    intro hK
    have : (1 / 2 : ℝ) ^ K ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
    linarith
  generalize 2 * (1 / 2 : ℝ) ^ K = c at *
  rw [le_div_iff₀ (by linarith)]
  by_contra hcon
  push Not at hcon
  have hR : 0 < W - 10 * E := by
    by_contra h0
    nlinarith
  have hI0 : 0 < I := by linarith
  have hK2 : 2 ≤ K := by
    by_contra h0
    rcases h5 (by lia) with h | h <;> linarith
  have hc := hc2 hK2
  have hR2 : 1 / 2 < W - 10 * E := by nlinarith
  have hx2' : x (2 : Fin 5) ≤ 2 * E := h3.resolve_left hI0.ne'
  have hq : x (0 : Fin 5) + x (1 : Fin 5) ≤ 4 * E * (y (0 : Fin 5) + y (1 : Fin 5)) := by
    rcases hxy with rfl | ⟨r, hr, rfl⟩
    · rw [hz, hz, add_zero]
      positivity
    · rw [hs] at h2
      rw [hs, hs]
      have hr2 : 1 ≤ 4 * E * r := by nlinarith
      nlinarith
  have hcI : c * I ≤ 1 / 4 := by nlinarith
  have hcI0 : 0 ≤ c * I := by positivity
  have hM : c * I - 6 * E ≤
      (y (0 : Fin 5) + y (1 : Fin 5)) - (x (0 : Fin 5) + x (1 : Fin 5)) := by
    have : (1 - 4 * E) * (c * I - 5 * E) ≤ (1 - 4 * E) * (y (0 : Fin 5) + y (1 : Fin 5)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hcE : c * E ≤ 1 / 2 * E := mul_le_mul_of_nonneg_right hc hE
  have e : 1 - (W - 10 * E) = I + 11 * E := by linarith
  nlinarith

theorem reach_seq (n : ℕ) : ∃ y : State 5,
    Reach game 0 (n + 1) y (3 - 2 * (1 / 2) ^ n) (2 - 2 * (1 / 2) ^ n) ∧
    (y = (![(1 / 2) ^ n, 0, 2 - 2 * (1 / 2) ^ n, 0, 0] : Fin 5 → ℝ) ∨
      y = (![0, (1 / 2) ^ n, 2 - 2 * (1 / 2) ^ n, 0, 0] : Fin 5 → ℝ)) := by
  have key : ∀ (y z : State 5) (a : Fin 13) (j : Fin 5) (t : ℝ), 0 ≤ t → y j = 0 →
      (∀ i : Fin 5, 0 ≤ z i) → (∀ i : Fin 5, z i = y i + t * (table a i - table a j)) →
      ∀ {n T R}, Reach game 0 n y T R → Reach game 0 (n + 1) z (T + t) (R + t * game.uO a j) := by
    intro y z a j t ht hj hz he n T R h
    have hm : move game y (fun b : Fin 13 ↦ if b = a then t else 0) j = z := by
      funext (i : Fin 5)
      rw [move_eq, he]
      simp
    have := h.snoc (fun b : Fin 13 ↦ if b = a then t else 0)
      (fun (b : Fin 13) ↦ (by split_ifs <;> simp [ht] : (0 : ℝ) ≤ if b = a then t else 0)) j hj
      (fun i ↦ by rw [hm]; exact hz i)
    rw [hm] at this
    have e1 : ∑ b : Fin 13, (if b = a then t else 0) = t := by simp
    have e2 : ∑ b : Fin 13, (if b = a then t else 0) * game.uO b j = t * game.uO a j := by simp
    rw [← e2]
    nth_rewrite 1 [← e1]
    exact this
  induction n with
  | zero =>
    refine ⟨_, ?_, .inl rfl⟩
    have := key 0 (![(1 / 2) ^ 0, 0, 2 - 2 * (1 / 2) ^ 0, 0, 0] : Fin 5 → ℝ) 0 2 1 zero_le_one rfl
      (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by
        change _ = (0 : ℝ) + _
        fin_cases i <;> simp [table]) Reach.nil
    convert this using 1
    · norm_num
    · rw [uO_eq]
      norm_num
  | succ n ih =>
    have hp : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have hp1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨y, h, rfl | rfl⟩ := ih
    · refine ⟨_, ?_, .inr rfl⟩
      have := key _ (![0, (1 / 2) ^ (n + 1), 2 - 2 * (1 / 2) ^ (n + 1), 0, 0] : Fin 5 → ℝ) 1 3
        ((1 / 2) ^ n) hp.le rfl
        (fun i ↦ by fin_cases i <;> simp [pow_succ] at hp1 ⊢; linarith)
        (fun i ↦ by fin_cases i <;> simp [table, pow_succ]; ring) h
      convert this using 1
      · rw [pow_succ]; ring
      · rw [uO_eq, pow_succ]
        simp
        ring
    · refine ⟨_, ?_, .inl rfl⟩
      have := key _ (![(1 / 2) ^ (n + 1), 0, 2 - 2 * (1 / 2) ^ (n + 1), 0, 0] : Fin 5 → ℝ) 2 4
        ((1 / 2) ^ n) hp.le rfl
        (fun i ↦ by fin_cases i <;> simp [pow_succ] at hp1 ⊢; linarith)
        (fun i ↦ by fin_cases i <;> simp [table, pow_succ]; ring) h
      convert this using 1
      · rw [pow_succ]; ring
      · rw [uO_eq, pow_succ]
        simp
        ring

theorem exists_payoff (K : ℕ) (hK : 1 ≤ K) : ∃ p : Strategy game, p.k = K ∧
    p.payoff = (2 - 2 * (2 * (1 / 2) ^ K)) / (3 - 2 * (2 * (1 / 2) ^ K)) := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by lia⟩
  obtain ⟨y, h, -⟩ := reach_seq n
  have hp1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨p, hk, hp⟩ := h.exists_strategy (by linarith)
  exact ⟨p, hk, by rw [hp, pow_succ]; ring⟩

theorem Ustar_eq : Ustar game = 2 / 3 := by
  apply le_antisymm
  · refine Ustar_le fun n y R h ↦ ?_
    have := reward_le (K := n + 1) h (fun _ ↦ le_rfl) (Nat.le_succ n) (by lia) (.inl rfl)
    refine this.trans ?_
    have hp : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    have hp1 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · have hl : Filter.Tendsto (fun K : ℕ ↦ (2 - 2 * (2 * (1 / 2 : ℝ) ^ (K + 1))) /
        (3 - 2 * (2 * (1 / 2) ^ (K + 1)))) Filter.atTop
        (nhds ((2 - 2 * (2 * 0)) / (3 - 2 * (2 * 0)))) := by
      have h0 : Filter.Tendsto (fun K : ℕ ↦ (1 / 2 : ℝ) ^ (K + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 1)
      exact ((h0.const_mul 2).const_mul 2 |>.const_sub 2).div
        ((h0.const_mul 2).const_mul 2 |>.const_sub 3) (by norm_num)
    have := le_of_tendsto' hl (b := Ustar game) fun K ↦ by
      obtain ⟨p, -, hp⟩ := exists_payoff (K + 1) (by lia)
      rw [← hp]
      exact le_csSup (bddAbove_payoff game) ⟨p, rfl⟩
    simpa using this

/-- The optimal value is `2/3`. Paths with at most `K` steps earn at most `b < 2/3`, both
from the origin and from `P` to `r • P` with `r ≥ 1`, even when regions may be revisited.
Some strategy with `K` steps earns exactly `b`. -/
theorem value_and_path_bound :
    GeneratesAll game.uL ∧
    NoWeakDominance game.uL ∧
    Ustar game = 2 / 3 ∧
    ∀ K : ℕ, 1 ≤ K →
      let c : ℝ := (2 : ℝ) ^ (1 - (K : ℤ))
      let b : ℝ := (2 - 2 * c) / (3 - 2 * c)
      b < 2 / 3 ∧
      (∀ (P : State 5) (p : Path game P), p.k ≤ K →
        (P = 0 ∨ ∃ r : ℝ, 1 ≤ r ∧ p.state (Fin.last p.k) = r • P) →
        p.payoff ≤ b) ∧
      ∃ p : Strategy game, p.k = K ∧ p.payoff = b := by
  refine ⟨generatesAll, generatesAll.noWeakDominance, Ustar_eq, fun K hK ↦ ?_⟩
  have hc : (2 : ℝ) ^ (1 - (K : ℤ)) = 2 * (1 / 2) ^ K := by
    rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
  rw [hc]
  refine ⟨?_, fun P p hk hP ↦ ?_, exists_payoff K hK⟩
  · have hp : (0 : ℝ) < (1 / 2) ^ K := by positivity
    have hp1 : (1 / 2 : ℝ) ^ K ≤ (1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · refine reward_le p.reach (gap_nonneg P) hk hK ?_
    rcases hP with rfl | ⟨r, hr, h⟩
    · exact .inl gap_zero
    · exact .inr ⟨r, hr, by rw [h, gap_smul (by linarith)]⟩

end Steering.Five
