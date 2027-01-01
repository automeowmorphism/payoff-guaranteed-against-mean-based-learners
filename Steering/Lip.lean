module

public import Steering.Code

/-!
# Lipschitz constants of coded functions
-/

@[expose] public section

noncomputable section

namespace Steering

variable {n : ℕ}

theorem homog_fn (n t : ℕ) : Homog (fn n t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.eq_zero_or_pos (len t) with h | h
    · rw [fn_zero h]
      exact ⟨continuous_const, by simp⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      have hB : ∀ l : Fin (k + 1), Homog (fnB n t l) := fun l ↦
        Chart.homog_B _ (ih _ (kid_lt (hk ▸ l.2)))
      rw [fn_succ hk]
      refine ⟨Continuous.finset_inf'_apply _ fun l _ ↦ (hB l).cont, fun s hs x ↦ ?_⟩
      simp only [(hB _).smul s hs]
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun l hl ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ hl) hs)
      obtain ⟨l, hl, e⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (k + 1)))
        fun l ↦ fnB n t l x
      rw [e]
      exact Finset.inf'_le _ hl

theorem homog_fnB (n t l : ℕ) : Homog (fnB n t l) := Chart.homog_B _ (homog_fn _ _)

theorem abs_max_sub_max_le_abs' (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0, max_comm 0]
  exact abs_max_sub_max_le_abs a b 0

/-- `L` is a Lipschitz constant of `f`. -/
def IsLip (f : (Fin (n + 1) → ℝ) → ℝ) (L : ℝ) : Prop := ∀ x y, f x - f y ≤ L * ‖x - y‖

theorem Chart.norm_P_le (χ : Chart (n + 1)) {D : ℝ}
    (hD : ∀ k, 1 + |(χ.σ : ℝ)| * |(χ.r k : ℝ)| ≤ D) (z : Fin (n + 1) → ℝ) :
    ‖χ.P z‖ ≤ D * ‖z‖ := by
  have hD0 : 0 ≤ D := le_trans (by positivity) (hD 0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_
  rw [Real.norm_eq_abs, Chart.P_apply, Chart.lam]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := norm_le_pi_norm z k
  have h2 := norm_le_pi_norm z χ.i
  rw [Real.norm_eq_abs] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ |(χ.σ : ℝ)| * |(χ.r k : ℝ)|)
  have h4 := mul_le_mul_of_nonneg_right (hD k) (norm_nonneg z)
  linarith

theorem Chart.P_sub (χ : Chart (n + 1)) (x y : Fin (n + 1) → ℝ) :
    χ.P (x - y) = χ.P x - χ.P y := χ.Pₗ.map_sub x y

theorem Chart.lam_sub (χ : Chart (n + 1)) (x y : Fin (n + 1) → ℝ) :
    χ.lam (x - y) = χ.lam x - χ.lam y := χ.lamₗ.map_sub x y

theorem Chart.isLip_dist (χ : Chart (n + 1)) {D : ℝ}
    (hD : ∀ k, 1 + |(χ.σ : ℝ)| * |(χ.r k : ℝ)| ≤ D) :
    IsLip (fun x ↦ ‖χ.P x‖ - χ.R * χ.lam x) (D + |(χ.R : ℝ)| * |(χ.σ : ℝ)|) := by
  intro x y
  have h1 := norm_sub_norm_le (χ.P x) (χ.P y)
  have h2 := χ.norm_P_le hD (x - y)
  rw [χ.P_sub] at h2
  have h3 : -(χ.R * χ.lam (x - y)) ≤ |(χ.R : ℝ)| * |(χ.σ : ℝ)| * ‖x - y‖ := by
    refine (neg_le_abs _).trans ?_
    rw [Chart.lam, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) χ.i) (by positivity)
  rw [χ.lam_sub] at h3
  dsimp only
  linarith

theorem Chart.isLip_B (χ : Chart (n + 1)) {D L : ℝ} {ψ : (Fin (n + 1) → ℝ) → ℝ} (hL : 0 ≤ L)
    (hψ : IsLip ψ L) (hD : ∀ k, 1 + |(χ.σ : ℝ)| * |(χ.r k : ℝ)| ≤ D) :
    IsLip (χ.B ψ) (|(χ.σ : ℝ)| * |(χ.b : ℝ)| + (L + |(χ.τ : ℝ)|) * D +
      |(χ.A : ℝ)| * (D + |(χ.R : ℝ)| * |(χ.σ : ℝ)|)) := by
  intro x y
  have hP := χ.norm_P_le hD (x - y)
  have h1 : χ.lam x * χ.b - χ.lam y * χ.b ≤ |(χ.σ : ℝ)| * |(χ.b : ℝ)| * ‖x - y‖ := by
    rw [← sub_mul, ← χ.lam_sub]
    refine (le_abs_self _).trans ?_
    rw [Chart.lam, abs_mul, abs_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) χ.i) (by positivity)
  have h2 : ψ (χ.P x) - ψ (χ.P y) ≤ L * (D * ‖x - y‖) := by
    refine (hψ _ _).trans ?_
    rw [← χ.P_sub]
    exact mul_le_mul_of_nonneg_left hP hL
  have h3 : χ.τ * ‖χ.P x‖ - χ.τ * ‖χ.P y‖ ≤ |(χ.τ : ℝ)| * (D * ‖x - y‖) := by
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans ?_) (abs_nonneg _)
    rwa [← χ.P_sub]
  have h4 : χ.A * max 0 (‖χ.P x‖ - χ.R * χ.lam x) - χ.A * max 0 (‖χ.P y‖ - χ.R * χ.lam y) ≤
      |(χ.A : ℝ)| * ((D + |(χ.R : ℝ)| * |(χ.σ : ℝ)|) * ‖x - y‖) := by
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs' _ _).trans ?_) (abs_nonneg _)
    have h5 := χ.isLip_dist hD x y
    have h6 := χ.isLip_dist hD y x
    rw [norm_sub_rev y x] at h6
    dsimp only at h5 h6
    exact abs_le.2 ⟨by linarith, h5⟩
  unfold Chart.B
  linarith

theorem isLip_fn {t : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : ∀ l < len t, IsLip (fnB n t l) L) :
    IsLip (fn n t) L := by
  intro x y
  rcases Nat.eq_zero_or_pos (len t) with h0 | h0
  · rw [fn_zero h0]
    simpa using mul_nonneg hL (norm_nonneg _)
  · obtain ⟨-, l, hl, e⟩ := (fn_eq_iff h0).1 (rfl : fn n t y = _)
    have h1 := ((fn_eq_iff h0).1 (rfl : fn n t x = _)).1 l hl
    rw [e]
    linarith [h l hl x y]

/-- The codes of a function and of a Lipschitz constant. -/
abbrev LJ := (ℕ × ℕ) × ℚ

/-- The entry `l` of a list. -/
def lj (w : List LJ) (l : ℕ) : LJ := w.getD l ((0, 0), 0)

/-- The constants `w` of the functions in the other directions give a constant. -/
def LStep (p : LJ) (w : List LJ) : Prop :=
  w.length = len p.1.2 ∧ 0 ≤ p.2 ∧ ∀ l < len p.1.2, (lj w l).1.1 = p.1.1 ∧
    (lj w l).1.2 = (kid p.1.2 l).2 ∧ ∃ D : ℚ,
      (∀ k < p.1.1 + 1, 1 + |(kid p.1.2 l).1.1.2| * |(kid p.1.2 l).1.2.1.getD k 0| ≤ D) ∧
      |(kid p.1.2 l).1.1.2| * |(kid p.1.2 l).1.2.2.1| +
        ((lj w l).2 + |(kid p.1.2 l).1.2.2.2.2.1|) * D + |(kid p.1.2 l).1.2.2.2.2.2| *
          (D + |(kid p.1.2 l).1.2.2.2.1| * |(kid p.1.2 l).1.1.2|) ≤ p.2 ∧
      D + |(kid p.1.2 l).1.2.2.2.1| * |(kid p.1.2 l).1.1.2| ≤ p.2

/-- The constant is found by the rules above. -/
inductive LipC : LJ → Prop
  | mk (p : LJ) (w : List LJ) (h : LStep p w) (h' : ∀ y ∈ w, LipC y) : LipC p

section

attribute [local irreducible] Computable

@[fun_prop]
theorem computable_lj {α : Type*} [Primcodable α] {w : α → List LJ} {l : α → ℕ}
    (hw : Computable w) (hl : Computable l) : Computable fun a ↦ lj (w a) (l a) := Cp.getD hw hl

theorem search_lStep : Search fun q : LJ × List LJ ↦ LStep q.1 q.2 := by
  unfold LStep
  srch

theorem search_never : Search fun p : LJ ↦ len p.1.2 < len p.1.2 := by srch

end

theorem lj_mem {w : List LJ} {l : ℕ} (h : l < w.length) : lj w l ∈ w := by
  rw [lj, List.getD_eq_getElem _ _ h]
  exact List.getElem_mem _

theorem search_lip : Search LipC := by
  refine Search.rec (J := LJ) (P := LipC) (fun p ↦ p.1.2) (step := LStep)
    (base := fun p ↦ len p.1.2 < len p.1.2) search_never search_lStep ?_ fun p ↦ ⟨?_, ?_⟩
  · rintro p w ⟨hw, -, h⟩ y hy
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hy
    have := (h l (hw ▸ hl)).2.1
    rw [lj, List.getD_eq_getElem _ _ hl] at this
    rw [this]
    exact kid_lt (hw ▸ hl)
  · rintro ⟨_, w, h, h'⟩
    exact .inr ⟨w, h, h'⟩
  · rintro (h | ⟨w, h, h'⟩)
    · exact absurd h (lt_irrefl _)
    · exact ⟨_, w, h, h'⟩

/-- What the constant says. -/
def LipOK (p : LJ) : Prop :=
  (0 : ℝ) ≤ p.2 ∧ IsLip (fn p.1.1 p.1.2) p.2 ∧ ∀ l < len p.1.2, IsLip (fnB p.1.1 p.1.2 l) p.2 ∧
    IsLip (fun x ↦ ‖(chartOf p.1.1 (kid p.1.2 l).1).P x‖ -
      (chartOf p.1.1 (kid p.1.2 l).1).R * (chartOf p.1.1 (kid p.1.2 l).1).lam x) p.2

theorem LipC.ok {p : LJ} (h : LipC p) : LipOK p := by
  induction h with
  | mk p w h h' ih =>
    obtain ⟨hw, h0, h⟩ := h
    have h0' : (0 : ℝ) ≤ p.2 := by exact_mod_cast h0
    have key : ∀ l < len p.1.2, IsLip (fnB p.1.1 p.1.2 l) p.2 ∧
        IsLip (fun x ↦ ‖(chartOf p.1.1 (kid p.1.2 l).1).P x‖ -
          (chartOf p.1.1 (kid p.1.2 l).1).R * (chartOf p.1.1 (kid p.1.2 l).1).lam x) p.2 := by
      intro l hl
      obtain ⟨e1, e2, D, hD, h1, h2⟩ := h l hl
      obtain ⟨i0, i1, -⟩ := ih _ (lj_mem (hw ▸ hl))
      rw [e1, e2] at i1
      have hD' : ∀ k, 1 + |((chartOf p.1.1 (kid p.1.2 l).1).σ : ℝ)| *
          |((chartOf p.1.1 (kid p.1.2 l).1).r k : ℝ)| ≤ D := fun k ↦ by
        exact_mod_cast hD k k.2
      constructor
      · intro x y
        refine (Chart.isLip_B _ i0 i1 hD' x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact_mod_cast h1
      · intro x y
        refine (Chart.isLip_dist _ hD' x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact_mod_cast h2
    exact ⟨h0', isLip_fn h0' fun l hl ↦ (key l hl).1, key⟩

theorem exists_lipC (n t : ℕ) : ∃ L, LipC ((n, t), L) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have : ∀ l, ∃ L, l < len t → LipC ((n, (kid t l).2), L) := fun l ↦ by
      by_cases hl : l < len t
      · obtain ⟨L, hL⟩ := ih _ (kid_lt hl)
        exact ⟨L, fun _ ↦ hL⟩
      · exact ⟨0, fun h ↦ absurd h hl⟩
    choose L hL using this
    have hL0 : ∀ l < len t, 0 ≤ L l := fun l hl ↦ by exact_mod_cast (hL l hl).ok.1
    let D : ℕ → ℚ := fun l ↦ 1 + ∑ k ∈ Finset.range (n + 1),
      |(kid t l).1.1.2| * |(kid t l).1.2.1.getD k 0|
    have hD0 : ∀ l, 0 ≤ D l := fun l ↦ by positivity
    let E : ℕ → ℚ := fun l ↦ |(kid t l).1.1.2| * |(kid t l).1.2.2.1| +
      (L l + |(kid t l).1.2.2.2.2.1|) * D l + |(kid t l).1.2.2.2.2.2| *
        (D l + |(kid t l).1.2.2.2.1| * |(kid t l).1.1.2|)
    let E' : ℕ → ℚ := fun l ↦ D l + |(kid t l).1.2.2.2.1| * |(kid t l).1.1.2|
    have hE : ∀ l < len t, 0 ≤ E l := fun l hl ↦ by
      have := hL0 l hl
      have := hD0 l
      positivity
    have hE' : ∀ l, 0 ≤ E' l := fun l ↦ by
      have := hD0 l
      positivity
    have hs : ∀ l < len t, E l + E' l ≤ ∑ l ∈ Finset.range (len t), (E l + E' l) := fun l hl ↦
      Finset.single_le_sum (f := fun l ↦ E l + E' l)
        (fun l hl ↦ add_nonneg (hE l (Finset.mem_range.1 hl)) (hE' l)) (Finset.mem_range.2 hl)
    have hg : ∀ l < len t, lj ((List.range (len t)).map fun l ↦ ((n, (kid t l).2), L l)) l =
        ((n, (kid t l).2), L l) := fun l hl ↦ by
      rw [lj, List.getD_eq_getElem _ _ (by simpa using hl)]
      simp
    refine ⟨∑ l ∈ Finset.range (len t), (E l + E' l), .mk _
      ((List.range (len t)).map fun l ↦ ((n, (kid t l).2), L l)) ⟨by simp, ?_, fun l hl ↦ ?_⟩ ?_⟩
    · exact Finset.sum_nonneg fun l hl ↦ add_nonneg (hE l (Finset.mem_range.1 hl)) (hE' l)
    · rw [hg l hl]
      refine ⟨rfl, rfl, D l, fun k hk ↦ ?_, ?_, ?_⟩
      · exact add_le_add le_rfl (Finset.single_le_sum
          (f := fun k ↦ |(kid t l).1.1.2| * |(kid t l).1.2.1.getD k 0|)
          (fun _ _ ↦ by positivity) (Finset.mem_range.2 hk))
      · have := hs l hl
        have := hE' l
        change E l ≤ _
        linarith
      · have := hs l hl
        have := hE l hl
        change E' l ≤ _
        linarith
    · intro y hy
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      exact hL l (List.mem_range.1 hl)

end Steering
