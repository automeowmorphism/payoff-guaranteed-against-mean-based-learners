module

public import Steering.Gap
public import Steering.Blowup

/-!
# The potential of a game

A function that grows along each step at most by its cost gives an upper bound for the value. If the
rows generate every state up to a constant, such a function exists for every number above the value.
-/

@[expose] public section

noncomputable section

open scoped PNat NNReal

namespace Steering

variable {m N : ℕ+} {G : Game m N}

/-- The change of the gaps when action `a` is played in region `j`. -/
def vec (G : Game m N) (a : Fin m) (j : Fin N) : Fin N → ℝ := fun k ↦ G.uL a j - G.uL a k

theorem move_eq (x : State N) (s : Fin m → ℝ) (j : Fin N) :
    move G x s j = x + ∑ a, s a • vec G a j := by
  ext i
  simp [move, vec, Finset.sum_apply]

theorem mem_dom {x : Fin N → ℝ} :
    x ∈ Dom ∅ Finset.univ ↔ (∀ k, 0 ≤ x k) ∧ ∃ j, x j = 0 := by
  simp [Dom]

theorem Reach.mem_dom {n : ℕ} {y : State N} {T R : ℝ} (h : Reach G 0 n y T R) :
    y ∈ Dom ∅ Finset.univ := by
  refine Steering.mem_dom.2 ⟨h.nonneg fun _ ↦ le_rfl, ?_⟩
  cases h with
  | nil => exact ⟨0, rfl⟩
  | snoc _ s hs j hj hy => exact ⟨j, by rw [move_self, hj]⟩

theorem Ustar_le_of_solves {g : (Fin N → ℝ) → ℝ} {q θ C : ℝ}
    (h : Solves ∅ Finset.univ (vec G) (fun a j ↦ q - G.uO a j) g) (h0 : g 0 = 0) (hθ : 0 ≤ θ)
    (hC : ∀ a j, ‖vec G a j‖ ≤ C) (hg : ∀ x ∈ Dom ∅ Finset.univ, -(θ * ‖x‖) ≤ g x) :
    Ustar G ≤ q + θ * C := by
  have key : ∀ n y T R, Reach G 0 n y T R → g y ≤ q * T - R ∧ ‖y‖ ≤ C * T := by
    intro n y T R hr
    induction hr with
    | nil => simp [h0]
    | @snoc n y T R hr s hs j hj hy ih =>
      have h1 := (hr.snoc s hs j hj hy).mem_dom
      have h2 : move G y s j j = 0 := by rw [move_self, hj]
      rw [move_eq] at h1 h2 ⊢
      have h3 := h j (Finset.mem_univ j) y hr.mem_dom hj s hs h1 h2
      simp only [mul_sub, Finset.sum_sub_distrib] at h3
      have h4 : ‖∑ a, s a • vec G a j‖ ≤ C * ∑ a, s a := by
        rw [Finset.mul_sum]
        refine norm_sum_le_of_le _ fun a _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hs a), mul_comm]
        exact mul_le_mul_of_nonneg_right (hC a j) (hs a)
      have h5 : ∑ a, s a * q = q * ∑ a, s a := by rw [← Finset.sum_mul, mul_comm]
      exact ⟨by linarith [ih.1], (norm_add_le _ _).trans (by linarith [ih.2])⟩
  refine Ustar_le fun n y R hr ↦ ?_
  obtain ⟨h1, h2⟩ := key _ _ _ _ hr
  have h3 := hg y hr.mem_dom
  have h4 := mul_le_mul_of_nonneg_left h2 hθ
  linarith

/-- Every change of the gaps inside a region has a cost that is at most a multiple of its size. -/
theorem exists_amounts (hG : GeneratesModConstants G.uL) (c : Fin m → Fin N → ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (j : Fin N) (z : Fin N → ℝ), z j = 0 → ∃ s : Fin m → ℝ, (∀ a, 0 ≤ s a) ∧
      ∑ a, s a • vec G a j = z ∧ ∑ a, s a * c a j ≤ D * ‖z‖ := by
  have cone : ∀ P ∈ learnerCone G.uL, ∃ s : Fin m → ℝ, (∀ a, 0 ≤ s a) ∧
      ∀ i, P i = ∑ a, s a * G.uL a i := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, rfl⟩ := hx
      exact ⟨fun a ↦ α.weights a, α.nonneg, fun i ↦ rfl⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, h⟩ := hx
      obtain ⟨s', hs', h'⟩ := hy
      exact ⟨s + s', fun a ↦ add_nonneg (hs a) (hs' a), fun i ↦ by
        simp [h, h', add_mul, Finset.sum_add_distrib]⟩
    | smul r x _ hx =>
      obtain ⟨s, hs, h⟩ := hx
      exact ⟨fun a ↦ r * s a, fun a ↦ mul_nonneg r.2 (hs a), fun i ↦ by
        simp [h, NNReal.smul_def, Finset.mul_sum, mul_assoc]⟩
  have ex : ∀ (j : Fin N) (z : Fin N → ℝ), ∃ s : Fin m → ℝ, (∀ a, 0 ≤ s a) ∧
      (z j = 0 → ∑ a, s a • vec G a j = z) := by
    intro j z
    obtain ⟨C, hC⟩ := hG (-z)
    obtain ⟨s, hs, h⟩ := cone _ hC
    refine ⟨s, hs, fun hz ↦ ?_⟩
    ext i
    have h1 := h i
    have h2 := h j
    simp only [Pi.neg_apply, hz] at h1 h2
    simp only [Finset.sum_apply, Pi.smul_apply, vec, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    linarith
  choose S hS hSz using ex
  let e : Fin N → Fin N → ℝ := fun k ↦ Pi.single k 1
  let D : ℝ := ∑ j, ∑ k, (|∑ a, S j (e k) a * c a j| + |∑ a, S j (-e k) a * c a j|)
  refine ⟨D, by positivity, fun j z hz ↦ ?_⟩
  refine ⟨fun a ↦ ∑ k, (max (z k) 0 * S j (e k) a + max (-z k) 0 * S j (-e k) a), fun a ↦
    Finset.sum_nonneg fun k _ ↦ add_nonneg (mul_nonneg (le_max_right _ _) (hS _ _ _))
      (mul_nonneg (le_max_right _ _) (hS _ _ _)), ?_, ?_⟩
  · have h1 : ∀ k, max (z k) 0 • ∑ a, S j (e k) a • vec G a j +
        max (-z k) 0 • ∑ a, S j (-e k) a • vec G a j = z k • e k := by
      intro k
      by_cases hk : k = j
      · subst hk
        simp [hz]
      · have hk' : e k j = 0 := Pi.single_eq_of_ne (Ne.symm hk) _
        rw [hSz j (e k) hk', hSz j (-e k) (by simp [hk']), smul_neg, ← sub_eq_add_neg, ← sub_smul]
        congr 1
        rcases le_total 0 (z k) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right h, max_eq_left (by linarith)]
          ring
    have h2 : z = ∑ k, z k • e k := by
      ext i
      simp [e, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h2, ← Finset.sum_congr rfl fun k _ ↦ h1 k]
    simp only [Finset.sum_smul, Finset.smul_sum, add_smul, Finset.sum_add_distrib, mul_smul]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin m))]
  · have h1 : ∑ a, (∑ k, (max (z k) 0 * S j (e k) a + max (-z k) 0 * S j (-e k) a)) * c a j =
        ∑ k, (max (z k) 0 * ∑ a, S j (e k) a * c a j +
          max (-z k) 0 * ∑ a, S j (-e k) a * c a j) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h1]
    have h2 : D * ‖z‖ ≥ ∑ k, (|∑ a, S j (e k) a * c a j| + |∑ a, S j (-e k) a * c a j|) * ‖z‖ := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
      exact Finset.single_le_sum (f := fun j ↦ ∑ k, (|∑ a, S j (e k) a * c a j| +
        |∑ a, S j (-e k) a * c a j|)) (fun _ _ ↦ by positivity) (Finset.mem_univ j)
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) h2
    have hz1 := norm_le_pi_norm z k
    rw [Real.norm_eq_abs] at hz1
    have h3 : ∀ t u : ℝ, 0 ≤ t → t ≤ ‖z‖ → t * u ≤ |u| * ‖z‖ := fun t u h h' ↦ by
      rw [mul_comm]
      exact mul_le_mul (le_abs_self u) h' h (abs_nonneg u)
    rw [add_mul]
    exact add_le_add
      (h3 _ _ (le_max_right _ _) (max_le ((le_abs_self _).trans hz1) (norm_nonneg z)))
      (h3 _ _ (le_max_right _ _) (max_le ((neg_le_abs _).trans hz1) (norm_nonneg z)))

/-- The costs `q T - R` of the paths from the origin to `x`. -/
def costs (G : Game m N) (q : ℝ) (x : Fin N → ℝ) : Set ℝ :=
  {C | ∃ n T R, Reach G 0 n x T R ∧ C = q * T - R}

theorem costs_nonneg {q : ℝ} (hq : Ustar G ≤ q) {x : Fin N → ℝ} : ∀ C ∈ costs G q x, 0 ≤ C := by
  rintro _ ⟨n, T, R, h, rfl⟩
  rcases h.time_nonneg.eq_or_lt with h0 | h0
  · obtain ⟨B, -, hB⟩ := exists_bound G
    have := h.reward_le hB
    rw [← h0] at this ⊢
    linarith
  · have := (le_Ustar h h0).trans hq
    rw [div_le_iff₀ h0] at this
    linarith

/-- The least cost of a path to `x`. -/
def pot (G : Game m N) (q : ℝ) (x : Fin N → ℝ) : ℝ := sInf (costs G q x)

theorem pot_nonneg {q : ℝ} (hq : Ustar G ≤ q) (x : Fin N → ℝ) : 0 ≤ pot G q x :=
  Real.sInf_nonneg (costs_nonneg hq)

theorem costs_nonempty (hG : GeneratesModConstants G.uL) (q : ℝ) {x : Fin N → ℝ}
    (hx : x ∈ Dom ∅ Finset.univ) : (costs G q x).Nonempty := by
  obtain ⟨_, _, H⟩ := exists_amounts hG 0
  obtain ⟨h0, j, hj⟩ := mem_dom.1 hx
  obtain ⟨s, hs, h, -⟩ := H j x hj
  have e : move G 0 s j = x := by rw [move_eq, h, zero_add]
  have := (Reach.nil (G := G) (x := 0)).snoc s hs j rfl (fun i ↦ by rw [e]; exact h0 i)
  rw [e] at this
  exact ⟨_, _, _, _, this, rfl⟩

theorem solves_pot (hG : GeneratesModConstants G.uL) {q : ℝ} (hq : Ustar G ≤ q) :
    Solves ∅ Finset.univ (vec G) (fun a j ↦ q - G.uO a j) (pot G q) := by
  intro j _ x hx hxj s hs hy hyj
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  refine le_csInf (costs_nonempty hG q hx) ?_
  rintro _ ⟨n, T, R, h, rfl⟩
  rw [sub_le_iff_le_add]
  refine csInf_le ⟨0, costs_nonneg hq⟩ ⟨n + 1, T + ∑ a, s a,
    R + ∑ a, s a * G.uO a j, ?_, ?_⟩
  · rw [← move_eq]
    exact h.snoc s hs j hxj fun i ↦ by rw [move_eq]; exact (mem_dom.1 hy).1 i
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring

theorem exists_nice_pot (hG : GeneratesModConstants G.uL) {q : ℝ} (hq : Ustar G ≤ q) :
    ∃ L, 0 ≤ L ∧ Nice ∅ Finset.univ L (pot G q) := by
  obtain ⟨D, hD, H⟩ := exists_amounts hG (fun a j ↦ q - G.uO a j)
  have face : ∀ j, ∀ x ∈ Dom ∅ Finset.univ, x j = 0 → ∀ y ∈ Dom ∅ Finset.univ, y j = 0 →
      pot G q y - pot G q x ≤ D * ‖y - x‖ := by
    intro j x hx hxj y hy hyj
    obtain ⟨s, hs, h, h'⟩ := H j (y - x) (by simp [hxj, hyj])
    have e : x + ∑ a, s a • vec G a j = y := by rw [h]; abel
    have := solves_pot hG hq j (Finset.mem_univ j) x hx hxj s hs (by rwa [e]) (by rwa [e])
    rw [e] at this
    exact this.trans h'
  have hsmul : ∀ x ∈ Dom ∅ Finset.univ, ∀ t : ℝ, 0 < t → pot G q (t • x) ≤ t * pot G q x := by
    intro x hx t ht
    rw [← div_le_iff₀' ht]
    refine le_csInf (costs_nonempty hG q hx) ?_
    rintro _ ⟨n, T, R, h, rfl⟩
    rw [div_le_iff₀' ht]
    refine csInf_le ⟨0, costs_nonneg hq⟩ ⟨n, t * T, t * R, ?_, by ring⟩
    simpa using h.scale ht.le
  refine ⟨2 * D, by positivity, fun x hx y hy ↦ ?_, fun x hx t ht ↦ ?_⟩
  · obtain ⟨hx0, i, hi⟩ := mem_dom.1 hx
    obtain ⟨hy0, j, hj⟩ := mem_dom.1 hy
    let w : Fin N → ℝ := fun k ↦ min (x k) (y k)
    have hwi : w i = 0 := by simp [w, hi, hy0]
    have hwj : w j = 0 := by simp [w, hj, hx0]
    have hw : w ∈ Dom ∅ Finset.univ := mem_dom.2 ⟨fun k ↦ le_min (hx0 k) (hy0 k), i, hwi⟩
    have h1 := face i w hw hwi x hx hi
    have h2 := face j y hy hj w hw hwj
    have hb : ∀ k, |x k - y k| ≤ ‖x - y‖ := fun k ↦ norm_le_pi_norm (x - y) k
    have h3 : ‖x - w‖ ≤ ‖x - y‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ ?_
      have := hb k
      simp only [Pi.sub_apply, w, Real.norm_eq_abs]
      rcases le_total (x k) (y k) with h | h
      · rw [min_eq_left h, sub_self, abs_zero]
        exact norm_nonneg _
      · rwa [min_eq_right h]
    have h4 : ‖w - y‖ ≤ ‖x - y‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ ?_
      have := hb k
      simp only [Pi.sub_apply, w, Real.norm_eq_abs]
      rcases le_total (x k) (y k) with h | h
      · rwa [min_eq_left h]
      · rw [min_eq_right h, sub_self, abs_zero]
        exact norm_nonneg _
    have h5 := mul_le_mul_of_nonneg_left h3 hD
    have h6 := mul_le_mul_of_nonneg_left h4 hD
    linarith
  · rcases ht.eq_or_lt with rfl | ht
    · rw [zero_smul, zero_mul]
      refine le_antisymm (csInf_le ⟨0, costs_nonneg hq⟩ ⟨0, 0, 0, .nil, by simp⟩)
        (pot_nonneg hq _)
    · refine le_antisymm (hsmul x hx t ht) ?_
      have := hsmul _ (dom_smul hx ht.le) t⁻¹ (inv_pos.2 ht)
      rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, ← div_eq_inv_mul, le_div_iff₀' ht] at this

end Steering
