module

public import Steering.Blowup

/-!
# Certificates exist

Every homogeneous Lipschitz function that grows along steps at most by their cost can be
approximated by certificates, if the costs are raised a little.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace Steering

variable {m N : ℕ}

/-- Certificates approximate `f` from below for all slightly larger costs. -/
def Approx (m : ℕ) (Z M : Finset (Fin N)) : Prop :=
  M.Nonempty → ∀ (v : Fin m → Fin N → Fin N → ℚ) (c : Fin m → Fin N → ℝ) (c' : Fin m → Fin N → ℚ)
    (L η : ℝ) (f : (Fin N → ℝ) → ℝ), 0 < η → 0 ≤ L → (∀ a, ∀ j ∈ M, v a j j = 0) →
    (∀ a, ∀ j ∈ M, ∀ k ∈ Z, v a j k = 0) → Nice Z M L f →
    Solves Z M (fun a j ↦ cst (v a j)) c f → (∀ a, ∀ j ∈ M, c a j + η ≤ c' a j) →
    ∃ g, Cert Z M v c' g ∧ ∀ x ∈ Dom Z M, f x - η * ‖x‖ ≤ g x ∧ g x ≤ f x

theorem exists_rat_near (x e : ℝ) (he : 0 < e) : ∃ q : ℚ, |x - q| ≤ e ∧ (x = 0 → q = 0) := by
  by_cases h : x = 0
  · exact ⟨0, by simp [h, he.le], fun _ ↦ rfl⟩
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x - e < x + e by linarith)
    exact ⟨q, abs_le.2 ⟨by linarith, by linarith⟩, fun h' ↦ absurd h' h⟩

theorem exists_lower (M : Finset (Fin N)) (p : Fin N → ℝ) (hp : ∀ k ∈ M, 0 ≤ p k) :
    ∃ ρ > 0, ∀ k ∈ M, p k ≠ 0 → ρ ≤ p k := by
  have : ∀ s ⊆ M, ∃ ρ > 0, ∀ k ∈ s, p k ≠ 0 → ρ ≤ p k := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a s _ ih =>
      obtain ⟨ρ, hρ, h⟩ := ih fun _ hk ↦ hs (Finset.mem_insert_of_mem hk)
      by_cases ha : p a = 0
      · refine ⟨ρ, hρ, fun k hk hk0 ↦ ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact absurd ha hk0
        · exact h k hk hk0
      · have := (hp a (hs (Finset.mem_insert_self _ _))).lt_of_ne' ha
        refine ⟨min ρ (p a), lt_min hρ this, fun k hk hk0 ↦ ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h k hk hk0)
  exact this M subset_rfl

/-- A multiple of a function `k ≥ 0` makes `h` positive if `h` is positive at the zeros of `k`. -/
theorem exists_barrier {E : Type*} [TopologicalSpace E] {D : Set E} (hD : IsCompact D)
    {h k : E → ℝ} (hh : ContinuousOn h D) (hk : ContinuousOn k D) (k0 : ∀ x ∈ D, 0 ≤ k x)
    (H : ∀ x ∈ D, k x = 0 → 0 < h x) : ∃ A : ℕ, ∀ x ∈ D, 0 < h x + A * k x := by
  have key : ∃ A : ℕ, ∀ x ∈ D, x ∈ D → 0 < h x + A * k x := by
    refine hD.induction_on (p := fun s ↦ ∃ A : ℕ, ∀ x ∈ s, x ∈ D → 0 < h x + A * k x)
      ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨A, hA⟩
      exact ⟨A, fun x hx ↦ hA x (hst hx)⟩
    · rintro s t ⟨A, hA⟩ ⟨A', hA'⟩
      refine ⟨max A A', ?_⟩
      rintro x (hx | hx) hxD
      · have h1 : (A : ℝ) ≤ (max A A' : ℕ) := by exact_mod_cast le_max_left _ _
        have := mul_le_mul_of_nonneg_right h1 (k0 x hxD)
        linarith [hA x hx hxD]
      · have h1 : (A' : ℝ) ≤ (max A A' : ℕ) := by exact_mod_cast le_max_right _ _
        have := mul_le_mul_of_nonneg_right h1 (k0 x hxD)
        linarith [hA' x hx hxD]
    · intro x hx
      rcases (k0 x hx).eq_or_lt with h0 | h0
      · refine ⟨{y | 0 < h y}, (hh x hx).eventually_const_lt (H x hx h0.symm), 0, ?_⟩
        intro y hy _
        simpa using hy
      · obtain ⟨A, hA⟩ := exists_nat_gt ((1 - h x) / (k x / 2))
        rw [div_lt_iff₀ (by positivity)] at hA
        refine ⟨{y | h x - 1 < h y ∧ k x / 2 < k y},
          ((hh x hx).eventually_const_lt (by linarith)).and
            ((hk x hx).eventually_const_lt (by linarith)), A, ?_⟩
        rintro y ⟨h1, h2⟩ _
        have := mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg (α := ℝ) A)
        linarith
  exact ⟨key.choose, fun x hx ↦ key.choose_spec x hx hx⟩

section

variable {Z M : Finset (Fin N)}

/-- The chart at one point of the unit sphere. -/
theorem exists_chart
    (IH : ∀ i ∉ Z, ∀ J ⊆ M, i ∉ J → Approx m (insert i Z) J)
    {v : Fin m → Fin N → Fin N → ℚ} {c : Fin m → Fin N → ℝ} {c' : Fin m → Fin N → ℚ} {L η : ℝ}
    {f : (Fin N → ℝ) → ℝ} (hη : 0 < η) (hL : 0 ≤ L) (hv : ∀ a, ∀ j ∈ M, v a j j = 0)
    (hvZ : ∀ a, ∀ j ∈ M, ∀ k ∈ Z, v a j k = 0) (hf : Nice Z M L f)
    (hs : Solves Z M (fun a j ↦ cst (v a j)) c f) (hc : ∀ a, ∀ j ∈ M, c a j + η ≤ c' a j)
    {p : Fin N → ℝ} (hp : p ∈ Dom Z M) (hp1 : ‖p‖ = 1) :
    ∃ (χ : Chart N) (d : Fin m → Fin N → ℚ) (ψ : (Fin N → ℝ) → ℝ), χ.Fits Z M ∧
      (∀ a, ∀ j ∈ χ.faces M, (d a j : ℝ) + χ.lam (cst (v a j)) * χ.b +
        χ.τ * ‖χ.P (cst (v a j))‖ ≤ c' a j) ∧
      Cert (insert χ.i Z) (χ.faces M) (fun a j ↦ χ.PQ (v a j)) d ψ ∧
      χ.B ψ p < f p ∧
      (∀ x ∈ Dom Z M, x ≠ 0 → χ.R * χ.lam x ≤ ‖χ.P x‖ → f x < χ.B ψ x) ∧
      ∀ x ∈ Dom Z M, f x - η * ‖x‖ ≤ χ.B ψ x := by
  classical
  -- the index `i` and the sign
  obtain ⟨i, hi⟩ : ∃ i, |p i| = 1 := by
    have hne : Nonempty (Fin N) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : p = 0 := Subsingleton.elim _ _
      simp [this] at hp1
    obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ |p i|
    refine ⟨i, le_antisymm (hp1 ▸ norm_le_pi_norm p i) ?_⟩
    rw [← hp1]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hi
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℚ, p i = σ ∧ σ * σ = 1 := by
    rcases eq_or_eq_neg_of_abs_eq hi with h | h
    · exact ⟨1, by simp [h], by norm_num⟩
    · exact ⟨-1, by simp [h], by norm_num⟩
  have hσ2' : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ2
  have hσa : |(σ : ℝ)| = 1 := by rw [← hσ, hi]
  have hpi : p i ≠ 0 := by
    intro h
    simp [h] at hi
  have hiZ : i ∉ Z := fun h ↦ hpi (hp.1 i h)
  set J := zeros M p with hJ
  have hiJ : i ∉ J := fun h ↦ hpi (Finset.mem_filter.1 h).2
  -- constants
  obtain ⟨V, hV1, hV⟩ : ∃ V : ℝ, 1 ≤ V ∧ ∀ a j, ‖cst (v a j)‖ ≤ V := by
    refine ⟨1 + ∑ a, ∑ j, ‖cst (v a j)‖, by
      linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (cst (v a j))], fun a j ↦ ?_⟩
    have h1 := Finset.single_le_sum (f := fun j ↦ ‖cst (v a j)‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun a ↦ ∑ j, ‖cst (v a j)‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
    linarith
  obtain ⟨δ, hδ0, hδ⟩ := exists_rat_btwn (show 0 < η / (11 * V + 1) by positivity)
  have hδ : (11 * V + 1) * δ ≤ η := by
    rw [lt_div_iff₀ (by positivity)] at hδ
    linarith
  have hδη : (δ : ℝ) ≤ η := by nlinarith
  set W := blowup f p
  have hW : Nice (insert i Z) J L W := nice_blowup hp hf
  obtain ⟨R₁, hR₁, hnear⟩ := le_blowup (i := i) hp hf hδ0
  obtain ⟨μ, hμ, hμp⟩ := exists_lower M p hp.2.1
  obtain ⟨R, hR0, hR⟩ := exists_rat_btwn (show 0 < min R₁ (min (μ / 2) 1) by positivity)
  have hRR : (R : ℝ) < R₁ := hR.trans_le (min_le_left _ _)
  have hRμ : (R : ℝ) < μ / 2 := hR.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hR1 : (R : ℝ) < 1 := hR.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set γ : ℝ := δ * R / 4 with hγ
  have hγ0 : 0 < γ := by positivity
  have hγδ : γ ≤ δ / 4 := by rw [hγ]; nlinarith
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show f p - 2 * γ < f p - γ by linarith)
  obtain ⟨e, he0, heγ, heμ, heR⟩ : ∃ e : ℝ, 0 < e ∧ (L + 3 * δ) * e < γ ∧ e ≤ μ / 2 ∧ e < R := by
    have h1 : 0 < L + 3 * δ + 1 := by positivity
    refine ⟨min (γ / (L + 3 * δ + 1)) (min (μ / 2) (R / 2)), by positivity, ?_,
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)⟩
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ h1]
    nlinarith
  have hLe : L * e < γ := lt_of_le_of_lt (by nlinarith) heγ
  -- the rational ray
  choose q hq hq0 using fun k ↦ exists_rat_near (p k) e he0
  let r : Fin N → ℚ := fun k ↦ if k = i then σ else q k
  have hr : ∀ k, |p k - r k| ≤ e ∧ (p k = 0 → r k = 0) := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp only [r, ite_true, hσ, sub_self, abs_zero]
      exact ⟨he0.le, fun h ↦ absurd (hσ.trans h) hpi⟩
    · simp only [r, hk, ite_false]
      exact ⟨hq k, hq0 k⟩
  have hri : r i = σ := by simp [r]
  have hpr : ‖p - cst r‖ ≤ e := (pi_norm_le_iff_of_nonneg he0.le).2 fun k ↦ (hr k).1
  have hrM : ∀ k ∈ M, p k ≠ 0 → μ / 2 ≤ r k := by
    intro k hk hk0
    have h1 := hμp k hk hk0
    have h2 := (abs_le.1 (hr k).1).2
    linarith
  let χ₀ : ℕ → Chart N := fun A ↦ ⟨i, σ, r, b, R, 3 * δ, A⟩
  have hfaces : ∀ A, (χ₀ A).faces M = J := by
    intro A
    ext k
    simp only [Chart.faces, hJ, zeros, Finset.mem_filter]
    refine and_congr_right fun hk ↦ ⟨fun h ↦ ?_, fun h ↦ (hr k).2 h⟩
    by_contra h'
    have := hrM k hk h'
    change r k = 0 at h
    rw [h, Rat.cast_zero] at this
    linarith
  have hfit : ∀ A, (χ₀ A).Fits Z M := fun A ↦
    { sq := hσ2
      ray := hri
      new := hiZ
      zero := fun k hk ↦ (hr k).2 (hp.1 k hk)
      faces := fun k hk ↦ by
        by_cases h : p k = 0
        · exact .inl ((hr k).2 h)
        · refine .inr ?_
          have := hrM k hk h
          exact_mod_cast (show (R : ℝ) ≤ r k by linarith)
      R_pos := by exact_mod_cast hR0
      τ_nonneg := by
        have : (0 : ℚ) < δ := by exact_mod_cast hδ0
        change 0 ≤ 3 * δ
        positivity
      A_nonneg := Nat.cast_nonneg A }
  let lam : (Fin N → ℝ) → ℝ := (χ₀ 0).lam
  let P : (Fin N → ℝ) → Fin N → ℝ := (χ₀ 0).P
  have hlam : ∀ x, |lam x| ≤ ‖x‖ := fun x ↦ by
    change |(σ : ℝ) * x i| ≤ _
    rw [abs_mul, hσa, one_mul]
    exact norm_le_pi_norm x i
  have hP : ∀ x, P x = x - lam x • cst r := fun _ ↦ rfl
  have hrn : ‖cst r‖ ≤ 2 := by
    have : cst r = p - (p - cst r) := by abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hPn : ∀ x, ‖P x‖ ≤ 3 * ‖x‖ := fun x ↦ by
    rw [hP]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul (hlam x) hrn (norm_nonneg _) (norm_nonneg _)
    linarith
  have hPmem : ∀ x ∈ Dom Z M, ∀ j ∈ J, x j = 0 → P x ∈ Dom (insert i Z) J := by
    intro x hx j hj hxj
    have := Chart.P_mem (hfit 0) (j := j) (by rw [hfaces]; exact hj) hx hxj
    rwa [hfaces] at this
  -- the costs in the other directions
  let c₁ : Fin m → Fin N → ℝ := fun a j ↦ c a j - lam (cst (v a j)) * f p + L * ‖cst (v a j)‖ * e
  have hd : ∀ a j, ∃ d : ℚ, j ∈ J → c₁ a j + δ ≤ d ∧
      (d : ℝ) + lam (cst (v a j)) * b + 3 * δ * ‖P (cst (v a j))‖ ≤ c' a j := by
    intro a j
    by_cases hj : j ∈ J
    · have h1 := hc a j (Finset.mem_of_mem_filter j hj)
      have h2 := hV a j
      have h3 : lam (cst (v a j)) * (b - f p) ≤ V * (δ / 2) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_mul ((hlam _).trans h2) ?_ (abs_nonneg _) (by linarith)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have h4 : 3 * δ * ‖P (cst (v a j))‖ ≤ 3 * δ * (3 * V) :=
        mul_le_mul_of_nonneg_left ((hPn _).trans (by linarith)) (by positivity)
      have h5 : L * ‖cst (v a j)‖ * e ≤ V * (δ / 4) := by
        have := mul_le_mul h2 (hLe.le.trans hγδ) (by positivity) (by linarith)
        linarith
      have h6 : 0 < V * δ := by positivity
      obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show c₁ a j + δ <
        c' a j - lam (cst (v a j)) * b - 3 * δ * ‖P (cst (v a j))‖ by
          simp only [c₁]
          linarith)
      exact ⟨d, fun _ ↦ ⟨hd1.le, by linarith⟩⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose d hd using hd
  -- the certificate in the other directions
  have hcstP : ∀ x : Fin N → ℚ, cst ((χ₀ 0).PQ x) = P (cst x) := (χ₀ 0).cst_PQ
  have hPsum : ∀ (s : Fin m → ℝ) (j : Fin N), ∑ a, s a • P (cst (v a j)) =
      P (∑ a, s a • cst (v a j)) := by
    intro s j
    change _ = (χ₀ 0).Pₗ _
    rw [map_sum]
    simp only [map_smul]
    rfl
  obtain ⟨ψ, hψ, hψW⟩ := IH i hiZ J (Finset.filter_subset _ _) hiJ
    (let ⟨j, hj, h⟩ := hp.2.2; ⟨j, Finset.mem_filter.2 ⟨hj, h⟩⟩)
    (fun a j ↦ (χ₀ 0).PQ (v a j)) c₁ d L δ W hδ0 hL
    (fun a j hj ↦ by
      have h1 := hv a j (Finset.mem_of_mem_filter j hj)
      have h2 : r j = 0 := (hr j).2 (Finset.mem_filter.1 hj).2
      change v a j j - σ * v a j i * r j = 0
      rw [h1, h2]
      ring)
    (fun a j hj k hk ↦ by
      change v a j k - σ * v a j i * r k = 0
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [hri]
        linear_combination (-(v a j k)) * hσ2
      · rw [hvZ a j (Finset.mem_of_mem_filter j hj) k hk, (hr k).2 (hp.1 k hk)]
        ring) hW
    (by
      intro j hj z hz hzj s hs0 hz' hz'j
      simp only [hcstP, hPsum] at hz' hz'j ⊢
      set u := ∑ a, s a • cst (v a j) with hu
      have hjM := Finset.mem_of_mem_filter j hj
      have e1 : z + u - lam u • p = z + P u - lam u • (p - cst r) := by
        rw [hP]
        module
      have hk : ∀ k, r k = 0 ∧ p k = 0 ∨ k = i → (z + u - lam u • p) k = (z + P u) k := by
        intro k hk
        rw [e1]
        rcases hk with ⟨h1, h2⟩ | rfl
        · simp [cst, h1, h2]
        · simp [cst, hri, hσ]
      have hz'' : z + u - lam u • p ∈ Dom (insert i Z) J := by
        refine ⟨fun k hk' ↦ ?_, fun k hk' ↦ ?_, j, hj, ?_⟩
        · rw [hk k ?_]
          · exact hz'.1 k hk'
          · rcases Finset.mem_insert.1 hk' with h | h
            · exact .inr h
            · exact .inl ⟨(hr k).2 (hp.1 k h), hp.1 k h⟩
        · have h0 := (Finset.mem_filter.1 hk').2
          rw [hk k (.inl ⟨(hr k).2 h0, h0⟩)]
          exact hz'.2.1 k hk'
        · have h0 := (Finset.mem_filter.1 hj).2
          rw [hk j (.inl ⟨(hr j).2 h0, h0⟩), hz'j]
      have h1 := blowup_sub_le (C := ∑ a, s a * c a j) hp hf hj (u := u) (t := lam u)
        (fun x hx hxj h h0 hy hyj ↦ by
          have e2 : h • u = ∑ a, (h * s a) • cst (v a j) := by
            rw [hu, Finset.smul_sum]
            simp only [mul_smul]
          have := hs j hjM x hx hxj (fun a ↦ h * s a) (fun a ↦ mul_nonneg h0 (hs0 a))
            (by rw [← e2]; exact hy) (by rw [← e2]; exact hyj)
          rw [← e2] at this
          rwa [Finset.mul_sum, Finset.sum_congr rfl fun a _ ↦ (mul_assoc h (s a) (c a j)).symm])
        hz hz'' hzj (by
          have h0 := (Finset.mem_filter.1 hj).2
          rw [hk j (.inl ⟨(hr j).2 h0, h0⟩), hz'j]) rfl
      have h2 := hW.lip _ hz' _ hz''
      have h3 : ‖z + P u - (z + u - lam u • p)‖ ≤ |lam u| * e := by
        rw [e1, sub_sub_cancel, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hpr (abs_nonneg _)
      have h4 : lam u = ∑ a, s a * lam (cst (v a j)) := by
        change (χ₀ 0).lamₗ u = _
        rw [hu, map_sum]
        simp only [map_smul, smul_eq_mul]
        rfl
      have h5 : |lam u| ≤ ∑ a, s a * ‖cst (v a j)‖ := by
        rw [h4]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hs0 a)]
        exact mul_le_mul_of_nonneg_left (hlam _) (hs0 a)
      have h6 : L * ‖z + P u - (z + u - lam u • p)‖ ≤ ∑ a, s a * (L * ‖cst (v a j)‖ * e) := by
        refine (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h5 he0.le))
          hL).trans_eq ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      have h7 : ∑ a, s a * c₁ a j = ∑ a, s a * c a j - lam u * f p +
          ∑ a, s a * (L * ‖cst (v a j)‖ * e) := by
        rw [h4, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by simp only [c₁]; ring
      rw [h7]
      linarith)
    (fun a j hj ↦ (hd a j hj).1)
  -- the function without its last term
  let B₀ : (Fin N → ℝ) → ℝ := fun x ↦ lam x * b + ψ (P x) + 3 * δ * ‖P x‖
  have hB : ∀ (A : ℕ) x, (χ₀ A).B ψ x = B₀ x + A * max 0 (‖P x‖ - R * lam x) := by
    intro A x
    change lam x * b + ψ (P x) + ((3 * δ : ℚ) : ℝ) * ‖P x‖ + ((A : ℚ) : ℝ) * _ = _
    push_cast
    rfl
  have hinside : ∀ x ∈ Dom Z M, 0 < lam x → ‖P x‖ ≤ R * lam x →
      -(3 * γ) * lam x + δ * ‖P x‖ < B₀ x - f x := by
    intro x hx h0 hxR
    obtain ⟨j, hj, hxj⟩ := hx.2.2
    have hjJ : j ∈ J := by
      rw [← hfaces 0]
      refine Finset.mem_filter.2 ⟨hj, ((hfit 0).faces j hj).resolve_right fun h ↦ ?_⟩
      by_cases hpj : p j = 0
      · have h1 : r j = 0 := (hr j).2 hpj
        change R ≤ r j at h
        rw [h1] at h
        have : (R : ℝ) ≤ 0 := by exact_mod_cast h
        linarith
      · have h1 := hrM j hj hpj
        have h2 := norm_le_pi_norm (P x) j
        have h3 : P x j = x j - lam x * r j := (χ₀ 0).P_apply x j
        rw [h3, hxj, Real.norm_eq_abs, zero_sub, abs_neg] at h2
        have h4 := le_abs_self (lam x * r j)
        nlinarith
    have hz := hPmem x hx j hjJ hxj
    obtain ⟨h1, -⟩ := hψW _ hz
    have hzl : ‖(lam x)⁻¹ • P x‖ ≤ R₁ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]
      nlinarith
    have hz' := dom_smul hz (inv_nonneg.2 h0.le)
    have h2 := hnear _ hz' hzl
    obtain ⟨ρ, hρ, hρm⟩ := exists_radius (i := i) hp
    -- the point `lam x • p + P x`
    have hy : lam x • p + P x ∈ Dom Z M := by
      have hk : ∀ k, r k = 0 → p k = 0 → (lam x • p + P x) k = x k := by
        intro k h1 h2
        have h3 : P x k = x k - lam x * r k := (χ₀ 0).P_apply x k
        simp [h2, h3, h1]
      refine ⟨fun k hk' ↦ ?_, fun k hk' ↦ ?_, j, hj, ?_⟩
      · rw [hk k ((hr k).2 (hp.1 k hk')) (hp.1 k hk')]
        exact hx.1 k hk'
      · by_cases hpk : p k = 0
        · rw [hk k ((hr k).2 hpk) hpk]
          exact hx.2.1 k hk'
        · have h1 := hμp k hk' hpk
          have h2 := norm_le_pi_norm (P x) k
          rw [Real.norm_eq_abs] at h2
          have h3 := neg_abs_le (P x k)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith
      · have h0 := (Finset.mem_filter.1 hjJ).2
        rw [hk j ((hr j).2 h0) h0, hxj]
    have e1 : p + (lam x)⁻¹ • P x = (lam x)⁻¹ • (lam x • p + P x) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
    change _ ≤ f p + W _ + _ at h2
    rw [e1, hf.smul _ hy _ (inv_nonneg.2 h0.le), hW.smul _ hz _ (inv_nonneg.2 h0.le), norm_smul,
      norm_inv, Real.norm_of_nonneg h0.le] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 h0.le
    have e2 : lam x * ((lam x)⁻¹ * f (lam x • p + P x)) = f (lam x • p + P x) := by
      field_simp
    have e3 : lam x * (f p + (lam x)⁻¹ * W (P x) + δ * ((lam x)⁻¹ * ‖P x‖)) =
        lam x * f p + W (P x) + δ * ‖P x‖ := by
      field_simp
    rw [e2, e3] at h3
    have h4 := hf.lip x hx _ hy
    have e4 : x - (lam x • p + P x) = lam x • (cst r - p) := by
      rw [hP]
      module
    rw [e4, norm_smul, Real.norm_of_nonneg h0.le, norm_sub_rev] at h4
    have h5 : L * (lam x * ‖p - cst r‖) ≤ lam x * (L * e) := by
      have := mul_le_mul_of_nonneg_left hpr (mul_nonneg hL h0.le)
      linarith
    have h6 := mul_lt_mul_of_pos_left hLe h0
    have h7 := mul_lt_mul_of_pos_left hb1 h0
    simp only [B₀]
    linarith
  have hlam0 : ∀ x, x ≠ 0 → R * lam x = ‖P x‖ → 0 < lam x := by
    intro x hx h
    by_contra h0
    push Not at h0
    have h1 : ‖P x‖ = 0 := le_antisymm (by rw [← h]; nlinarith) (norm_nonneg _)
    have h2 : lam x = 0 := by
      rw [h1] at h
      exact (mul_eq_zero.1 h).resolve_left hR0.ne'
    have h3 := norm_eq_zero.1 h1
    rw [hP, h2, zero_smul, sub_zero] at h3
    exact hx h3
  have hψc := hψ.homog
  have hB₀h : Homog B₀ := by
    have h := (χ₀ 0).homog_B hψc
    have e : (χ₀ 0).B ψ = B₀ := by
      funext x
      rw [hB]
      simp
    rwa [e] at h
  have hcP : Continuous P := (χ₀ 0).continuous_P
  have hcl : Continuous lam := (χ₀ 0).continuous_lam
  obtain ⟨A, hA⟩ := exists_barrier (D := {x | x ∈ Dom Z M ∧ ‖x‖ = 1} ∩ {x | R * lam x ≤ ‖P x‖})
    (h := fun x ↦ B₀ x - f x) (k := fun x ↦ ‖P x‖ - R * lam x)
    (isCompact_sphere_dom.inter_right (isClosed_le (by fun_prop) (by fun_prop)))
    (hB₀h.cont.continuousOn.sub (hf.continuousOn.mono fun x hx ↦ hx.1.1))
    (by fun_prop) (fun x hx ↦ sub_nonneg.2 hx.2) (fun x hx h ↦ by
      have hx0 : x ≠ 0 := by
        rintro rfl
        simpa using hx.1.2
      have h1 : R * lam x = ‖P x‖ := (sub_eq_zero.1 h).symm
      have h2 := hlam0 x hx0 h1
      have h3 := hinside x hx.1.1 h2 h1.ge
      rw [← h1] at h3
      have h4 : (δ : ℝ) * (R * lam x) = 4 * γ * lam x := by rw [hγ]; ring
      rw [h4] at h3
      have := mul_pos hγ0 h2
      change 0 < B₀ x - f x
      linarith)
  have hBA := (χ₀ A).homog_B hψc
  have hout : ∀ x ∈ Dom Z M, x ≠ 0 → R * lam x ≤ ‖P x‖ → f x < (χ₀ A).B ψ x := by
    intro x hx hx0 hxR
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h1 := hA (‖x‖⁻¹ • x) ⟨⟨dom_smul hx (inv_nonneg.2 hn.le), by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩, by
        change R * (χ₀ 0).lam (‖x‖⁻¹ • x) ≤ ‖(χ₀ 0).P (‖x‖⁻¹ • x)‖
        rw [(χ₀ 0).lam_smul, (χ₀ 0).P_smul, norm_smul, norm_inv, norm_norm]
        have := mul_le_mul_of_nonneg_left hxR (inv_nonneg.2 hn.le)
        change R * (‖x‖⁻¹ * lam x) ≤ ‖x‖⁻¹ * ‖P x‖
        linarith⟩
    have h2 : 0 < (χ₀ A).B ψ (‖x‖⁻¹ • x) - f (‖x‖⁻¹ • x) := by
      rw [hB]
      have := le_max_right 0 (‖P (‖x‖⁻¹ • x)‖ - R * lam (‖x‖⁻¹ • x))
      have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) A)
      linarith
    rw [hBA.smul _ (inv_nonneg.2 hn.le), hf.smul x hx _ (inv_nonneg.2 hn.le), ← mul_sub] at h2
    have := (mul_pos_iff_of_pos_left (inv_pos.2 hn)).1 h2
    linarith
  refine ⟨χ₀ A, d, ψ, hfit A, fun a j hj ↦ ?_, ?_, ?_, hout, fun x hx ↦ ?_⟩
  · rw [hfaces] at hj
    have := (hd a j hj).2
    change (d a j : ℝ) + lam (cst (v a j)) * b + ((3 * δ : ℚ) : ℝ) * ‖P (cst (v a j))‖ ≤ _
    push_cast
    exact this
  · rw [hfaces]
    exact hψ
  · have h1 : lam p = 1 := by
      change (σ : ℝ) * p i = 1
      rw [hσ, hσ2']
    obtain ⟨j, hj, hpj⟩ := hp.2.2
    have hz := hPmem p hp j (Finset.mem_filter.2 ⟨hj, hpj⟩) hpj
    have h2 : P p = p - cst r := by rw [hP, h1, one_smul]
    have h3 : ‖P p‖ ≤ e := by rw [h2]; exact hpr
    have h4 := (hψW _ hz).2
    have h5 := hW.lip _ hz 0 (by simpa using dom_smul hz le_rfl)
    rw [hW.zero hz, sub_zero, sub_zero] at h5
    rw [hB, h1, max_eq_left (by linarith)]
    simp only [B₀, h1]
    have h6 : (L + 3 * δ) * ‖P p‖ ≤ (L + 3 * δ) * e :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  · by_cases hx0 : x = 0
    · subst hx0
      rw [hBA.zero, hf.zero hx]
      simp
    rcases le_or_gt (R * lam x) (‖P x‖) with h | h
    · have := hout x hx hx0 h
      have := mul_nonneg hη.le (norm_nonneg x)
      linarith
    · have h0 : 0 < lam x := by
        have := (norm_nonneg _).trans_lt h
        exact (mul_pos_iff_of_pos_left hR0).1 this
      have h1 := hinside x hx h0 h.le
      rw [hB, max_eq_left (by linarith)]
      have h2 := (le_abs_self _).trans (hlam x)
      have h3 : 3 * γ * lam x ≤ η * ‖x‖ :=
        mul_le_mul (by linarith) h2 h0.le hη.le
      have := mul_nonneg hδ0.le (norm_nonneg (P x))
      linarith

/-- Certificates approximate every function that solves the problem. -/
theorem approx (d : ℕ) : ∀ Z M : Finset (Fin N), Zᶜ.card ≤ d → Disjoint M Z → Approx m Z M := by
  classical
  induction d with
  | zero =>
    intro Z M hd hZM ⟨j, hj⟩
    have hZ : Z = Finset.univ := by
      rw [← Finset.compl_eq_empty_iff, ← Finset.card_eq_zero]
      lia
    exact absurd (hZ ▸ Finset.mem_univ j) (Finset.disjoint_left.1 hZM hj)
  | succ d IH =>
    intro Z M hd hZM hMne v c c' L η f hη hL hv hvZ hf hs hc
    by_cases hb : ∃ j ∈ M, ∀ k, k ≠ j → k ∈ Z
    · obtain ⟨j, hj, hjZ⟩ := hb
      have hM : M = {j} := Finset.eq_singleton_iff_unique_mem.2 ⟨hj, fun k hk ↦ by
        by_contra h
        exact Finset.disjoint_left.1 hZM hk (hjZ k h)⟩
      have hD : ∀ x ∈ Dom Z M, x = 0 := by
        intro x hx
        obtain ⟨j', hj', h0⟩ := hx.2.2
        rw [hM, Finset.mem_singleton] at hj'
        funext k
        by_cases hk : k = j
        · rw [hk, ← hj', h0]
          rfl
        · exact hx.1 k (hjZ k hk)
      have h0 : (0 : Fin N → ℝ) ∈ Dom Z M := ⟨by simp, by simp, j, hj, rfl⟩
      refine ⟨0, .base j hM hjZ fun a ↦ ?_, fun x hx ↦ ?_⟩
      · have hz : cst (v a j) = 0 := by
          funext k
          by_cases hk : k = j
          · simp [cst, hk, hv a j hj]
          · simp [cst, hvZ a j hj k (hjZ k hk)]
        have hsum : ∑ b, (Pi.single a 1 : Fin m → ℝ) b • cst (v b j) = 0 := by
          rw [Finset.sum_eq_single a (fun b _ h ↦ by simp [h]) (by simp), hz, smul_zero]
        have := hs j hj 0 h0 rfl (Pi.single a 1) (fun b ↦ by
          by_cases h : b = a
          · subst h; simp
          · simp [h]) (by rw [hsum, add_zero]; exact h0) (by rw [hsum, add_zero]; rfl)
        rw [hsum, add_zero, sub_self, Finset.sum_eq_single a (fun b _ h ↦ by simp [h]) (by simp),
          Pi.single_eq_same, one_mul] at this
        have h2 := hc a j hj
        exact_mod_cast (show (0 : ℝ) ≤ c' a j by linarith)
      · rw [hD x hx, hf.zero h0]
        simp
    · push Not at hb
      have key : ∀ p : Fin N → ℝ, p ∈ {x | x ∈ Dom Z M ∧ ‖x‖ = 1} → _ := fun p hp ↦
        exists_chart (fun i hi J hJ hiJ ↦ IH _ _ (by
            have h1 : (insert i Z)ᶜ ⊂ Zᶜ := by
              rw [Finset.compl_ssubset_compl]
              exact Finset.ssubset_insert hi
            have := Finset.card_lt_card h1
            lia) (Finset.disjoint_insert_right.2 ⟨hiJ, hZM.mono_left hJ⟩))
          hη hL hv hvZ hf hs hc hp.1 hp.2
      choose χ d' ψ h1 h2 h3 h4 h5 h6 using key
      have hB := fun p hp ↦ (χ p hp).homog_B (h3 p hp).homog
      let U : (Fin N → ℝ) → Set (Fin N → ℝ) := fun p ↦ {x | ∀ hp, (χ p hp).B (ψ p hp) x < f x}
      obtain ⟨t, ht, hcov⟩ := isCompact_sphere_dom.elim_nhdsWithin_subcover U (fun p hp ↦ by
        have a1 : ContinuousWithinAt f {x | x ∈ Dom Z M ∧ ‖x‖ = 1} p :=
          (hf.continuousOn p hp.1).mono fun x hx ↦ hx.1
        filter_upwards [((hB p hp).cont.continuousAt.continuousWithinAt).eventually_lt a1
          (h4 p hp)] with x hx _ using hx)
      obtain ⟨j, hj⟩ := hMne
      obtain ⟨k, hk, hkZ⟩ := hb j hj
      have hek : (Pi.single k 1 : Fin N → ℝ) ∈ {x | x ∈ Dom Z M ∧ ‖x‖ = 1} := by
        refine ⟨⟨fun l hl ↦ ?_, fun l _ ↦ ?_, j, hj, ?_⟩, ?_⟩
        · refine Pi.single_eq_of_ne ?_ _
          rintro rfl
          exact hkZ hl
        · by_cases h : l = k
          · subst h
            rw [Pi.single_eq_same]
            exact zero_le_one
          · rw [Pi.single_eq_of_ne h]
        · exact Pi.single_eq_of_ne hk.symm _
        · rw [Pi.norm_single, norm_one]
      have hcov' : ∀ x ∈ {x | x ∈ Dom Z M ∧ ‖x‖ = 1}, ∃ q ∈ t, x ∈ U q := fun x hx ↦ by
        simpa using hcov hx
      obtain ⟨q₀, hq₀, -⟩ := hcov' _ hek
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem hq₀)
      let e := (t.equivFinOfCardEq hn).symm
      have he : ∀ l, (e l : Fin N → ℝ) ∈ {x | x ∈ Dom Z M ∧ ‖x‖ = 1} := fun l ↦ ht _ (e l).2
      have hlt : ∀ x ∈ Dom Z M, x ≠ 0 → ∃ l, (χ _ (he l)).B (ψ _ (he l)) x < f x := by
        intro x hx hx0
        have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
        obtain ⟨q, hq, hxq⟩ := hcov' (‖x‖⁻¹ • x) ⟨dom_smul hx (inv_nonneg.2 hn.le), by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
        obtain ⟨l, hl⟩ := e.surjective ⟨q, hq⟩
        have hl' : (e l : Fin N → ℝ) = q := by rw [hl]
        subst hl'
        refine ⟨l, ?_⟩
        have := hxq (he l)
        rw [(hB _ (he l)).smul _ (inv_nonneg.2 hn.le), hf.smul x hx _ (inv_nonneg.2 hn.le)] at this
        exact lt_of_mul_lt_mul_left this (inv_nonneg.2 hn.le)
      refine ⟨_, .step hb n (fun l ↦ χ _ (he l)) (fun l ↦ h1 _ _) (fun l ↦ d' _ (he l))
        (fun l ↦ h2 _ _) (fun l ↦ ψ _ (he l)) (fun l ↦ h3 _ _) fun x hx hx0 l ↦ ?_,
        fun x hx ↦ ⟨Finset.le_inf' _ _ fun l _ ↦ h6 _ _ x hx, ?_⟩⟩
      · refine or_iff_not_imp_left.2 fun h ↦ ?_
        obtain ⟨l', hl'⟩ := hlt x hx hx0
        exact ⟨l', hl'.trans (h5 _ (he l) x hx hx0 (not_lt.1 h))⟩
      · by_cases hx0 : x = 0
        · subst hx0
          rw [hf.zero hx]
          exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans (hB _ (he 0)).zero.le
        · obtain ⟨l, hl⟩ := hlt x hx hx0
          exact (Finset.inf'_le _ (Finset.mem_univ l)).trans hl.le

end

end Steering
