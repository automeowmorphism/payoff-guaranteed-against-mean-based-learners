module

public import Steering.Cert

/-!
# Removing the radial direction

For a homogeneous function `f` and a point `p`, the upper derivatives of `f` at `p` form a
homogeneous function in one dimension less, which bounds `f` near `p`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace Steering

variable {N : ℕ} {Z M : Finset (Fin N)}

/-- Lipschitz and positively homogeneous functions on `Dom Z M`. -/
structure Nice (Z M : Finset (Fin N)) (L : ℝ) (f : (Fin N → ℝ) → ℝ) : Prop where
  lip : ∀ x ∈ Dom Z M, ∀ y ∈ Dom Z M, f x - f y ≤ L * ‖x - y‖
  smul : ∀ x ∈ Dom Z M, ∀ t : ℝ, 0 ≤ t → f (t • x) = t * f x

theorem dom_smul {x : Fin N → ℝ} (h : x ∈ Dom Z M) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ Dom Z M :=
  let ⟨j, hj, h0⟩ := h.2.2
  ⟨fun k hk ↦ by simp [h.1 k hk], fun k hk ↦ mul_nonneg ht (h.2.1 k hk), j, hj, by simp [h0]⟩

theorem isClosed_dom : IsClosed (Dom Z M) := by
  have : Dom Z M = (⋂ k ∈ Z, {x | x k = 0}) ∩ (⋂ k ∈ M, {x | 0 ≤ x k}) ∩
      ⋃ j ∈ M, {x | x j = 0} := by
    ext x
    simp [Dom, and_assoc]
  rw [this]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_biInter fun k _ ↦ isClosed_eq (continuous_apply k) continuous_const
  · exact isClosed_biInter fun k _ ↦ isClosed_le continuous_const (continuous_apply k)
  · exact isClosed_biUnion_finset fun k _ ↦ isClosed_eq (continuous_apply k) continuous_const

theorem isCompact_sphere_dom : IsCompact {x | x ∈ Dom Z M ∧ ‖x‖ = 1} := by
  have : {x | x ∈ Dom Z M ∧ ‖x‖ = 1} = Metric.sphere 0 1 ∩ Dom Z M := by
    ext x
    simp [and_comm]
  rw [this]
  exact (isCompact_sphere _ _).inter_right isClosed_dom

theorem Nice.abs_le {L : ℝ} {f : (Fin N → ℝ) → ℝ} (h : Nice Z M L f) {x y : Fin N → ℝ}
    (hx : x ∈ Dom Z M) (hy : y ∈ Dom Z M) : |f x - f y| ≤ L * ‖x - y‖ := by
  have h1 := h.lip x hx y hy
  have h2 := h.lip y hy x hx
  rw [norm_sub_rev] at h2
  exact _root_.abs_le.2 ⟨by linarith, h1⟩

theorem Nice.continuousOn {L : ℝ} {f : (Fin N → ℝ) → ℝ} (h : Nice Z M L f) :
    ContinuousOn f (Dom Z M) := by
  refine LipschitzOnWith.continuousOn (K := L.toNNReal) (LipschitzOnWith.of_dist_le_mul ?_)
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
  exact (h.abs_le hx hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L)
    (norm_nonneg _))

theorem Nice.zero {L : ℝ} {f : (Fin N → ℝ) → ℝ} (h : Nice Z M L f) {x : Fin N → ℝ}
    (hx : x ∈ Dom Z M) : f 0 = 0 := by
  simpa using h.smul x hx 0 le_rfl

/-- The coordinates in `M` that vanish at `p`. -/
def zeros (M : Finset (Fin N)) (p : Fin N → ℝ) : Finset (Fin N) := M.filter fun j ↦ p j = 0

/-- The difference quotients at `p`. -/
def quot (f : (Fin N → ℝ) → ℝ) (p z : Fin N → ℝ) (h : ℝ) : ℝ := (f (p + h • z) - f p) / h

/-- The upper derivative at `p`. -/
def blowup (f : (Fin N → ℝ) → ℝ) (p z : Fin N → ℝ) : ℝ :=
  limsup (quot f p z) (𝓝[>] 0)

section

variable {L : ℝ} {f : (Fin N → ℝ) → ℝ} {p : Fin N → ℝ} {i : Fin N}

theorem exists_radius (hp : p ∈ Dom Z M) : ∃ ρ > 0, ∀ z ∈ Dom (insert i Z) (zeros M p),
    ‖z‖ ≤ ρ → p + z ∈ Dom Z M := by
  obtain ⟨ρ, hρ, h⟩ : ∃ ρ > 0, ∀ k ∈ M, p k ≠ 0 → ρ ≤ p k := by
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
        · have := (hp.2.1 a (hs (Finset.mem_insert_self _ _))).lt_of_ne' ha
          refine ⟨min ρ (p a), lt_min hρ this, fun k hk hk0 ↦ ?_⟩
          rcases Finset.mem_insert.1 hk with rfl | hk
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (h k hk hk0)
    exact this M subset_rfl
  refine ⟨ρ, hρ, fun z hz hzρ ↦ ?_⟩
  obtain ⟨j, hj, hj0⟩ := hz.2.2
  have hj' := Finset.mem_filter.1 hj
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, j, hj'.1, by simp [hj'.2, hj0]⟩
  · simp [hp.1 k hk, hz.1 k (Finset.mem_insert_of_mem hk)]
  · by_cases hk0 : p k = 0
    · simpa [hk0] using hz.2.1 k (Finset.mem_filter.2 ⟨hk, hk0⟩)
    · have h1 := h k hk hk0
      have h2 := (norm_le_pi_norm z k).trans hzρ
      have h3 := neg_abs_le (z k)
      rw [Real.norm_eq_abs] at h2
      simp only [Pi.add_apply]
      linarith

theorem eventually_mem (hp : p ∈ Dom Z M) {z : Fin N → ℝ}
    (hz : z ∈ Dom (insert i Z) (zeros M p)) : ∀ᶠ h in 𝓝[>] (0 : ℝ), p + h • z ∈ Dom Z M := by
  obtain ⟨ρ, hρ, H⟩ := exists_radius (i := i) hp
  have h1 : Tendsto (fun h : ℝ ↦ ‖h • z‖) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ ↦ ‖h • z‖) (𝓝 0) (𝓝 ‖(0 : ℝ) • z‖) :=
      Continuous.tendsto (by fun_prop) _
    rw [zero_smul, norm_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually_lt_const hρ, self_mem_nhdsWithin] with h hh h0
  exact H _ (dom_smul hz (le_of_lt h0)) hh.le

theorem quot_sub_le (hf : Nice Z M L f) {z z' : Fin N → ℝ} {h : ℝ} (h0 : 0 < h)
    (hz : p + h • z ∈ Dom Z M) (hz' : p + h • z' ∈ Dom Z M) :
    quot f p z h - quot f p z' h ≤ L * ‖z - z'‖ := by
  have := hf.lip _ hz _ hz'
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg h0.le] at this
  rw [quot, quot, ← sub_div, div_le_iff₀ h0]
  linarith

theorem abs_quot_le (hp : p ∈ Dom Z M) (hf : Nice Z M L f) {z : Fin N → ℝ}
    (hz : z ∈ Dom (insert i Z) (zeros M p)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), |quot f p z h| ≤ L * ‖z‖ := by
  filter_upwards [eventually_mem hp hz, self_mem_nhdsWithin] with h hh h0
  have h1 := quot_sub_le hf (z' := 0) h0 hh (by simpa using hp)
  have h2 := quot_sub_le hf (z := 0) h0 (by simpa using hp) hh
  have h3 : quot f p 0 h = 0 := by simp [quot]
  rw [h3, sub_zero] at h1
  rw [h3, zero_sub, zero_sub, norm_neg] at h2
  rw [sub_zero] at h1
  exact abs_le.2 ⟨by linarith, h1⟩

theorem quot_lt (hp : p ∈ Dom Z M) (hf : Nice Z M L f) {z : Fin N → ℝ}
    (hz : z ∈ Dom (insert i Z) (zeros M p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), quot f p z h < blowup f p z + ε :=
  eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε)
    ⟨L * ‖z‖, by
      rw [eventually_map]
      filter_upwards [abs_quot_le hp hf hz] with h hh using (abs_le.1 hh).2⟩

theorem blowup_le (hp : p ∈ Dom Z M) (hf : Nice Z M L f) {z : Fin N → ℝ}
    (hz : z ∈ Dom (insert i Z) (zeros M p)) {K : ℝ}
    (h : ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), quot f p z h ≤ K + ε) : blowup f p z ≤ K := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine limsup_le_of_le ?_ (h ε hε)
  refine IsBoundedUnder.isCoboundedUnder_le ⟨-(L * ‖z‖), ?_⟩
  rw [eventually_map]
  filter_upwards [abs_quot_le hp hf hz] with h hh using (abs_le.1 hh).1

theorem blowup_smul_le (hp : p ∈ Dom Z M) (hf : Nice Z M L f) {z : Fin N → ℝ}
    (hz : z ∈ Dom (insert i Z) (zeros M p)) {t : ℝ} (ht : 0 < t) :
    blowup f p (t • z) ≤ t * blowup f p z := by
  refine blowup_le hp hf (dom_smul hz ht.le) fun ε hε ↦ ?_
  have h1 : Tendsto (fun h : ℝ ↦ h * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun h : ℝ ↦ h * t) (𝓝 0) (𝓝 (0 * t)) := Continuous.tendsto (by fun_prop) _
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h h0 using mul_pos h0 ht
  filter_upwards [h1.eventually (quot_lt hp hf hz (div_pos hε ht)),
    self_mem_nhdsWithin] with h hh h0
  have h0 : 0 < h := h0
  have e : quot f p (t • z) h = t * quot f p z (h * t) := by
    rw [quot, quot, smul_smul]
    field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_left hh.le ht.le
  rwa [mul_add, mul_div_cancel₀ _ ht.ne'] at this

theorem nice_blowup (hp : p ∈ Dom Z M) (hf : Nice Z M L f) :
    Nice (insert i Z) (zeros M p) L (blowup f p) where
  lip z hz z' hz' := by
    rw [sub_le_iff_le_add]
    refine blowup_le hp hf hz fun ε hε ↦ ?_
    filter_upwards [quot_lt hp hf hz' hε, eventually_mem hp hz, eventually_mem hp hz',
      self_mem_nhdsWithin] with h h1 h2 h3 h0
    have := quot_sub_le hf h0 h2 h3
    linarith
  smul z hz t ht := by
    rcases ht.eq_or_lt with rfl | ht
    · have : quot f p 0 = fun _ ↦ 0 := by
        funext h
        simp [quot]
      simp [blowup, this]
    refine le_antisymm (blowup_smul_le hp hf hz ht) ?_
    have := blowup_smul_le hp hf (dom_smul hz ht.le) (inv_pos.2 ht)
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
    have := mul_le_mul_of_nonneg_left this ht.le
    rwa [mul_inv_cancel_left₀ ht.ne'] at this

/-- The bound for the growth of `f` along a direction gives one for the upper derivatives. -/
theorem blowup_sub_le (hp : p ∈ Dom Z M) (hf : Nice Z M L f) {j : Fin N} {u : Fin N → ℝ}
    {C t : ℝ} (hj : j ∈ zeros M p)
    (hC : ∀ x ∈ Dom Z M, x j = 0 → ∀ h : ℝ, 0 ≤ h → x + h • u ∈ Dom Z M → (x + h • u) j = 0 →
      f (x + h • u) - f x ≤ h * C)
    {z z' : Fin N → ℝ} (hz : z ∈ Dom (insert i Z) (zeros M p))
    (hz' : z' ∈ Dom (insert i Z) (zeros M p)) (hzj : z j = 0) (hz'j : z' j = 0)
    (e : z' = z + u - t • p) : blowup f p z' - blowup f p z ≤ C - t * f p := by
  rw [sub_le_iff_le_add]
  refine blowup_le hp hf hz' fun ε hε ↦ ?_
  have h1 : Tendsto (fun h : ℝ ↦ h / (1 - h * t)) (𝓝[>] 0) (𝓝[>] 0) := by
    have hd : Tendsto (fun h : ℝ ↦ 1 - h * t) (𝓝 0) (𝓝 1) := by
      have : Tendsto (fun h : ℝ ↦ 1 - h * t) (𝓝 0) (𝓝 (1 - 0 * t)) :=
        Continuous.tendsto (by fun_prop) _
      simpa using this
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun h : ℝ ↦ h / (1 - h * t)) (𝓝 0) (𝓝 (0 / 1)) :=
        tendsto_id.div hd one_ne_zero
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        (hd.mono_left nhdsWithin_le_nhds).eventually_const_lt zero_lt_one] with h h0 h2
      exact div_pos h0 h2
  have hd : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < 1 - h * t := by
    have : Tendsto (fun h : ℝ ↦ 1 - h * t) (𝓝 0) (𝓝 (1 - 0 * t)) :=
      Continuous.tendsto (by fun_prop) _
    rw [zero_mul, sub_zero] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually_const_lt zero_lt_one
  have hpj := (Finset.mem_filter.1 hj).2
  filter_upwards [h1.eventually (quot_lt hp hf hz hε), h1.eventually (eventually_mem hp hz), hd,
    eventually_mem hp hz', self_mem_nhdsWithin] with h h2 h3 h4 h5 h0
  have h0 : 0 < h := h0
  have hx := dom_smul h3 h4.le
  have e1 : (1 - h * t) • (p + (h / (1 - h * t)) • z) + h • u = p + h • z' := by
    rw [e, smul_add, smul_smul, mul_div_cancel₀ _ h4.ne']
    module
  have h6 := hC _ hx (by simp [hpj, hzj]) h h0.le (by rw [e1]; exact h5)
    (by rw [e1]; simp [hpj, hz'j])
  rw [e1, hf.smul _ h3 _ h4.le] at h6
  have h7 : f (p + (h / (1 - h * t)) • z) - f p =
      quot f p z (h / (1 - h * t)) * (h / (1 - h * t)) := by
    rw [quot, div_mul_cancel₀ _ (div_pos h0 h4).ne']
  have h8 : (1 - h * t) * (f (p + (h / (1 - h * t)) • z) - f p) =
      h * quot f p z (h / (1 - h * t)) := by
    rw [h7]
    field_simp
  have h9 : quot f p z' h * h = f (p + h • z') - f p := by
    rw [quot, div_mul_cancel₀ _ h0.ne']
  have h10 := mul_le_mul_of_nonneg_left h2.le h0.le
  refine le_of_mul_le_mul_right ?_ h0
  rw [h9]
  linarith

/-- Near `p` the function is bounded by its upper derivative, up to a small relative error. -/
theorem le_blowup (hp : p ∈ Dom Z M) (hf : Nice Z M L f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > 0, ∀ z ∈ Dom (insert i Z) (zeros M p), ‖z‖ ≤ R →
      f (p + z) ≤ f p + blowup f p z + δ * ‖z‖ := by
  obtain ⟨ρ, hρ, hmem⟩ := exists_radius (i := i) hp
  have hW := nice_blowup (i := i) hp hf
  set S := {z | z ∈ Dom (insert i Z) (zeros M p) ∧ ‖z‖ = 1}
  have key : ∃ R > 0, R ≤ ρ ∧ ∀ z ∈ S, z ∈ S → ∀ h, 0 < h → h ≤ R →
      quot f p z h ≤ blowup f p z + δ := by
    refine isCompact_sphere_dom.induction_on
      (p := fun s ↦ ∃ R > 0, R ≤ ρ ∧ ∀ z ∈ s, z ∈ S → ∀ h, 0 < h → h ≤ R →
        quot f p z h ≤ blowup f p z + δ) ⟨ρ, hρ, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨R, h0, h1, h⟩
      exact ⟨R, h0, h1, fun z hz ↦ h z (hst hz)⟩
    · rintro s t ⟨R, h0, h1, h⟩ ⟨R', h0', h1', h'⟩
      refine ⟨min R R', lt_min h0 h0', (min_le_left _ _).trans h1, ?_⟩
      rintro z (hz | hz) hzS k hk hk'
      · exact h z hz hzS k hk (hk'.trans (min_le_left _ _))
      · exact h' z hz hzS k hk (hk'.trans (min_le_right _ _))
    · intro z hz
      have hr : 0 < δ / (3 * (|L| + 1)) := by positivity
      obtain ⟨R, hR0, hR⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1
        (quot_lt hp hf hz.1 (by positivity : 0 < δ / 3))
      refine ⟨Metric.ball z (δ / (3 * (|L| + 1))), mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds _ hr), min R ρ, lt_min hR0 hρ, min_le_right _ _, ?_⟩
      intro z' hz' hz'S h h0 hh
      have h1 : quot f p z h < blowup f p z + δ / 3 := hR ⟨h0, hh.trans (min_le_left _ _)⟩
      have hn : ∀ y ∈ S, p + h • y ∈ Dom Z M := fun y hy ↦ by
        refine hmem _ (dom_smul hy.1 h0.le) ?_
        rw [norm_smul, hy.2, mul_one, Real.norm_of_nonneg h0.le]
        exact hh.trans (min_le_right _ _)
      have h2 := quot_sub_le hf h0 (hn z' hz'S) (hn z hz)
      have h3 := hW.lip z hz.1 z' hz'S.1
      have h4 : L * ‖z' - z‖ ≤ δ / 3 := by
        rw [Metric.mem_ball, dist_eq_norm] at hz'
        calc L * ‖z' - z‖ ≤ (|L| + 1) * (δ / (3 * (|L| + 1))) := by
              refine mul_le_mul ?_ hz'.le (norm_nonneg _) (by positivity)
              linarith [le_abs_self L]
          _ = δ / 3 := by field_simp
      rw [norm_sub_rev] at h3
      linarith
  obtain ⟨R, h0, -, h⟩ := key
  refine ⟨R, h0, fun z hz hzR ↦ ?_⟩
  rcases (norm_nonneg z).eq_or_lt with h1 | h1
  · have : z = 0 := norm_eq_zero.1 h1.symm
    subst this
    simp [hW.zero hz]
  have h2 : ‖z‖⁻¹ • z ∈ S := ⟨dom_smul hz (inv_nonneg.2 h1.le), by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']⟩
  have h3 := h _ h2 h2 ‖z‖ h1 hzR
  rw [hW.smul _ hz _ (inv_nonneg.2 h1.le), quot, smul_smul, mul_inv_cancel₀ h1.ne', one_smul,
    div_le_iff₀ h1, add_mul, mul_comm _ (blowup f p z), mul_assoc, inv_mul_cancel₀ h1.ne',
    mul_one] at h3
  linarith

end

end Steering
