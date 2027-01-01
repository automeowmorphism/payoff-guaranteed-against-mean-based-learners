module

public import Mathlib

/-!
# Certificates for upper bounds

A certificate is a function that is built from charts. We show that it grows along every step at
most by the cost of the step.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace Steering

variable {m N : ℕ}

/-- A rational vector as a real one. -/
def cst (x : Fin N → ℚ) : Fin N → ℝ := fun k ↦ x k

/-- Vectors with coordinates zero in `Z`, nonnegative in `M`, and zero somewhere in `M`. -/
def Dom (Z M : Finset (Fin N)) : Set (Fin N → ℝ) :=
  {x | (∀ k ∈ Z, x k = 0) ∧ (∀ k ∈ M, 0 ≤ x k) ∧ ∃ j ∈ M, x j = 0}

/-- The function `g` grows along every step in a region `j ∈ M` at most by the cost of the step. -/
def Solves (Z M : Finset (Fin N)) (v : Fin m → Fin N → Fin N → ℝ) (c : Fin m → Fin N → ℝ)
    (g : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ j ∈ M, ∀ x ∈ Dom Z M, x j = 0 → ∀ s : Fin m → ℝ, (∀ a, 0 ≤ s a) →
    x + ∑ a, s a • v a j ∈ Dom Z M → (x + ∑ a, s a • v a j) j = 0 →
    g (x + ∑ a, s a • v a j) - g x ≤ ∑ a, s a * c a j

/-- A chart: a rational ray through `r`, and numbers that describe a function near the ray. -/
structure Chart (N : ℕ) where
  i : Fin N
  σ : ℚ
  r : Fin N → ℚ
  b : ℚ
  R : ℚ
  τ : ℚ
  A : ℚ

namespace Chart

variable (χ : Chart N)

/-- The coordinate along the ray. -/
def lam (x : Fin N → ℝ) : ℝ := χ.σ * x χ.i

/-- The projection along the ray. -/
def P (x : Fin N → ℝ) : Fin N → ℝ := x - χ.lam x • cst χ.r

/-- The projection of a rational vector. -/
def PQ (x : Fin N → ℚ) : Fin N → ℚ := fun k ↦ x k - χ.σ * x χ.i * χ.r k

/-- The function of the chart, for a function `ψ` in the other directions. -/
def B (ψ : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  χ.lam x * χ.b + ψ (χ.P x) + χ.τ * ‖χ.P x‖ + χ.A * max 0 (‖χ.P x‖ - χ.R * χ.lam x)

/-- The conditions on a chart. -/
structure Fits (Z M : Finset (Fin N)) : Prop where
  sq : χ.σ * χ.σ = 1
  ray : χ.r χ.i = χ.σ
  new : χ.i ∉ Z
  zero : ∀ k ∈ Z, χ.r k = 0
  faces : ∀ j ∈ M, χ.r j = 0 ∨ χ.R ≤ χ.r j
  R_pos : 0 < χ.R
  τ_nonneg : 0 ≤ χ.τ
  A_nonneg : 0 ≤ χ.A

/-- The faces that contain the ray. -/
def faces (M : Finset (Fin N)) : Finset (Fin N) := M.filter fun j ↦ χ.r j = 0

theorem cst_PQ (x : Fin N → ℚ) : cst (χ.PQ x) = χ.P (cst x) := by
  ext k
  simp [cst, PQ, P, lam]

theorem lam_add (x y : Fin N → ℝ) : χ.lam (x + y) = χ.lam x + χ.lam y := by
  simp [lam, mul_add]

theorem lam_smul (t : ℝ) (x : Fin N → ℝ) : χ.lam (t • x) = t * χ.lam x := by
  simp [lam]
  ring

theorem P_add (x y : Fin N → ℝ) : χ.P (x + y) = χ.P x + χ.P y := by
  ext k
  simp [P, lam_add]
  ring

theorem P_smul (t : ℝ) (x : Fin N → ℝ) : χ.P (t • x) = t • χ.P x := by
  ext k
  simp [P, lam_smul]
  ring

/-- The projection as a linear map. -/
def Pₗ : (Fin N → ℝ) →ₗ[ℝ] Fin N → ℝ where
  toFun := χ.P
  map_add' := χ.P_add
  map_smul' := χ.P_smul

/-- The coordinate along the ray as a linear map. -/
def lamₗ : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun := χ.lam
  map_add' := χ.lam_add
  map_smul' := χ.lam_smul

theorem continuous_lam : Continuous χ.lam := χ.lamₗ.continuous_of_finiteDimensional

theorem continuous_P : Continuous χ.P := χ.Pₗ.continuous_of_finiteDimensional

theorem P_apply (x : Fin N → ℝ) (k : Fin N) : χ.P x k = x k - χ.lam x * χ.r k := by
  simp [P, cst]

variable {χ} in
theorem P_mem {Z M : Finset (Fin N)} (h : χ.Fits Z M) {x : Fin N → ℝ} {j : Fin N}
    (hj : j ∈ χ.faces M) (hx : x ∈ Dom Z M) (hxj : x j = 0) :
    χ.P x ∈ Dom (insert χ.i Z) (χ.faces M) := by
  have hr : ∀ k ∈ χ.faces M, χ.P x k = x k := fun k hk ↦ by
    simp [P_apply, (Finset.mem_filter.1 hk).2]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, j, hj, by rw [hr j hj, hxj]⟩
  · rcases Finset.mem_insert.1 hk with rfl | hk
    · have h1 : ((χ.σ * χ.σ : ℚ) : ℝ) = 1 := by rw [h.sq]; simp
      push_cast at h1
      rw [P_apply, lam, h.ray]
      linear_combination (-(x χ.i)) * h1
    · simp [P_apply, h.zero k hk, hx.1 k hk]
  · rw [hr k hk]
    exact hx.2.1 k (Finset.mem_of_mem_filter k hk)

end Chart

/-- Continuous and positively homogeneous functions. -/
structure Homog (g : (Fin N → ℝ) → ℝ) : Prop where
  cont : Continuous g
  smul : ∀ t : ℝ, 0 ≤ t → ∀ x, g (t • x) = t * g x

theorem Homog.zero {g : (Fin N → ℝ) → ℝ} (h : Homog g) : g 0 = 0 := by
  simpa using h.smul 0 le_rfl 0

theorem Chart.homog_B (χ : Chart N) {ψ : (Fin N → ℝ) → ℝ} (h : Homog ψ) : Homog (χ.B ψ) where
  cont := by
    have h1 := χ.continuous_lam
    have h2 := χ.continuous_P
    have h3 := h.cont
    unfold Chart.B
    fun_prop
  smul t ht x := by
    simp only [Chart.B, χ.lam_smul, χ.P_smul, h.smul t ht, norm_smul, Real.norm_of_nonneg ht]
    have : max 0 (t * ‖χ.P x‖ - χ.R * (t * χ.lam x)) =
        t * max 0 (‖χ.P x‖ - χ.R * χ.lam x) := by
      rw [mul_max_of_nonneg _ _ ht]
      ring_nf
    rw [this]
    ring

/-- The certificates for the vectors `v` and the costs `c`. A step takes a minimum over charts. The
last condition says that a chart whose value is the minimum at `x` contains `x`. -/
inductive Cert : (Z M : Finset (Fin N)) → (v : Fin m → Fin N → Fin N → ℚ) →
    (c : Fin m → Fin N → ℚ) → ((Fin N → ℝ) → ℝ) → Prop
  | base {Z M v c} (j : Fin N) (hM : M = {j}) (hZ : ∀ k, k ≠ j → k ∈ Z) (hc : ∀ a, 0 ≤ c a j) :
      Cert Z M v c 0
  | step {Z M v c} (hM : ∀ j ∈ M, ∃ k, k ≠ j ∧ k ∉ Z) (n : ℕ) (χ : Fin (n + 1) → Chart N)
      (hχ : ∀ l, (χ l).Fits Z M) (c' : Fin (n + 1) → Fin m → Fin N → ℚ)
      (hc : ∀ l a, ∀ j ∈ (χ l).faces M, (c' l a j : ℝ) + (χ l).lam (cst (v a j)) * (χ l).b +
        (χ l).τ * ‖(χ l).P (cst (v a j))‖ ≤ c a j)
      (ψ : Fin (n + 1) → (Fin N → ℝ) → ℝ)
      (h : ∀ l, Cert (insert (χ l).i Z) ((χ l).faces M) (fun a j ↦ (χ l).PQ (v a j)) (c' l) (ψ l))
      (hmin : ∀ x ∈ Dom Z M, x ≠ 0 → ∀ l, ‖(χ l).P x‖ < (χ l).R * (χ l).lam x ∨
        ∃ l', (χ l').B (ψ l') x < (χ l).B (ψ l) x) :
      Cert Z M v c fun x ↦ Finset.univ.inf' Finset.univ_nonempty fun l ↦ (χ l).B (ψ l) x

theorem Cert.homog {Z M : Finset (Fin N)} {v : Fin m → Fin N → Fin N → ℚ}
    {c : Fin m → Fin N → ℚ} {g : (Fin N → ℝ) → ℝ} (h : Cert Z M v c g) : Homog g := by
  induction h with
  | base => exact ⟨continuous_const, by simp⟩
  | step hM n χ hχ c' hc ψ h hmin ih =>
    have hB := fun l ↦ (χ l).homog_B (ih l)
    refine ⟨Continuous.finset_inf'_apply _ fun l _ ↦ (hB l).cont, fun t ht x ↦ ?_⟩
    simp only [(hB _).smul t ht]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun l hl ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le _ hl) ht)
    obtain ⟨l, hl, e⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (n + 1)))
      fun l ↦ (χ l).B (ψ l) x
    rw [e]
    exact Finset.inf'_le _ hl

/-! ## Correctness -/

/-- The points of `Dom Z M` with coordinate `j` zero. -/
def Face (Z M : Finset (Fin N)) (j : Fin N) : Set (Fin N → ℝ) := {x | x ∈ Dom Z M ∧ x j = 0}

theorem face_eq {Z M : Finset (Fin N)} {j : Fin N} (hj : j ∈ M) :
    Face Z M j = {x | (∀ k ∈ Z, x k = 0) ∧ (∀ k ∈ M, 0 ≤ x k) ∧ x j = 0} := by
  ext x
  exact ⟨fun h ↦ ⟨h.1.1, h.1.2.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.1, j, hj, h.2.2⟩, h.2.2⟩⟩

theorem face_segment {Z M : Finset (Fin N)} {j : Fin N} (hj : j ∈ M) {x v : Fin N → ℝ}
    (hx : x ∈ Face Z M j) (hy : x + v ∈ Face Z M j) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    x + t • v ∈ Face Z M j := by
  rw [face_eq hj] at *
  have e : ∀ k, (x + t • v) k = (1 - t) * x k + t * (x + v) k := fun k ↦ by
    simp
    ring
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rw [e, hx.1 k hk, hy.1 k hk]; ring
  · rw [e]
    have h2 := mul_nonneg (sub_nonneg.2 h1) (hx.2.1 k hk)
    have h3 := mul_nonneg h0 (hy.2.1 k hk)
    linarith
  · rw [e, hx.2.2, hy.2.2]; ring

theorem face_smul {Z M : Finset (Fin N)} {j : Fin N} (hj : j ∈ M) {x : Fin N → ℝ}
    (hx : x ∈ Face Z M j) {t : ℝ} (h0 : 0 ≤ t) : t • x ∈ Face Z M j := by
  rw [face_eq hj] at *
  refine ⟨fun k hk ↦ by simp [hx.1 k hk], fun k hk ↦ mul_nonneg h0 (hx.2.1 k hk),
    by simp [hx.2.2]⟩

/-- A bound for short steps away from zero gives the bound for all steps. -/
theorem global_of_local {Z M : Finset (Fin N)} {j : Fin N} (hj : j ∈ M)
    (hM : ∃ k, k ≠ j ∧ k ∉ Z) {g : (Fin N → ℝ) → ℝ} (hg : Homog g) {v : Fin N → ℝ} {C : ℝ}
    (hloc : ∀ x ∈ Face Z M j, x ≠ 0 → (∀ᶠ h in 𝓝[>] (0 : ℝ), x + h • v ∈ Face Z M j) →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), g (x + h • v) - g x ≤ h * C)
    {x : Fin N → ℝ} (hx : x ∈ Face Z M j) (hy : x + v ∈ Face Z M j) : g (x + v) - g x ≤ C := by
  -- segments that avoid zero
  have avoid : ∀ x : Fin N → ℝ, ∀ T : ℝ, 0 ≤ T → x ∈ Face Z M j → x + T • v ∈ Face Z M j →
      (∀ t ∈ Icc 0 T, x + t • v ≠ 0) → g (x + T • v) - g x ≤ T * C := by
    intro x T hT hx hy h0
    have hseg : ∀ t ∈ Icc 0 T, x + t • v ∈ Face Z M j := by
      intro t ht
      rcases hT.eq_or_lt with rfl | hT'
      · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
        exact hy
      have := face_segment hj hx hy (div_nonneg ht.1 hT) ((div_le_one hT').2 ht.2)
      rwa [smul_smul, div_mul_cancel₀ _ hT'.ne'] at this
    have hcl : IsClosed ({t : ℝ | g (x + t • v) - g x ≤ t * C} ∩ Icc 0 T) := by
      refine IsClosed.inter (isClosed_le ?_ (by fun_prop)) isClosed_Icc
      have := hg.cont
      fun_prop
    have := hcl.Icc_subset_of_forall_mem_nhdsWithin (by simp) (fun t ht ↦ ?_)
    · exact this (right_mem_Icc.2 hT)
    · obtain ⟨ht, ht0, htT⟩ := ht
      have h1 := hloc (x + t • v) (hseg t ⟨ht0, htT.le⟩) (h0 t ⟨ht0, htT.le⟩) (by
        filter_upwards [Ioc_mem_nhdsGT (sub_pos.2 htT)] with h hh
        have := hseg (t + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩
        rwa [add_smul, ← add_assoc] at this)
      have h2 : Tendsto (fun u ↦ u - t) (𝓝[>] t) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun u : ℝ ↦ u - t) (𝓝 t) (𝓝 (t - t)) := Continuous.tendsto (by fun_prop) t
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact sub_pos.2 (mem_Ioi.1 hu)
      filter_upwards [h2.eventually h1] with u hu
      rw [add_assoc, ← add_smul, add_sub_cancel] at hu
      change g (x + t • v) - g x ≤ t * C at ht
      linarith
  by_cases h0 : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ≠ 0
  · simpa using avoid x 1 zero_le_one hx (by simpa using hy) h0
  push Not at h0
  obtain ⟨t, ht, h0⟩ := h0
  have hxt : x = -(t • v) := eq_neg_of_add_eq_zero_left h0
  by_cases hv : v = 0
  · subst hv
    have hx0 : x = 0 := by simpa using hxt
    subst hx0
    obtain ⟨k, hkj, hkZ⟩ := hM
    have hk : (Pi.single k 1 : Fin N → ℝ) ∈ Face Z M j := by
      rw [face_eq hj]
      refine ⟨fun l hl ↦ ?_, fun l _ ↦ ?_, ?_⟩
      · exact Pi.single_eq_of_ne (by rintro rfl; exact hkZ hl) _
      · rw [Pi.single_apply]
        split_ifs <;> norm_num
      · exact Pi.single_eq_of_ne hkj.symm _
    have hne : (Pi.single k 1 : Fin N → ℝ) ≠ 0 := by simp
    simpa using avoid _ 1 zero_le_one hk (by simpa using hk) (by simp)
  -- from `x` to `x / 2` and from `y / 2` to `y`
  have hz : (0 : Fin N → ℝ) ∈ Face Z M j := by simpa using face_smul hj hx le_rfl
  have h1 : -g x ≤ t * C := by
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp only [zero_smul, neg_zero] at hxt
      simp [hxt, hg.zero]
    have e : x + (t / 2) • v = (1 / 2 : ℝ) • x := by
      rw [hxt]
      module
    have := avoid x (t / 2) (by positivity) hx (by rw [e]; exact face_smul hj hx (by norm_num))
      (fun u hu h ↦ ?_)
    · rw [e, hg.smul _ (by norm_num)] at this
      linarith
    · have : (u - t) • v = 0 := by rw [← h, hxt]; module
      rcases smul_eq_zero.1 this with h | h
      · have := hu.2
        linarith
      · exact hv h
  have h2 : g (x + v) ≤ (1 - t) * C := by
    have e0 : x + v = (1 - t) • v := by rw [hxt]; module
    rcases ht.2.eq_or_lt with rfl | ht1
    · rw [e0]
      simp [hg.zero]
    have e : (1 / 2 : ℝ) • (x + v) + ((1 - t) / 2) • v = x + v := by
      rw [e0]
      module
    have := avoid ((1 / 2 : ℝ) • (x + v)) ((1 - t) / 2) (by linarith)
      (face_smul hj hy (by norm_num)) (by rw [e]; exact hy) (fun u hu h ↦ ?_)
    · rw [e, hg.smul _ (by norm_num)] at this
      linarith
    · have : ((1 - t) / 2 + u) • v = 0 := by rw [← h, e0]; module
      rcases smul_eq_zero.1 this with h | h
      · have := hu.1
        linarith
      · exact hv h
  linarith

theorem Cert.solves {Z M : Finset (Fin N)} {v : Fin m → Fin N → Fin N → ℚ}
    {c : Fin m → Fin N → ℚ} {g : (Fin N → ℝ) → ℝ} (h : Cert Z M v c g) :
    Solves Z M (fun a j ↦ cst (v a j)) (fun a j ↦ c a j) g := by
  induction h with
  | base j hM hZ hc =>
    subst hM
    intro j' hj' x _ _ s hs _ _
    obtain rfl := Finset.mem_singleton.1 hj'
    simp only [Pi.zero_apply, sub_zero]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hs a) (by exact_mod_cast hc a)
  | @step Z M v c hM n χ hχ c' hc ψ h hmin ih =>
    have hg := (Cert.step hM n χ hχ c' hc ψ h hmin).homog
    intro j hj x hx hxj s hs hy hyj
    refine global_of_local hj (hM j hj) hg (fun x hx hx0 hev ↦ ?_) ⟨hx, hxj⟩ ⟨hy, hyj⟩
    set u := ∑ a, s a • cst (v a j) with hu
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (n + 1)))
      fun l ↦ (χ l).B (ψ l) x
    have hle : ∀ l', (χ l).B (ψ l) x ≤ (χ l').B (ψ l') x := fun l' ↦ by
      rw [← hl]
      exact Finset.inf'_le _ (Finset.mem_univ l')
    have hin : ‖(χ l).P x‖ < (χ l).R * (χ l).lam x := by
      rcases hmin x hx.1 hx0 l with h | ⟨l', h⟩
      · exact h
      · exact absurd (hle l') (not_le.2 h)
    have hf := hχ l
    have hR : (0 : ℝ) < (χ l).R := by exact_mod_cast hf.R_pos
    have hlam : 0 < (χ l).lam x := by
      have := (norm_nonneg _).trans_lt hin
      exact (mul_pos_iff_of_pos_left hR).1 this
    have hjf : j ∈ (χ l).faces M := by
      refine Finset.mem_filter.2 ⟨hj, (hf.faces j hj).resolve_right fun h ↦ ?_⟩
      have h : ((χ l).R : ℝ) ≤ (χ l).r j := by exact_mod_cast h
      have h1 := norm_le_pi_norm ((χ l).P x) j
      rw [(χ l).P_apply, hx.2, Real.norm_eq_abs] at h1
      have h2 := le_abs_self (-(0 - (χ l).lam x * (χ l).r j))
      rw [abs_neg] at h2
      nlinarith
    have hcont : Tendsto (fun h : ℝ ↦ x + h • u) (𝓝[>] 0) (𝓝 x) := by
      have : Tendsto (fun h : ℝ ↦ x + h • u) (𝓝 0) (𝓝 (x + (0 : ℝ) • u)) := by
        exact (Continuous.tendsto (by fun_prop) _)
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hopen : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖(χ l).P (x + h • u)‖ < (χ l).R * (χ l).lam (x + h • u) := by
      exact hcont.eventually (((χ l).continuous_P.norm.tendsto x).eventually_lt
        ((continuous_const.mul (χ l).continuous_lam).tendsto x) hin)
    filter_upwards [hopen, hev, self_mem_nhdsWithin] with h hh hxh h0
    have h0 : 0 < h := h0
    have h1 := ih l j hjf ((χ l).P x) (Chart.P_mem hf hjf hx.1 hx.2) (by
      rw [(χ l).P_apply, hx.2, (Finset.mem_filter.1 hjf).2]; simp) (fun a ↦ h * s a)
      (fun a ↦ mul_nonneg h0.le (hs a))
    have e : (χ l).P x + ∑ a, (h * s a) • cst ((χ l).PQ (v a j)) = (χ l).P (x + h • u) := by
      simp only [(χ l).cst_PQ, mul_smul, ← Finset.smul_sum]
      rw [(χ l).P_add, (χ l).P_smul, hu]
      congr 2
      change _ = (χ l).Pₗ _
      rw [map_sum]
      simp only [map_smul]
      rfl
    rw [e] at h1
    have h1 := h1 (Chart.P_mem hf hjf hxh.1 hxh.2) (by
      rw [(χ l).P_apply, hxh.2, (Finset.mem_filter.1 hjf).2]; simp)
    have h2 : Finset.univ.inf' Finset.univ_nonempty (fun l ↦ (χ l).B (ψ l) (x + h • u)) ≤
        (χ l).B (ψ l) (x + h • u) := Finset.inf'_le _ (Finset.mem_univ l)
    have h3 : ‖(χ l).P (x + h • u)‖ ≤
        ‖(χ l).P x‖ + ∑ a, (h * s a) * ‖(χ l).P (cst (v a j))‖ := by
      rw [← e]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [norm_smul, (χ l).cst_PQ, Real.norm_of_nonneg (mul_nonneg h0.le (hs a))]
    have h4 : (χ l).lam (x + h • u) = (χ l).lam x + ∑ a, (h * s a) * (χ l).lam (cst (v a j)) := by
      rw [(χ l).lam_add, (χ l).lam_smul, hu]
      change _ + h * (χ l).lamₗ _ = _
      rw [map_sum, Finset.mul_sum]
      simp only [map_smul, smul_eq_mul, mul_assoc]
      rfl
    have h5 : ∑ a, (h * s a) * (c' l a j : ℝ) + (∑ a, (h * s a) * (χ l).lam (cst (v a j))) * (χ l).b
        + (χ l).τ * ∑ a, (h * s a) * ‖(χ l).P (cst (v a j))‖ ≤ h * ∑ a, s a * (c a j : ℝ) := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have := mul_le_mul_of_nonneg_left (hc l a j hjf) (mul_nonneg h0.le (hs a))
      linarith
    have hτ : (0 : ℝ) ≤ (χ l).τ := by exact_mod_cast hf.τ_nonneg
    have h6 := mul_le_mul_of_nonneg_left h3 hτ
    rw [hl]
    refine (sub_le_sub_right h2 _).trans ?_
    rw [Chart.B, Chart.B, max_eq_left (by linarith), max_eq_left (by linarith), h4]
    linarith

end Steering
