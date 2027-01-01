module

public import Steering.Lip
public import Steering.Blowup

/-!
# The grid test

A strict condition on the unit sphere holds exactly when it holds on some fine grid with room to
spare. The conditions of a certificate can be confirmed by a search in this way.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Steering

variable {n : ℕ}

/-! ## Grids -/

/-- Every point with coordinates in `{-K, …, K} / K` passes the test `T`. -/
def Grid (n K : ℕ) (T : List ℚ → Prop) : Prop :=
  0 < K ∧ ∀ u < (2 * K + 1) ^ (n + 1), ∃ x : List ℚ,
    (∀ k < n + 1, x.getD k 0 * K = ((u / (2 * K + 1) ^ k % (2 * K + 1) : ℕ) : ℚ) - K) ∧ T x

theorem Grid.sound {K : ℕ} {T : List ℚ → Prop} (h : Grid n K T) (z : Fin (n + 1) → ℤ)
    (hz : ∀ k, |z k| ≤ K) : ∃ x, (∀ k, pt n x k * K = z k) ∧ T x := by
  have hz' : ∀ k, (z k + K).toNat < 2 * K + 1 := fun k ↦ by
    have := abs_le.1 (hz k)
    lia
  let d : Fin (n + 1) → Fin (2 * K + 1) := fun k ↦ ⟨(z k + K).toNat, hz' k⟩
  obtain ⟨x, hx, hT⟩ := h.2 _ (finFunctionFinEquiv d).2
  refine ⟨x, fun k ↦ ?_, hT⟩
  have h1 := hx k k.2
  have h2 : (finFunctionFinEquiv d : ℕ) / (2 * K + 1) ^ (k : ℕ) % (2 * K + 1) =
      (z k + K).toNat := congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply d) k)
  rw [h2] at h1
  have h3 : (((z k + K).toNat : ℕ) : ℤ) = z k + K := Int.toNat_of_nonneg (by
    have := abs_le.1 (hz k)
    lia)
  have h4 : (((z k + K).toNat : ℕ) : ℚ) = z k + K := by exact_mod_cast h3
  rw [h4, add_sub_cancel_right] at h1
  exact h1

theorem Grid.of_forall {K : ℕ} {T : List ℚ → Prop} (hK : 0 < K) (h : ∀ x, T x) : Grid n K T := by
  refine ⟨hK, fun u _ ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_pt (n := n)
    fun k ↦ (((u / (2 * K + 1) ^ (k : ℕ) % (2 * K + 1) : ℕ) : ℚ) - K) / K
  refine ⟨x, fun k hk ↦ ?_, h x⟩
  have := congrFun hx ⟨k, hk⟩
  change x.getD k 0 = _ at this
  rw [this, div_mul_cancel₀ _ (by exact_mod_cast hK.ne')]

theorem Search.grid {α : Type*} [Primcodable α] {n K : α → ℕ} {T : α → List ℚ → Prop}
    (hn : Computable n) (hK : Computable K) (hT : Search fun p : α × List ℚ ↦ T p.1 p.2) :
    Search fun a ↦ Grid (n a) (K a) (T a) := by
  have hT' : Search fun p : (α × ℕ) × List ℚ ↦ T p.1.1 p.2 :=
    hT.comp (f := fun p : (α × ℕ) × List ℚ ↦ (p.1.1, p.2)) (by fun_prop)
  unfold Grid
  refine Search.and (Dcd.search (by dcd)) (Search.all (by fun_prop) (Search.ex (Search.and ?_ hT')))
  exact Dcd.search (by dcd)

/-- Some grid point in the domain is close. -/
theorem exists_near {Z M : Finset (Fin (n + 1))} {x : Fin (n + 1) → ℝ} (hx : x ∈ Dom Z M)
    (h1 : ‖x‖ = 1) {K : ℕ} (hK : 0 < K) : ∃ z : Fin (n + 1) → ℤ, (∀ k, |z k| ≤ K) ∧
      (fun k ↦ (z k : ℝ) / K) ∈ Dom Z M ∧ ‖fun k ↦ (z k : ℝ) / K‖ = 1 ∧
      ‖x - fun k ↦ (z k : ℝ) / K‖ ≤ 1 / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ex : ∀ t : ℝ, |t| ≤ 1 → ∃ z : ℤ, |z| ≤ K ∧ (0 ≤ t → 0 ≤ (z : ℝ) / K) ∧
      |t - z / K| ≤ 1 / K ∧ |(z : ℝ) / K| ≤ |t| ∧ (t = 0 → (z : ℝ) / K = 0) ∧
      (|t| = 1 → (z : ℝ) / K = t) := by
    have pos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ z : ℤ, 0 ≤ z ∧ z ≤ K ∧ (z : ℝ) / K ≤ t ∧
        t - z / K ≤ 1 / K ∧ (t = 1 → (z : ℝ) / K = 1) := by
      intro t h0 h1
      have e : t = t * K / K := by field_simp
      refine ⟨⌊t * K⌋, Int.floor_nonneg.2 (by positivity), ?_, ?_, ?_, ?_⟩
      · have : (⌊t * K⌋ : ℝ) ≤ K := (Int.floor_le _).trans (by nlinarith)
        exact_mod_cast this
      · rw [div_le_iff₀ hK']
        exact Int.floor_le _
      · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hK']
        linarith [Int.lt_floor_add_one (t * K)]
      · rintro rfl
        simp [hK'.ne']
    intro t ht
    rcases le_total 0 t with h | h
    · obtain ⟨z, a, b, c, d, e⟩ := pos t h ((le_abs_self t).trans ht)
      have h0 : (0 : ℝ) ≤ z / K := by positivity
      refine ⟨z, abs_le.2 ⟨by lia, b⟩, fun _ ↦ h0, ?_, ?_, ?_, ?_⟩
      · rwa [abs_of_nonneg (by linarith)]
      · rwa [abs_of_nonneg h0, abs_of_nonneg h]
      · rintro rfl
        exact le_antisymm c h0
      · intro h'
        rw [abs_of_nonneg h] at h'
        rw [e h', h']
    · obtain ⟨z, a, b, c, d, e⟩ := pos (-t) (by linarith) ((neg_le_abs t).trans ht)
      have h0 : (0 : ℝ) ≤ z / K := by positivity
      have e1 : ((-z : ℤ) : ℝ) / K = -(z / K) := by push_cast; ring
      refine ⟨-z, by rw [abs_neg]; exact abs_le.2 ⟨by lia, b⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e1]
      · intro h'
        linarith
      · rw [abs_le]
        exact ⟨by linarith, by linarith [div_pos one_pos hK']⟩
      · rwa [abs_neg, abs_of_nonneg h0, abs_of_nonpos h]
      · rintro rfl
        linarith
      · intro h'
        rw [abs_of_nonpos h] at h'
        rw [e h']
        linarith
  have hxk : ∀ k, |x k| ≤ 1 := fun k ↦ h1 ▸ norm_le_pi_norm x k
  choose z a b c d e f using fun k ↦ ex (x k) (hxk k)
  refine ⟨z, a, ?_, ?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 c⟩
  · obtain ⟨h2, h3, j, hj, h4⟩ := hx
    exact ⟨fun k hk ↦ e k (h2 k hk), fun k hk ↦ b k (h3 k hk), j, hj, e j h4⟩
  · refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ (d k).trans (hxk k)) ?_
    obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ |x i|
    have hi1 : |x i| = 1 := le_antisymm (hxk i) (by
      rw [← h1]
      exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hi)
    have h2 := norm_le_pi_norm (fun k ↦ (z k : ℝ) / K) i
    rwa [f i hi1, Real.norm_eq_abs, hi1] at h2

/-- A condition that holds near every point with some room holds everywhere with the same room. -/
theorem exists_room {E : Type*} [TopologicalSpace E] {D : Set E} (hD : IsCompact D)
    {Q : ℝ → E → Prop} (hQ : ∀ e e' x, e' ≤ e → Q e x → Q e' x)
    (h : ∀ x ∈ D, ∃ e > 0, ∀ᶠ y in 𝓝[D] x, Q e y) : ∃ e > 0, ∀ x ∈ D, Q e x := by
  refine hD.induction_on (p := fun s ↦ ∃ e > 0, ∀ x ∈ s, Q e x) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨e, he, h⟩
    exact ⟨e, he, fun x hx ↦ h x (hst hx)⟩
  · rintro s t ⟨e, he, h⟩ ⟨e', he', h'⟩
    refine ⟨min e e', lt_min he he', ?_⟩
    rintro x (hx | hx)
    · exact hQ _ _ _ (min_le_left _ _) (h x hx)
    · exact hQ _ _ _ (min_le_right _ _) (h' x hx)
  · intro x hx
    obtain ⟨e, he, h⟩ := h x hx
    exact ⟨_, h, e, he, fun y hy ↦ hy⟩

/-! ## The domain at rational points -/

/-- The set of indices with entry one. -/
def sel (n : ℕ) (z : List ℕ) : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ z.getD k 0 = 1

theorem mem_sel {z : List ℕ} {k : Fin (n + 1)} : k ∈ sel n z ↔ z.getD k 0 = 1 := by simp [sel]

theorem exists_sel (Z : Finset (Fin (n + 1))) : ∃ z, sel n z = Z := by
  classical
  refine ⟨List.ofFn fun k ↦ if k ∈ Z then 1 else 0, ?_⟩
  ext k
  rw [mem_sel, List.getD_eq_getElem _ _ (by simpa using k.2)]
  simp [-List.ofFn_succ]

/-- The point is in the domain and has norm one. -/
def OnSph (n : ℕ) (z s : List ℕ) (x : List ℚ) : Prop :=
  ((∀ k < n + 1, z.getD k 0 = 1 → x.getD k 0 = 0) ∧ (∀ k < n + 1, s.getD k 0 = 1 → 0 ≤ x.getD k 0) ∧
    ∃ j < n + 1, s.getD j 0 = 1 ∧ x.getD j 0 = 0) ∧ maxAbs (n + 1) (fun k ↦ x.getD k 0) = 1

theorem onSph_iff {z s : List ℕ} {x : List ℚ} : OnSph n z s x ↔
    cst (pt n x) ∈ Dom (sel n z) (sel n s) ∧ ‖cst (pt n x)‖ = 1 := by
  rw [norm_pt]
  refine and_congr (and_congr ?_ (and_congr ?_ ?_)) (by norm_cast)
  · simp only [mem_sel, cst, pt, Rat.cast_eq_zero, Fin.forall_iff]
  · simp only [mem_sel, cst, pt, Rat.cast_nonneg, Fin.forall_iff]
  · simp only [mem_sel, cst, pt, Rat.cast_eq_zero, Fin.exists_iff]
    simp only [exists_prop]

/-- The conclusion of a grid test for all points of the sphere. -/
theorem Grid.sph {K : ℕ} {z s : List ℕ} {T : List ℚ → Prop}
    (h : Grid n K fun x ↦ OnSph n z s x → T x) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ Dom (sel n z) (sel n s)) (h1 : ‖x‖ = 1) :
    ∃ y, T y ∧ ‖x - cst (pt n y)‖ ≤ 1 / K := by
  have hK : (0 : ℝ) < K := by exact_mod_cast h.1
  obtain ⟨u, a, b, c, d⟩ := exists_near hx h1 h.1
  obtain ⟨y, hy, hT⟩ := h.sound u a
  have e : cst (pt n y) = fun k ↦ (u k : ℝ) / K := by
    ext k
    have : (pt n y k : ℝ) * K = u k := by exact_mod_cast hy k
    rw [← this, mul_div_cancel_right₀ _ hK.ne']
    rfl
  rw [← e] at b c d
  exact ⟨y, hT (onSph_iff.2 ⟨b, c⟩), d⟩

/-! ## The minimum condition -/

/-- The minimum condition with room `e`. -/
def MinCond (n t : ℕ) (e : ℝ) (x : Fin (n + 1) → ℝ) : Prop :=
  ∀ l < len t, ‖(chartOf n (kid t l).1).P x‖ + e <
      (chartOf n (kid t l).1).R * (chartOf n (kid t l).1).lam x ∨
    ∃ l' < len t, fnB n t l' x + e < fnB n t l x

/-- The minimum condition at a rational point, as a search sees it. -/
def MinQ (n t : ℕ) (e : ℚ) (x : List ℚ) : Prop :=
  ∀ l < len t, maxAbs (n + 1) (projQ n (kid t l).1 x) + e <
      (kid t l).1.2.2.2.1 * lamQ n (kid t l).1 x ∨
    ∃ l' < len t, ∃ q q' : ℚ, ValB ((((n, t), x), q'), l') ∧ ValB ((((n, t), x), q), l) ∧ q' + e < q

theorem exists_valueB (n t l : ℕ) (x : List ℚ) : ∃ q : ℚ, fnB n t l (cst (pt n x)) = q := by
  obtain ⟨y, hy⟩ := exists_proj (n := n) (kid t l).1 x
  obtain ⟨q, hq⟩ := exists_value n (kid t l).2 y
  rw [cst_pt_eq hy] at hq
  exact ⟨_, B_pt _ _ hq⟩

theorem minQ_iff {t : ℕ} {e : ℚ} {x : List ℚ} : MinQ n t e x ↔ MinCond n t e (cst (pt n x)) := by
  refine forall₂_congr fun l _ ↦ or_congr ?_ (exists_congr fun l' ↦ and_congr_right fun _ ↦ ?_)
  · rw [norm_P_pt, lam_pt]
    change _ ↔ _ < ((kid t l).1.2.2.2.1 : ℝ) * _
    norm_cast
  · obtain ⟨q, hq⟩ := exists_valueB n t l x
    obtain ⟨q', hq'⟩ := exists_valueB n t l' x
    constructor
    · rintro ⟨r, r', h', h, H⟩
      change fnB n t l' (cst (pt n x)) = r' at h'
      change fnB n t l (cst (pt n x)) = r at h
      rw [h, h']
      exact_mod_cast H
    · intro H
      rw [hq, hq'] at H
      exact ⟨q, q', hq', hq, by exact_mod_cast H⟩

/-- A search can confirm the minimum condition. -/
def MinOK (n t : ℕ) (z s : List ℕ) : Prop :=
  ∃ (L e : ℚ) (K : ℕ), LipC ((n, t), L) ∧ 2 * L ≤ e * K ∧
    Grid n K fun x ↦ OnSph n z s x → MinQ n t e x

theorem MinOK.sound {t : ℕ} {z s : List ℕ} (h : MinOK n t z s) :
    ∀ x ∈ Dom (sel n z) (sel n s), x ≠ 0 → MinCond n t 0 x := by
  obtain ⟨L, e, K, hL, he, hg⟩ := h
  obtain ⟨hL0, -, hL⟩ := hL.ok
  have hK : (0 : ℝ) < K := by exact_mod_cast hg.1
  have he' : 2 * (L : ℝ) ≤ e * K := by exact_mod_cast he
  have key : ∀ x ∈ Dom (sel n z) (sel n s), ‖x‖ = 1 → MinCond n t 0 x := by
    intro x hx h1
    obtain ⟨y, hy, hd⟩ := hg.sph hx h1
    rw [minQ_iff] at hy
    have h2 : 2 * (L * ‖x - cst (pt n y)‖) ≤ e := by
      have := mul_le_mul_of_nonneg_left hd hL0
      have h3 : 2 * (L * (1 / K : ℝ)) ≤ e := by
        rw [← mul_div_assoc, mul_one, ← mul_div_assoc, div_le_iff₀ hK]
        exact he'
      linarith
    have h0 : 0 ≤ L * ‖x - cst (pt n y)‖ := mul_nonneg hL0 (norm_nonneg _)
    intro l hl
    rw [add_zero]
    refine (hy l hl).imp (fun h ↦ ?_) ?_
    · have := (hL l hl).2 x (cst (pt n y))
      dsimp only at this
      linarith
    · rintro ⟨l', hl', h⟩
      refine ⟨l', hl', ?_⟩
      have h3 := (hL l hl).1 (cst (pt n y)) x
      have h4 := (hL l' hl').1 x (cst (pt n y))
      rw [norm_sub_rev] at h3
      linarith
  intro x hx hx0
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have := key (‖x‖⁻¹ • x) (dom_smul hx (inv_nonneg.2 hn.le)) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  intro l hl
  refine (this l hl).imp (fun h ↦ ?_) ?_
  · rw [Chart.lam_smul, Chart.P_smul, norm_smul, norm_inv, norm_norm, add_zero, mul_left_comm] at h
    rw [add_zero]
    exact lt_of_mul_lt_mul_left h (inv_nonneg.2 hn.le)
  · rintro ⟨l', hl', h⟩
    refine ⟨l', hl', ?_⟩
    rw [(homog_fnB n t l').smul _ (inv_nonneg.2 hn.le),
      (homog_fnB n t l).smul _ (inv_nonneg.2 hn.le), add_zero] at h
    rw [add_zero]
    exact lt_of_mul_lt_mul_left h (inv_nonneg.2 hn.le)

theorem MinCond.exists_room {t : ℕ} {Z M : Finset (Fin (n + 1))}
    (h : ∀ x ∈ Dom Z M, x ≠ 0 → MinCond n t 0 x) :
    ∃ e > 0, ∀ x ∈ {x | x ∈ Dom Z M ∧ ‖x‖ = 1}, MinCond n t e x := by
  refine Steering.exists_room isCompact_sphere_dom (fun e e' x he h l hl ↦ ?_) fun x hx ↦ ?_
  · refine (h l hl).imp (fun h ↦ by linarith) ?_
    rintro ⟨l', hl', h⟩
    exact ⟨l', hl', by linarith⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simpa using hx.2
    have key : ∀ l < len t, ∃ e > 0, ∀ᶠ y in 𝓝 x,
        ‖(chartOf n (kid t l).1).P y‖ + e <
          (chartOf n (kid t l).1).R * (chartOf n (kid t l).1).lam y ∨
        ∃ l' < len t, fnB n t l' y + e < fnB n t l y := by
      intro l hl
      have hP := (chartOf n (kid t l).1).continuous_P
      have hl' := (chartOf n (kid t l).1).continuous_lam
      rcases h x hx.1 hx0 l hl with h | ⟨l', hl', h⟩
      · obtain ⟨e, he, he'⟩ := exists_between (sub_pos.2 h)
        refine ⟨e, he, ?_⟩
        have hc : Continuous fun y ↦ ‖(chartOf n (kid t l).1).P y‖ + e := by fun_prop
        filter_upwards [(hc.tendsto x).eventually_lt
          ((by fun_prop : Continuous fun y ↦ (chartOf n (kid t l).1).R *
            (chartOf n (kid t l).1).lam y).tendsto x) (by linarith)] with y hy using .inl hy
      · obtain ⟨e, he, he'⟩ := exists_between (sub_pos.2 h)
        refine ⟨e, he, ?_⟩
        filter_upwards [((((homog_fnB n t l').cont.add continuous_const).tendsto x)).eventually_lt
          ((homog_fnB n t l).cont.tendsto x) (by linarith : fnB n t l' x + e < _)] with y hy
          using .inr ⟨l', hl', hy⟩
    have fin : ∀ k ≤ len t, ∃ e > 0, ∀ᶠ y in 𝓝 x, ∀ l < k,
        ‖(chartOf n (kid t l).1).P y‖ + e <
          (chartOf n (kid t l).1).R * (chartOf n (kid t l).1).lam y ∨
        ∃ l' < len t, fnB n t l' y + e < fnB n t l y := by
      intro k
      induction k with
      | zero => exact fun _ ↦ ⟨1, one_pos, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨e, he, h⟩ := ih (by lia)
        obtain ⟨e', he', h'⟩ := key k (by lia)
        refine ⟨min e e', lt_min he he', ?_⟩
        filter_upwards [h, h'] with y h h'
        have h1 := min_le_left e e'
        have h2 := min_le_right e e'
        refine Nat.forall_lt_succ_right.2 ⟨fun l hl ↦ (h l hl).imp (fun h ↦ by linarith) ?_,
          h'.imp (fun h ↦ by linarith) ?_⟩ <;>
        · rintro ⟨l', hl', h⟩
          exact ⟨l', hl', by linarith⟩
    obtain ⟨e, he, h⟩ := fin _ le_rfl
    exact ⟨e, he, mem_nhdsWithin_of_mem_nhds h⟩

theorem MinOK.complete {t : ℕ} {z s : List ℕ}
    (h : ∀ x ∈ Dom (sel n z) (sel n s), x ≠ 0 → MinCond n t 0 x) : MinOK n t z s := by
  obtain ⟨e, he, H⟩ := MinCond.exists_room h
  obtain ⟨L, hL⟩ := exists_lipC n t
  obtain ⟨e', h0, h1⟩ := exists_rat_btwn he
  have h0' : 0 < e' := by exact_mod_cast h0
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * L / e')
  have hL0 : 0 ≤ L := by exact_mod_cast hL.ok.1
  have hK0 : 0 < K := by
    have : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
    exact_mod_cast this
  rw [div_lt_iff₀ h0'] at hK
  refine ⟨L, e', K, hL, by linarith, .of_forall hK0 fun x hx ↦ minQ_iff.2 fun l hl ↦ ?_⟩
  refine (H _ (onSph_iff.1 hx) l hl).imp (fun h ↦ by linarith) ?_
  rintro ⟨l', hl', h⟩
  exact ⟨l', hl', by linarith⟩

/-! ## The lower bound for the function -/

/-- A search can confirm that the function is above `-c ‖x‖`. -/
def LowOK (n t : ℕ) (z s : List ℕ) (c : ℚ) : Prop :=
  ∃ (L e : ℚ) (K : ℕ), LipC ((n, t), L) ∧ L ≤ e * K ∧
    Grid n K fun x ↦ OnSph n z s x → ∃ q : ℚ, Val (((n, t), x), q) ∧ e < q + c

theorem LowOK.sound {t : ℕ} {z s : List ℕ} {c : ℚ} (h : LowOK n t z s c) :
    ∀ x ∈ Dom (sel n z) (sel n s), -(c * ‖x‖) ≤ fn n t x := by
  obtain ⟨L, e, K, hL, he, hg⟩ := h
  obtain ⟨hL0, hL, -⟩ := hL.ok
  have hK : (0 : ℝ) < K := by exact_mod_cast hg.1
  have he' : (L : ℝ) ≤ e * K := by exact_mod_cast he
  have key : ∀ x ∈ Dom (sel n z) (sel n s), ‖x‖ = 1 → -(c : ℝ) < fn n t x := by
    intro x hx h1
    obtain ⟨y, ⟨q, hq, hy⟩, hd⟩ := hg.sph hx h1
    change fn n t (cst (pt n y)) = q at hq
    have hy' : (e : ℝ) < q + c := by exact_mod_cast hy
    have h2 : L * ‖x - cst (pt n y)‖ ≤ e := by
      have := mul_le_mul_of_nonneg_left hd hL0
      have h3 : L * (1 / K : ℝ) ≤ e := by
        rw [← mul_div_assoc, mul_one, div_le_iff₀ hK]
        exact he'
      linarith
    have := hL (cst (pt n y)) x
    rw [norm_sub_rev] at this
    linarith
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    rw [(homog_fn n t).zero]
    simp
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have := key (‖x‖⁻¹ • x) (dom_smul hx (inv_nonneg.2 hn.le)) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  rw [(homog_fn n t).smul _ (inv_nonneg.2 hn.le), inv_mul_eq_div, lt_div_iff₀ hn] at this
  linarith

theorem LowOK.complete {t : ℕ} {z s : List ℕ} {c : ℚ}
    (h : ∀ x ∈ Dom (sel n z) (sel n s), x ≠ 0 → -(c * ‖x‖) < fn n t x) : LowOK n t z s c := by
  obtain ⟨e, he, H⟩ := exists_room (Q := fun e x ↦ e < fn n t x + c)
    (isCompact_sphere_dom (Z := sel n z) (M := sel n s)) (fun e e' x h h' ↦ h.trans_lt h')
    fun x hx ↦ by
      have h1 := h x hx.1 (by rintro rfl; simpa using hx.2)
      rw [hx.2, mul_one] at h1
      obtain ⟨e, he, he'⟩ := exists_between (by linarith : 0 < fn n t x + c)
      exact ⟨e, he, mem_nhdsWithin_of_mem_nhds
        ((((homog_fn n t).cont.add continuous_const).tendsto x).eventually_const_lt he')⟩
  obtain ⟨L, hL⟩ := exists_lipC n t
  obtain ⟨e', h0, h1⟩ := exists_rat_btwn he
  have h0' : 0 < e' := by exact_mod_cast h0
  obtain ⟨K, hK⟩ := exists_nat_gt (L / e')
  have hL0 : 0 ≤ L := by exact_mod_cast hL.ok.1
  have hK0 : 0 < K := by
    have : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
    exact_mod_cast this
  rw [div_lt_iff₀ h0'] at hK
  refine ⟨L, e', K, hL, by linarith, .of_forall hK0 fun x hx ↦ ?_⟩
  obtain ⟨q, hq⟩ := exists_value n t x
  have := h1.trans (H _ (onSph_iff.1 hx))
  rw [hq] at this
  exact ⟨q, hq, by exact_mod_cast this⟩

/-! ## Searches -/

section

variable {α : Type*} [Primcodable α]

attribute [local irreducible] Computable

theorem dcd_onSph {n : α → ℕ} {z s : α → List ℕ} {x : α → List ℚ} (hn : Computable n)
    (hz : Computable z) (hs : Computable s) (hx : Computable x) :
    Dcd fun a ↦ OnSph (n a) (z a) (s a) (x a) := by
  unfold OnSph
  dcd

theorem search_minQ : Search fun p : ((ℕ × ℕ) × ℚ) × List ℚ ↦ MinQ p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  unfold MinQ
  srch using search_valB

theorem search_minOK : Search fun p : ((ℕ × ℕ) × List ℕ) × List ℕ ↦
    MinOK p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  unfold MinOK
  refine Search.ex (Search.ex (Search.ex (Search.and ?_ (Search.and ?_ (Search.grid ?_ ?_
    (Search.imp ?_ ?_))))))
  · exact search_lip.comp (f := fun p : ((((((ℕ × ℕ) × List ℕ) × List ℕ) × ℚ) × ℚ) × ℕ) ↦
      ((p.1.1.1.1.1.1, p.1.1.1.1.1.2), p.1.1.2)) (by fun_prop)
  · srch
  · fun_prop
  · fun_prop
  · exact dcd_onSph (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact search_minQ.comp (f := fun p : ((((((ℕ × ℕ) × List ℕ) × List ℕ) × ℚ) × ℚ) × ℕ) × List ℚ ↦
      (((p.1.1.1.1.1.1.1, p.1.1.1.1.1.1.2), p.1.1.2), p.2)) (by fun_prop)

theorem search_lowOK : Search fun p : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℚ ↦
    LowOK p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 := by
  unfold LowOK
  refine Search.ex (Search.ex (Search.ex (Search.and ?_ (Search.and ?_ (Search.grid ?_ ?_
    (Search.imp ?_ ?_))))))
  · exact search_lip.comp (f := fun p : (((((((ℕ × ℕ) × List ℕ) × List ℕ) × ℚ) × ℚ) × ℚ) × ℕ) ↦
      ((p.1.1.1.1.1.1.1, p.1.1.1.1.1.1.2), p.1.1.2)) (by fun_prop)
  · srch
  · fun_prop
  · fun_prop
  · exact dcd_onSph (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · srch using search_val

end

end Steering
