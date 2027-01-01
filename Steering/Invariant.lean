module

public import Steering.Network

/-!
# States close to the track stay close to it
-/

@[expose] public section

noncomputable section

open Matrix

set_option linter.unusedSectionVars false

namespace Steering.Network

variable {D V E : Type*} [Fintype D] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (𝒩 : Network V E D)

/-! ## The effect of the intended actions -/

theorem mass_blk (e : E) (z : D → ℝ) (v : V) : mass (𝒩.blk e z v) =
    (if v = 𝒩.tgt e then 𝒩.ρ * mass z else 0) - if v = 𝒩.src e then mass z else 0 := by
  have h : ∀ x y : D → ℝ, mass (x - y) = mass x - mass y := fun x y ↦ Finset.sum_sub_distrib ..
  have h0 : mass (0 : D → ℝ) = 0 := by simp [mass]
  rw [blk, h]
  congr 1
  · split_ifs
    · rw [mass_smul, (𝒩.make_stoch e).mass_mulVec]
    · exact h0
  · split_ifs
    · exact (𝒩.use_stoch e).mass_mulVec z
    · exact h0

theorem total_blk (e : E) (z : D → ℝ) : total (𝒩.blk e z) = 𝒩.ρ * mass z - mass z := by
  simp [total, mass_blk]

theorem mass_inj (a : ℝ) (v : V) : mass (𝒩.inj a v) = if v = 𝒩.s then a else 0 := by
  rw [inj]
  split_ifs
  · rw [mass_smul, 𝒩.unit_mass, mul_one]
  · simp [mass]

theorem far_blk (v : V) (e : E) (z : D → ℝ) (h : 𝒩.src e = v) : 𝒩.O v (𝒩.blk e z) = 0 := by
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  split_ifs with hu
  · rfl
  · change mass (𝒩.blk e z u) = 0
    rw [mass_blk, ite_eq_right fun h' ↦ hu (.inr ⟨e, h, h'.symm⟩),
      ite_eq_right fun h' ↦ hu (.inl (h'.trans h)), sub_zero]

theorem read_apply (v : V) (e : E) (z : D → ℝ) (h : 𝒩.src e = v) : 𝒩.W v (𝒩.blk e z) = 0 := by
  subst h
  rw [W, Finset.sum_eq_single e]
  · rw [ite_eq_left rfl]
    simp only [blk, 𝒩.src_ne_tgt e, (𝒩.src_ne_tgt e).symm, ite_true, ite_false, zero_sub, sub_zero]
    rw [mulVec_neg, mulVec_mulVec, 𝒩.dec_use, mulVec_smul, smul_smul,
      one_div_mul_cancel 𝒩.ρ_pos.ne', one_smul, mulVec_mulVec, neg_add_cancel]
  · intro e' _ he
    split_ifs with h
    · have h1 : 𝒩.tgt e' ≠ 𝒩.tgt e := fun h' ↦ he (𝒩.edge_ext _ _ h h')
      have h2 : 𝒩.tgt e' ≠ 𝒩.src e := by rw [← h]; exact (𝒩.src_ne_tgt e').symm
      simp [blk, h1, h2]
    · rfl
  · simp

/-- Transfers from a vertex far from `v` bring the state no further away from the track. -/
theorem nrm_W_add_O_blk_le (v : V) (e : E) {z : D → ℝ} (hz : ∀ l, 0 ≤ z l)
    (h : ¬ 𝒩.Near v (𝒩.src e)) : nrm (𝒩.W v (𝒩.blk e z)) + 𝒩.O v (𝒩.blk e z) ≤ 0 ∧
      𝒩.O v (𝒩.blk e z) ≤ 0 := by
  let H₁ : V → D → ℝ := fun v ↦ if v = 𝒩.tgt e then 𝒩.ρ • 𝒩.make e *ᵥ z else 0
  let H₂ : V → D → ℝ := fun v ↦ if v = 𝒩.src e then -𝒩.use e *ᵥ z else 0
  have hm : 0 ≤ mass z := mass_nonneg hz
  have e1 : 𝒩.blk e z = H₁ + H₂ := by
    funext v
    simp only [blk, H₁, H₂, Pi.add_apply, sub_eq_add_neg]
    congr 1
    split_ifs <;> simp [neg_mulVec]
  have h1 : size H₁ = 𝒩.ρ * mass z := by
    rw [size, Finset.sum_eq_single (𝒩.tgt e)]
    · simp only [H₁, ite_true]
      rw [nrm_smul, abs_of_pos 𝒩.ρ_pos, nrm_eq_mass ((𝒩.make_stoch e).mulVec_nonneg hz),
        (𝒩.make_stoch e).mass_mulVec]
    · intro u _ hu
      simp [H₁, hu, nrm]
    · simp
  have h2 : 𝒩.W v H₂ = 0 := by
    have hv : v ≠ 𝒩.src e := fun h' ↦ h (.inl h'.symm)
    rw [W]
    simp only [H₂, ite_eq_right hv, mulVec_zero, zero_add]
    refine Finset.sum_eq_zero fun e' _ ↦ ?_
    split_ifs with h3 h4
    · exact absurd (.inr ⟨e', h3, h4⟩) h
    · simp
    · rfl
  have h3 : 𝒩.O v H₂ = -mass z := by
    classical
    rw [O, far, Finset.sum_eq_single (𝒩.src e)]
    · rw [ite_eq_right h]
      simp only [H₂, ite_true, neg_mulVec]
      rw [← (𝒩.use_stoch e).mass_mulVec z]
      simp [mass]
    · intro u _ hu
      simp [H₂, hu, mass]
    · simp
  have h4 := 𝒩.nrm_W_add_O_le v H₁
  have h5 := 𝒩.O_le_size v H₁
  have h6 := nrm_nonneg (𝒩.W v H₁)
  rw [h1, ← mul_assoc, one_div_mul_cancel 𝒩.ρ_pos.ne', one_mul] at h4
  have h7 : 𝒩.ρ * mass z ≤ mass z := mul_le_of_le_one_left hm 𝒩.ρ_le_one
  rw [e1, W_add, O_add, h2, h3, add_zero]
  constructor <;> linarith

/-! ## The invariant -/

/-- The state `X` with error `ε` is close to the track at `(v, y)`. -/
def OnTrack (X : V → D → ℝ) (ε : ℝ) (v : V) (y : D → ℝ) : Prop :=
  𝒩.Track v y ∧ v ≠ 𝒩.t ∧ ∃ m : ℝ, 0 ≤ m ∧ 𝒩.O v X ≤ ε ∧
    nrm (𝒩.W v X - m • 𝒩.dec v *ᵥ y) + 𝒩.O v X ≤ 𝒩.K * ε

variable {𝒩} {X : V → D → ℝ} {ε : ℝ} {v : V} {y : D → ℝ}

theorem OnTrack.advance (h : 𝒩.OnTrack X ε v y) (hX : ∀ u l, 0 ≤ X u l) {e f : E}
    (he : 𝒩.src e = v) (hf : 𝒩.src f = 𝒩.tgt e) (hg : 𝒩.guard (some f) X ≤ ε) :
    total X ≤ 𝒩.M * ε ∨ ∃ y', 𝒩.OnTrack X ε (𝒩.tgt e) y' := by
  obtain ⟨hT, hvt, m, hm, hO, hW⟩ := h
  subst he
  set v := 𝒩.src e with hv
  set w := 𝒩.tgt e with hw
  let μ : V → ℝ := fun u ↦ mass (X u)
  have hμ : ∀ u, 0 ≤ μ u := fun u ↦ mass_nonneg (hX u)
  have hρ := 𝒩.ρ_pos
  have hρ1 := 𝒩.ρ_le_one
  have hwt : w ≠ 𝒩.t := by rw [← hf]; exact 𝒩.src_ne_t f
  -- the masses near `v` and near `w`
  have sv := 𝒩.split v μ
  have sw := 𝒩.split w μ
  have hO' : 𝒩.far v μ ≤ ε := hO
  have hε : 0 ≤ ε := (𝒩.far_nonneg v hμ).trans hO'
  have hgf := 𝒩.guard_some f X
  rw [hf] at hgf
  have hz : ¬ 𝒩.Near v (𝒩.tgt f) := by
    have := 𝒩.two_steps e f hf
    rintro (h | ⟨e', h1, h2⟩)
    · exact this.1 h
    · exact this.2 e' h1 h2.symm
  have hzv : μ (𝒩.tgt f) ≤ 𝒩.far v μ := 𝒩.le_far hz hμ
  have hzw : μ (𝒩.tgt f) ≤ 𝒩.out w μ := by rw [← hf]; exact 𝒩.le_out f hμ
  have how : 𝒩.out w μ ≤ 𝒩.far v μ := 𝒩.out_le_far e hμ
  have houtw := 𝒩.out_nonneg w hμ
  have hout : 𝒩.out v μ = μ w + ∑ e' ∈ Finset.univ.erase e,
      if 𝒩.src e' = v then μ (𝒩.tgt e') else 0 := by
    rw [out, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), ite_eq_left rfl]
  set rest := ∑ e' ∈ Finset.univ.erase e, if 𝒩.src e' = v then μ (𝒩.tgt e') else 0 with hrest
  have hrest0 : 0 ≤ rest := Finset.sum_nonneg fun e' _ ↦ by split_ifs <;> simp [hμ]
  have htot : total X = ∑ u, μ u := rfl
  have hvr : μ v + rest ≤ ε := by
    have : 𝒩.guard (some f) X + μ w + μ (𝒩.tgt f) = total X := hgf
    linarith
  have hOw : 𝒩.far w μ ≤ ε := by
    have : 𝒩.guard (some f) X + μ w + μ (𝒩.tgt f) = total X := hgf
    linarith
  -- what the edge has made, compared with the track
  have key : nrm (𝒩.read e *ᵥ X w - (𝒩.ρ * m) • 𝒩.dec v *ᵥ y) ≤ (𝒩.ρ * 𝒩.K + 1) * ε := by
    have e1 : 𝒩.read e *ᵥ X w - (𝒩.ρ * m) • 𝒩.dec v *ᵥ y =
        𝒩.ρ • (𝒩.W v X - m • 𝒩.dec v *ᵥ y) + ((-𝒩.ρ) • 𝒩.dec v *ᵥ X v +
          ∑ e' ∈ Finset.univ.erase e, (-1 : ℝ) •
            if 𝒩.src e' = v then 𝒩.read e' *ᵥ X (𝒩.tgt e') else 0) := by
      have e2 : ∀ e', 𝒩.ρ • (if 𝒩.src e' = v then (1 / 𝒩.ρ) • 𝒩.read e' *ᵥ X (𝒩.tgt e') else 0) =
          if 𝒩.src e' = v then 𝒩.read e' *ᵥ X (𝒩.tgt e') else 0 := by
        intro e'
        split_ifs
        · rw [smul_smul, mul_one_div_cancel hρ.ne', one_smul]
        · simp
      rw [W, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), smul_sub, smul_add, smul_add, e2,
        Finset.smul_sum, Finset.sum_congr rfl fun e' _ ↦ e2 e', ite_eq_left rfl, ← Finset.smul_sum]
      module
    rw [e1]
    have h1 : nrm (𝒩.ρ • (𝒩.W v X - m • 𝒩.dec v *ᵥ y)) ≤ 𝒩.ρ * (𝒩.K * ε) := by
      rw [nrm_smul, abs_of_pos hρ]
      have : 0 ≤ 𝒩.O v X := 𝒩.far_nonneg v hμ
      exact mul_le_mul_of_nonneg_left (by linarith) hρ.le
    have h2 : nrm ((-𝒩.ρ) • 𝒩.dec v *ᵥ X v) ≤ μ v := by
      rw [nrm_smul, abs_neg, abs_of_pos hρ]
      have := (𝒩.dec_stoch v).nrm_mulVec (X v)
      rw [nrm_eq_mass (hX v)] at this
      exact (mul_le_of_le_one_left (nrm_nonneg _) hρ1).trans this
    have h3 : nrm (∑ e' ∈ Finset.univ.erase e, (-1 : ℝ) •
        if 𝒩.src e' = v then 𝒩.read e' *ᵥ X (𝒩.tgt e') else 0) ≤ rest := by
      refine (nrm_sum _ _).trans (Finset.sum_le_sum fun e' _ ↦ ?_)
      rw [nrm_smul, abs_neg, abs_one, one_mul]
      split_ifs
      · exact ((𝒩.read_stoch e').nrm_mulVec _).trans_eq (nrm_eq_mass (hX _))
      · simp [nrm]
    have h4 := nrm_add (𝒩.ρ • (𝒩.W v X - m • 𝒩.dec v *ᵥ y)) ((-𝒩.ρ) • 𝒩.dec v *ᵥ X v +
          ∑ e' ∈ Finset.univ.erase e, (-1 : ℝ) •
            if 𝒩.src e' = v then 𝒩.read e' *ᵥ X (𝒩.tgt e') else 0)
    have h5 := nrm_add ((-𝒩.ρ) • 𝒩.dec v *ᵥ X v) (∑ e' ∈ Finset.univ.erase e, (-1 : ℝ) •
            if 𝒩.src e' = v then 𝒩.read e' *ᵥ X (𝒩.tgt e') else 0)
    linarith
  have hρK := 𝒩.ρ_mul_K
  have key5 : (𝒩.ρ * 𝒩.K + 1) * ε ≤ 5 * ε := mul_le_mul_of_nonneg_right (by linarith) hε
  have hρm : 0 ≤ 𝒩.ρ * m := mul_nonneg hρ.le hm
  obtain ⟨e₀, y', he₀, hT', hLip, hsep⟩ := 𝒩.next v y hT hvt
  by_cases hee : e = e₀
  · -- the next edge of the track
    subst hee
    refine .inr ⟨y', hT', hwt, 𝒩.ρ * m, hρm, hOw, ?_⟩
    have h1 := (hLip (X w) (hX w) (𝒩.ρ * m) hρm).trans (mul_le_mul_of_nonneg_left key 𝒩.L_pos.le)
    have e1 : 𝒩.W w X - (𝒩.ρ * m) • 𝒩.dec w *ᵥ y' = (𝒩.dec w *ᵥ X w - (𝒩.ρ * m) • 𝒩.dec w *ᵥ y') +
        ∑ e, if 𝒩.src e = w then (1 / 𝒩.ρ) • 𝒩.read e *ᵥ X (𝒩.tgt e) else 0 := by
      rw [W]
      abel
    have h2 : nrm (∑ e, if 𝒩.src e = w then (1 / 𝒩.ρ) • 𝒩.read e *ᵥ X (𝒩.tgt e) else 0) ≤
        1 / 𝒩.ρ * 𝒩.out w μ := by
      refine (nrm_sum _ _).trans ?_
      rw [out, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      split_ifs
      · rw [nrm_smul, abs_of_pos (one_div_pos.2 hρ)]
        exact mul_le_mul_of_nonneg_left (((𝒩.read_stoch e).nrm_mulVec _).trans_eq
          (nrm_eq_mass (hX _))) (one_div_pos.2 hρ).le
      · simp [nrm]
    have h3 := nrm_add (𝒩.dec w *ᵥ X w - (𝒩.ρ * m) • 𝒩.dec w *ᵥ y')
      (∑ e, if 𝒩.src e = w then (1 / 𝒩.ρ) • 𝒩.read e *ᵥ X (𝒩.tgt e) else 0)
    rw [← e1] at h3
    have h4 : 1 / 𝒩.ρ * 𝒩.out w μ ≤ 2 * 𝒩.L * ε := by
      rw [inv_ρ]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [𝒩.L_pos])
    have h5 : 𝒩.L * (𝒩.ρ * 𝒩.K + 1) = 4 * 𝒩.L + 1 := by
      have := 𝒩.L_pos
      rw [ρ, K]
      field_simp
      ring
    have h6 : 𝒩.O w X ≤ ε := hOw
    have h7 : 𝒩.L * ((𝒩.ρ * 𝒩.K + 1) * ε) = (4 * 𝒩.L + 1) * ε := by rw [← mul_assoc, h5]
    rw [h7] at h1
    rw [K]
    linarith
  · -- a wrong edge
    left
    have h1 := (hsep e rfl hee (X w) (hX w) (𝒩.ρ * m) hρm).trans (key.trans key5)
    have h2 : 𝒩.ρ * m ≤ 5 * (1 / 𝒩.κ) * ε := by
      have := (le_div_iff₀' 𝒩.κ_pos).2 h1
      calc _ ≤ _ := this
        _ = _ := by ring
    have h3 : μ w ≤ 𝒩.ρ * m + 5 * ε := by
      have h4 := (abs_mass_le (𝒩.read e *ᵥ X w - (𝒩.ρ * m) • 𝒩.dec v *ᵥ y)).trans (key.trans key5)
      have e1 : mass (𝒩.read e *ᵥ X w - (𝒩.ρ * m) • 𝒩.dec v *ᵥ y) = μ w - 𝒩.ρ * m := by
        rw [sub_eq_add_neg, ← neg_smul, mass_add, mass_smul, (𝒩.read_stoch e).mass_mulVec,
          (𝒩.dec_stoch v).mass_mulVec, 𝒩.track_mass v y hT]
        ring
      rw [e1] at h4
      linarith [le_abs_self (μ w - 𝒩.ρ * m)]
    rw [htot, M]
    have : (5 * (1 + 1 / 𝒩.κ) + 2) * ε = 5 * ε + 5 * (1 / 𝒩.κ) * ε + 2 * ε := by ring
    rw [this]
    linarith

variable (𝒩) in
/-- The states that occur on paths from the origin. -/
def Good (X : V → D → ℝ) (ε : ℝ) : Prop := total X ≤ 𝒩.M * ε ∨ ∃ v y, 𝒩.OnTrack X ε v y

theorem OnTrack.perturb (h : 𝒩.OnTrack X ε v y) {H : V → D → ℝ} {δ : ℝ} (hH : size H ≤ δ) :
    𝒩.OnTrack (X + H) (ε + δ) v y := by
  obtain ⟨hT, hvt, m, hm, hO, hW⟩ := h
  have h1 := 𝒩.O_le_size v H
  have h2 := 𝒩.nrm_W_add_O_le v H
  have h0 : 0 ≤ size H := Finset.sum_nonneg fun _ _ ↦ nrm_nonneg _
  refine ⟨hT, hvt, m, hm, by rw [O_add]; linarith, ?_⟩
  have e1 : 𝒩.W v (X + H) - m • 𝒩.dec v *ᵥ y = (𝒩.W v X - m • 𝒩.dec v *ᵥ y) + 𝒩.W v H := by
    rw [W_add]
    abel
  have h3 := nrm_add (𝒩.W v X - m • 𝒩.dec v *ᵥ y) (𝒩.W v H)
  have h4 : 1 / 𝒩.ρ * size H ≤ 𝒩.K * δ := by
    rw [inv_ρ, K]
    have := 𝒩.L_pos
    exact mul_le_mul (by linarith) hH h0 (by linarith)
  rw [e1, O_add]
  linarith

theorem small_perturb {H : V → D → ℝ} {δ : ℝ} (h : total X ≤ 𝒩.M * ε) (hH : size H ≤ δ) :
    total (X + H) ≤ 𝒩.M * (ε + δ) := by
  have h1 := total_le_size H
  have h0 : 0 ≤ size H := Finset.sum_nonneg fun _ _ ↦ nrm_nonneg _
  have h2 := 𝒩.seven_le_M
  rw [total_add]
  nlinarith

/-- An intended injection leads to the start of the track. -/
theorem onTrack_inj (hX : ∀ u l, 0 ≤ X u l) (hg : 𝒩.guard none X ≤ ε) {a : ℝ} (ha : 0 ≤ a) :
    𝒩.OnTrack (X + 𝒩.inj a) ε 𝒩.s 𝒩.unit := by
  let μ : V → ℝ := fun u ↦ mass (X u)
  have hμ : ∀ u, 0 ≤ μ u := fun u ↦ mass_nonneg (hX u)
  have h1 := 𝒩.guard_none X
  have h2 : μ 𝒩.s + 𝒩.out 𝒩.s μ + 𝒩.far 𝒩.s μ = total X := 𝒩.split 𝒩.s μ
  have h3 := 𝒩.out_nonneg 𝒩.s hμ
  have h4 := 𝒩.far_nonneg 𝒩.s hμ
  have h5 : 𝒩.out 𝒩.s μ + 𝒩.far 𝒩.s μ ≤ ε := by
    have : 𝒩.guard none X + μ 𝒩.s = total X := h1
    linarith
  have hOi : 𝒩.O 𝒩.s (𝒩.inj a) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with hu
    · rfl
    · change mass (𝒩.inj a u) = 0
      rw [mass_inj, ite_eq_right fun h ↦ hu (.inl h)]
  have hWi : 𝒩.W 𝒩.s (𝒩.inj a) = a • 𝒩.dec 𝒩.s *ᵥ 𝒩.unit := by
    rw [W, Finset.sum_eq_zero, add_zero]
    · simp [inj, mulVec_smul]
    · intro e _
      split_ifs
      · simp [inj, 𝒩.tgt_ne_s e]
      · rfl
  have hO : 𝒩.O 𝒩.s (X + 𝒩.inj a) = 𝒩.far 𝒩.s μ := by rw [O_add, hOi, add_zero]; rfl
  refine ⟨𝒩.track_s, 𝒩.t_ne_s.symm, μ 𝒩.s + a, add_nonneg (hμ _) ha, by rw [hO]; linarith, ?_⟩
  have e1 : 𝒩.W 𝒩.s (X + 𝒩.inj a) - (μ 𝒩.s + a) • 𝒩.dec 𝒩.s *ᵥ 𝒩.unit =
      ∑ e, if 𝒩.src e = 𝒩.s then (1 / 𝒩.ρ) • 𝒩.read e *ᵥ X (𝒩.tgt e) else 0 := by
    rw [W_add, hWi, W, 𝒩.dec_s (X 𝒩.s), add_smul]
    abel
  have h6 : nrm (∑ e, if 𝒩.src e = 𝒩.s then (1 / 𝒩.ρ) • 𝒩.read e *ᵥ X (𝒩.tgt e) else 0) ≤
      1 / 𝒩.ρ * 𝒩.out 𝒩.s μ := by
    refine (nrm_sum _ _).trans ?_
    rw [out, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    split_ifs
    · rw [nrm_smul, abs_of_pos (one_div_pos.2 𝒩.ρ_pos)]
      exact mul_le_mul_of_nonneg_left (((𝒩.read_stoch e).nrm_mulVec _).trans_eq
        (nrm_eq_mass (hX _))) (one_div_pos.2 𝒩.ρ_pos).le
    · simp [nrm]
  rw [e1, hO]
  have h7 := 𝒩.one_le_L
  have h8 : 1 / 𝒩.ρ * 𝒩.out 𝒩.s μ = 2 * 𝒩.L * 𝒩.out 𝒩.s μ := by rw [inv_ρ]
  rw [K]
  nlinarith

/-- Intended transfers keep a state good. -/
theorem Good.blk (h : 𝒩.Good X ε) (hX : ∀ u l, 0 ≤ X u l) {e : E} {z : D → ℝ}
    (hz : ∀ l, 0 ≤ z l) (hg : 𝒩.guard (some e) X ≤ ε) : 𝒩.Good (X + 𝒩.blk e z) ε := by
  have small : total X ≤ 𝒩.M * ε → 𝒩.Good (X + 𝒩.blk e z) ε := by
    intro h
    refine .inl ?_
    rw [total_add, total_blk]
    have := mul_le_of_le_one_left (mass_nonneg hz) 𝒩.ρ_le_one
    linarith
  have stay : ∀ v y, 𝒩.OnTrack X ε v y → 𝒩.src e = v → 𝒩.Good (X + 𝒩.blk e z) ε := by
    rintro v y ⟨hT, hvt, m, hm, hO, hW⟩ he
    refine .inr ⟨v, y, hT, hvt, m, hm, ?_, ?_⟩
    · rwa [O_add, 𝒩.far_blk v e z he, add_zero]
    · rwa [O_add, 𝒩.far_blk v e z he, add_zero, W_add, 𝒩.read_apply v e z he, add_zero]
  rcases h with h | ⟨v, y, h⟩
  · exact small h
  by_cases hn : 𝒩.Near v (𝒩.src e)
  · rcases hn with hn | ⟨e', h1, h2⟩
    · exact stay v y h hn
    · rcases h.advance hX h1 h2.symm hg with h | ⟨y', h⟩
      · exact small h
      · exact stay _ _ h h2.symm
  · obtain ⟨hT, hvt, m, hm, hO, hW⟩ := h
    obtain ⟨h1, h2⟩ := 𝒩.nrm_W_add_O_blk_le v e hz hn
    refine .inr ⟨v, y, hT, hvt, m, hm, by rw [O_add]; linarith, ?_⟩
    have e1 : 𝒩.W v (X + 𝒩.blk e z) - m • 𝒩.dec v *ᵥ y =
        (𝒩.W v X - m • 𝒩.dec v *ᵥ y) + 𝒩.W v (𝒩.blk e z) := by
      rw [W_add]
      abel
    have h3 := nrm_add (𝒩.W v X - m • 𝒩.dec v *ᵥ y) (𝒩.W v (𝒩.blk e z))
    rw [e1, O_add]
    linarith

/-- The mass at the terminal is small unless the track leads there. -/
theorem Good.mass_t_le (h : 𝒩.Good X ε) (hX : ∀ u l, 0 ≤ X u l) (hε : 0 ≤ ε)
    (hT : ∀ y, ¬ 𝒩.Track 𝒩.t y) : mass (X 𝒩.t) ≤ 𝒩.M * ε := by
  have hμ : ∀ u, 0 ≤ mass (X u) := fun u ↦ mass_nonneg (hX u)
  rcases h with h | ⟨v, y, hv, hvt, m, hm, hO, hW⟩
  · exact (Finset.single_le_sum (f := fun u ↦ mass (X u)) (fun u _ ↦ hμ u)
      (Finset.mem_univ 𝒩.t)).trans h
  · have hn : ¬ 𝒩.Near v 𝒩.t := by
      rintro (h | ⟨e, h1, h2⟩)
      · exact hvt h.symm
      · obtain ⟨e₀, y', h3, h4, -⟩ := 𝒩.next v y hv hvt
        have := 𝒩.only_to_t e e₀ (h1.trans h3.symm) h2
        rw [this] at h4
        exact hT _ h4
    have := 𝒩.le_far (f := fun u ↦ mass (X u)) hn hμ
    have h7 := 𝒩.seven_le_M
    have : mass (X 𝒩.t) ≤ ε := this.trans hO
    nlinarith

theorem OnTrack.mass_t_le (h : 𝒩.OnTrack X ε 𝒩.s 𝒩.unit) (hX : ∀ u l, 0 ≤ X u l) (hε : 0 ≤ ε) :
    mass (X 𝒩.t) ≤ 𝒩.M * ε := by
  have hμ : ∀ u, 0 ≤ mass (X u) := fun u ↦ mass_nonneg (hX u)
  obtain ⟨-, -, m, hm, hO, -⟩ := h
  have hn : ¬ 𝒩.Near 𝒩.s 𝒩.t := by
    rintro (h | ⟨e, h1, h2⟩)
    · exact 𝒩.t_ne_s h
    · exact 𝒩.s_not_to_t e h1 h2
  have := 𝒩.le_far (f := fun u ↦ mass (X u)) hn hμ
  have h7 := 𝒩.seven_le_M
  have : mass (X 𝒩.t) ≤ ε := this.trans hO
  nlinarith

end Steering.Network
