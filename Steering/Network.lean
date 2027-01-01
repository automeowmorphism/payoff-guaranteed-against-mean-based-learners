module

public import Mathlib

/-!
# Networks

A network moves mass between blocks of coordinates along the edges of a graph. Its track is the
intended way of the mass. We show that a state that is close to the track stays close to it.
-/

@[expose] public section

noncomputable section

open Matrix

set_option linter.unusedSectionVars false

namespace Steering

variable {D : Type*} [Fintype D]

/-- The sum of the coordinates. -/
def mass (x : D → ℝ) : ℝ := ∑ l, x l

/-- The sum of the absolute values of the coordinates. -/
def nrm (x : D → ℝ) : ℝ := ∑ l, |x l|

theorem nrm_nonneg (x : D → ℝ) : 0 ≤ nrm x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem nrm_add (x y : D → ℝ) : nrm (x + y) ≤ nrm x + nrm y := by
  simp only [nrm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _

theorem nrm_smul (c : ℝ) (x : D → ℝ) : nrm (c • x) = |c| * nrm x := by
  simp [nrm, abs_mul, Finset.mul_sum]

theorem nrm_sum {ι : Type*} (s : Finset ι) (f : ι → D → ℝ) :
    nrm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nrm_add _ _).trans (by linarith)

theorem abs_mass_le (x : D → ℝ) : |mass x| ≤ nrm x := Finset.abs_sum_le_sum_abs _ _

theorem nrm_eq_mass {x : D → ℝ} (h : ∀ l, 0 ≤ x l) : nrm x = mass x :=
  Finset.sum_congr rfl fun l _ ↦ abs_of_nonneg (h l)

theorem mass_nonneg {x : D → ℝ} (h : ∀ l, 0 ≤ x l) : 0 ≤ mass x := Finset.sum_nonneg fun l _ ↦ h l

theorem mass_add (x y : D → ℝ) : mass (x + y) = mass x + mass y := Finset.sum_add_distrib

theorem mass_smul (c : ℝ) (x : D → ℝ) : mass (c • x) = c * mass x := by
  simp [mass, Finset.mul_sum]

/-- Nonnegative entries and column sums one. -/
structure Stochastic (P : Matrix D D ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  sum : ∀ j, ∑ i, P i j = 1

variable {P : Matrix D D ℝ}

theorem Stochastic.mass_mulVec (h : Stochastic P) (x : D → ℝ) : mass (P *ᵥ x) = mass x := by
  simp only [mass, mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, h.sum]

theorem Stochastic.nrm_mulVec (h : Stochastic P) (x : D → ℝ) : nrm (P *ᵥ x) ≤ nrm x := by
  simp only [nrm, mulVec, dotProduct]
  calc ∑ i, |∑ j, P i j * x j| ≤ ∑ i, ∑ j, P i j * |x j| :=
        Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (h.nonneg i j)])
    _ = ∑ j, |x j| := by
        rw [Finset.sum_comm]
        simp [← Finset.sum_mul, h.sum]

theorem Stochastic.mulVec_nonneg (h : Stochastic P) {x : D → ℝ} (hx : ∀ l, 0 ≤ x l) (i : D) :
    0 ≤ (P *ᵥ x) i := Finset.sum_nonneg fun j _ ↦ mul_nonneg (h.nonneg i j) (hx j)

theorem stochastic_one [DecidableEq D] : Stochastic (1 : Matrix D D ℝ) where
  nonneg i j := by
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [one_apply_ne h]
  sum j := by
    rw [Finset.sum_eq_single j (fun i _ h ↦ one_apply_ne h) (by simp), one_apply_eq]

/-- A graph with a source and a terminal, a block of coordinates `D` at each vertex, and matrices
that say what an edge uses at its source (`use`), what it makes at its target (`make`), and how to
compare the two (`dec` and `read`). -/
structure Network (V E D : Type*) [Fintype D] where
  s : V
  t : V
  src : E → V
  tgt : E → V
  use : E → Matrix D D ℝ
  make : E → Matrix D D ℝ
  read : E → Matrix D D ℝ
  dec : V → Matrix D D ℝ
  /-- The vector that is injected at the source. -/
  unit : D → ℝ
  /-- The bound for the effect of a relative error. -/
  L : ℝ
  /-- The separation of a wrong edge. -/
  κ : ℝ
  /-- The vertices and vectors that the intended run meets. -/
  Track : V → (D → ℝ) → Prop
  use_stoch : ∀ e, Stochastic (use e)
  make_stoch : ∀ e, Stochastic (make e)
  read_stoch : ∀ e, Stochastic (read e)
  dec_stoch : ∀ v, Stochastic (dec v)
  dec_use : ∀ e, dec (src e) * use e = read e * make e
  edge_ext : ∀ e e', src e = src e' → tgt e = tgt e' → e = e'
  two_steps : ∀ e f, src f = tgt e → tgt f ≠ src e ∧ ∀ e', src e' = src e → tgt f ≠ tgt e'
  src_ne_t : ∀ e, src e ≠ t
  tgt_ne_s : ∀ e, tgt e ≠ s
  t_ne_s : t ≠ s
  s_not_to_t : ∀ e, src e = s → tgt e ≠ t
  only_to_t : ∀ e e', src e = src e' → tgt e = t → tgt e' = t
  unit_nonneg : ∀ l, 0 ≤ unit l
  unit_mass : mass unit = 1
  dec_s : ∀ x, dec s *ᵥ x = mass x • dec s *ᵥ unit
  one_le_L : 1 ≤ L
  κ_pos : 0 < κ
  track_s : Track s unit
  track_mass : ∀ v y, Track v y → mass y = 1
  next : ∀ v y, Track v y → v ≠ t → ∃ e y', src e = v ∧ Track (tgt e) y' ∧
    (∀ z : D → ℝ, (∀ l, 0 ≤ z l) → ∀ m : ℝ, 0 ≤ m →
      nrm (dec (tgt e) *ᵥ z - m • dec (tgt e) *ᵥ y') ≤ L * nrm (read e *ᵥ z - m • dec v *ᵥ y)) ∧
    ∀ e', src e' = v → e' ≠ e → ∀ z : D → ℝ, (∀ l, 0 ≤ z l) → ∀ m : ℝ, 0 ≤ m →
      κ * m ≤ nrm (read e' *ᵥ z - m • dec v *ᵥ y)

namespace Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (𝒩 : Network V E D)

/-- The factor by which mass shrinks along an edge. -/
def ρ : ℝ := 1 / (2 * 𝒩.L)

/-- The allowed distance from the track, relative to the error. -/
def K : ℝ := 6 * 𝒩.L + 2

/-- The price of an error. -/
def M : ℝ := 5 * (1 + 1 / 𝒩.κ) + 2

theorem L_pos : 0 < 𝒩.L := zero_lt_one.trans_le 𝒩.one_le_L

theorem ρ_pos : 0 < 𝒩.ρ := by
  have := 𝒩.L_pos
  rw [ρ]
  positivity

theorem ρ_le_one : 𝒩.ρ ≤ 1 := by
  have := 𝒩.one_le_L
  rw [ρ, div_le_one (by linarith)]
  linarith

theorem inv_ρ : 1 / 𝒩.ρ = 2 * 𝒩.L := by rw [ρ, one_div_one_div]

theorem ρ_mul_K : 𝒩.ρ * 𝒩.K ≤ 4 := by
  have := 𝒩.one_le_L
  rw [ρ, K, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
  linarith

theorem seven_le_M : 7 ≤ 𝒩.M := by
  have : 0 < 1 / 𝒩.κ := one_div_pos.2 𝒩.κ_pos
  rw [M]
  linarith

theorem src_ne_tgt (e : E) : 𝒩.src e ≠ 𝒩.tgt e := by
  intro h
  exact (𝒩.two_steps e e h).2 e rfl rfl

/-- The vertices at `v` and at the ends of the edges from `v`. -/
def Near (v u : V) : Prop := u = v ∨ ∃ e, 𝒩.src e = v ∧ 𝒩.tgt e = u

open scoped Classical in
/-- The part of a sum over all vertices that is not near `v`. -/
def far (v : V) (f : V → ℝ) : ℝ := ∑ u, if 𝒩.Near v u then 0 else f u

/-- The sum over the targets of the edges from `v`. -/
def out (v : V) (f : V → ℝ) : ℝ := ∑ e, if 𝒩.src e = v then f (𝒩.tgt e) else 0

theorem out_eq (v : V) (f : V → ℝ) :
    𝒩.out v f = ∑ u ∈ (Finset.univ.filter fun e ↦ 𝒩.src e = v).image 𝒩.tgt, f u := by
  rw [Finset.sum_image, Finset.sum_filter, out]
  intro e he e' he' h
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
  exact 𝒩.edge_ext _ _ (he.trans he'.symm) h

theorem split (v : V) (f : V → ℝ) : f v + 𝒩.out v f + 𝒩.far v f = ∑ u, f u := by
  classical
  rw [out_eq, far]
  have hv : v ∉ (Finset.univ.filter fun e ↦ 𝒩.src e = v).image 𝒩.tgt := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro e he h
    exact 𝒩.src_ne_tgt e (he.trans h.symm)
  rw [← Finset.sum_insert hv,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ 𝒩.Near v u) f]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact Iff.rfl
  · rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp_all

theorem far_nonneg (v : V) {f : V → ℝ} (hf : ∀ u, 0 ≤ f u) : 0 ≤ 𝒩.far v f :=
  Finset.sum_nonneg fun u _ ↦ by split_ifs <;> simp [hf]

theorem out_nonneg (v : V) {f : V → ℝ} (hf : ∀ u, 0 ≤ f u) : 0 ≤ 𝒩.out v f :=
  Finset.sum_nonneg fun u _ ↦ by split_ifs <;> simp [hf]

theorem le_far {v u : V} (hu : ¬ 𝒩.Near v u) {f : V → ℝ} (hf : ∀ u, 0 ≤ f u) :
    f u ≤ 𝒩.far v f := by
  classical
  refine le_trans ?_ (Finset.single_le_sum (f := fun u ↦ if 𝒩.Near v u then 0 else f u)
    (fun u _ ↦ by split_ifs <;> simp [hf]) (Finset.mem_univ u))
  simp [hu]

theorem le_out (e : E) {f : V → ℝ} (hf : ∀ u, 0 ≤ f u) : f (𝒩.tgt e) ≤ 𝒩.out (𝒩.src e) f := by
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun e' ↦ if 𝒩.src e' = 𝒩.src e then f (𝒩.tgt e') else 0)
    (fun u _ ↦ by split_ifs <;> simp [hf]) (Finset.mem_univ e))
  simp

/-- The targets of the edges from a target `w` of `v` are far from `v`. -/
theorem out_le_far (e : E) {f : V → ℝ} (hf : ∀ u, 0 ≤ f u) :
    𝒩.out (𝒩.tgt e) f ≤ 𝒩.far (𝒩.src e) f := by
  classical
  rw [out_eq, far]
  have : ∀ u ∈ (Finset.univ.filter fun f ↦ 𝒩.src f = 𝒩.tgt e).image 𝒩.tgt,
      f u = if 𝒩.Near (𝒩.src e) u then 0 else f u := by
    intro u hu
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨g, hg, rfl⟩ := hu
    have := 𝒩.two_steps e g hg
    rw [ite_eq_right]
    rintro (h | ⟨e', h1, h2⟩)
    · exact this.1 h
    · exact this.2 e' h1 h2.symm
  rw [Finset.sum_congr rfl this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun u _ _ ↦ by split_ifs <;> simp [hf]

/-- The rebuilt input of `v`. -/
def W (v : V) (X : V → D → ℝ) : D → ℝ :=
  𝒩.dec v *ᵥ X v + ∑ e, if 𝒩.src e = v then (1 / 𝒩.ρ) • 𝒩.read e *ᵥ X (𝒩.tgt e) else 0

/-- The mass far from `v`. -/
def O (v : V) (X : V → D → ℝ) : ℝ := 𝒩.far v fun u ↦ mass (X u)

/-- The total mass. -/
def total (X : V → D → ℝ) : ℝ := ∑ u, mass (X u)

/-- The guard of the source and of each edge: the mass elsewhere. -/
def guard : Option E → (V → D → ℝ) → ℝ
  | none, X => ∑ u, if u = 𝒩.s then 0 else mass (X u)
  | some e, X => ∑ u, if u = 𝒩.src e ∨ u = 𝒩.tgt e then 0 else mass (X u)

theorem guard_none (X : V → D → ℝ) : 𝒩.guard none X + mass (X 𝒩.s) = total X := by
  rw [guard, total, ← Finset.add_sum_erase _ _ (Finset.mem_univ 𝒩.s),
    ← Finset.add_sum_erase _ (fun u ↦ mass (X u)) (Finset.mem_univ 𝒩.s), ite_eq_left rfl]
  rw [Finset.sum_congr rfl fun u hu ↦ ite_eq_right (Finset.ne_of_mem_erase hu)]
  ring

theorem guard_some (e : E) (X : V → D → ℝ) :
    𝒩.guard (some e) X + mass (X (𝒩.src e)) + mass (X (𝒩.tgt e)) = total X := by
  have hmem : 𝒩.tgt e ∈ Finset.univ.erase (𝒩.src e) :=
    Finset.mem_erase.2 ⟨(𝒩.src_ne_tgt e).symm, Finset.mem_univ _⟩
  rw [guard, total, ← Finset.add_sum_erase _ _ (Finset.mem_univ (𝒩.src e)),
    ← Finset.add_sum_erase _ (fun u ↦ mass (X u)) (Finset.mem_univ (𝒩.src e)),
    ← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun u ↦ mass (X u)) hmem,
    ite_eq_left (.inl rfl), ite_eq_left (.inr rfl)]
  rw [Finset.sum_congr rfl fun u hu ↦ ite_eq_right (by
    have h1 := Finset.ne_of_mem_erase hu
    have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
    tauto)]
  ring

/-- What an edge does when it is used with the amounts `z`. -/
def blk (e : E) (z : D → ℝ) : V → D → ℝ := fun v ↦
  (if v = 𝒩.tgt e then 𝒩.ρ • 𝒩.make e *ᵥ z else 0) - if v = 𝒩.src e then 𝒩.use e *ᵥ z else 0

/-- What an injection of the amount `a` does. -/
def inj (a : ℝ) : V → D → ℝ := fun v ↦ if v = 𝒩.s then a • 𝒩.unit else 0

/-! ## Linearity and errors -/

theorem W_add (v : V) (X Y : V → D → ℝ) : 𝒩.W v (X + Y) = 𝒩.W v X + 𝒩.W v Y := by
  simp only [W, Pi.add_apply, mulVec_add, smul_add]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

theorem far_add (v : V) (f g : V → ℝ) : 𝒩.far v (fun u ↦ f u + g u) = 𝒩.far v f + 𝒩.far v g := by
  simp only [far, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

theorem O_add (v : V) (X Y : V → D → ℝ) : 𝒩.O v (X + Y) = 𝒩.O v X + 𝒩.O v Y := by
  simp only [O, Pi.add_apply, mass_add, far_add]

theorem total_add (X Y : V → D → ℝ) : total (X + Y) = total X + total Y := by
  simp only [total, Pi.add_apply, mass_add, Finset.sum_add_distrib]

/-- The size of a displacement of all blocks. -/
def size (H : V → D → ℝ) : ℝ := ∑ u, nrm (H u)

theorem total_le_size (H : V → D → ℝ) : total H ≤ size H :=
  Finset.sum_le_sum fun _ _ ↦ (le_abs_self _).trans (abs_mass_le _)

theorem far_mono (v : V) {f g : V → ℝ} (h : ∀ u, f u ≤ g u) : 𝒩.far v f ≤ 𝒩.far v g :=
  Finset.sum_le_sum fun u _ ↦ by split_ifs <;> simp [h]

theorem O_le_size (v : V) (H : V → D → ℝ) : 𝒩.O v H ≤ size H := by
  have h1 := 𝒩.split v fun u ↦ nrm (H u)
  have h2 := 𝒩.out_nonneg v fun u ↦ nrm_nonneg (H u)
  have h3 := nrm_nonneg (H v)
  have h4 : 𝒩.O v H ≤ 𝒩.far v fun u ↦ nrm (H u) :=
    𝒩.far_mono v fun u ↦ (le_abs_self _).trans (abs_mass_le _)
  rw [size]
  linarith

theorem nrm_W_le (v : V) (H : V → D → ℝ) :
    nrm (𝒩.W v H) ≤ nrm (H v) + 1 / 𝒩.ρ * 𝒩.out v fun u ↦ nrm (H u) := by
  refine (nrm_add _ _).trans (add_le_add ((𝒩.dec_stoch v).nrm_mulVec _) ?_)
  refine (nrm_sum _ _).trans ?_
  rw [out, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs
  · rw [nrm_smul, abs_of_pos (one_div_pos.2 𝒩.ρ_pos)]
    exact mul_le_mul_of_nonneg_left ((𝒩.read_stoch e).nrm_mulVec _)
      (one_div_pos.2 𝒩.ρ_pos).le
  · simp [nrm]

theorem one_le_inv_ρ : 1 ≤ 1 / 𝒩.ρ := by
  rw [inv_ρ]
  linarith [𝒩.one_le_L]

/-- A displacement changes the distance from the track by at most its size times `1 / ρ`. -/
theorem nrm_W_add_O_le (v : V) (H : V → D → ℝ) :
    nrm (𝒩.W v H) + 𝒩.O v H ≤ 1 / 𝒩.ρ * size H := by
  have h1 := 𝒩.split v fun u ↦ nrm (H u)
  have h2 := 𝒩.nrm_W_le v H
  have h3 := nrm_nonneg (H v)
  have h4 : 𝒩.O v H ≤ 𝒩.far v fun u ↦ nrm (H u) :=
    𝒩.far_mono v fun u ↦ (le_abs_self _).trans (abs_mass_le _)
  have h5 := 𝒩.far_nonneg v fun u ↦ nrm_nonneg (H u)
  have h6 := 𝒩.one_le_inv_ρ
  rw [size, ← h1]
  nlinarith

end Network

end Steering
