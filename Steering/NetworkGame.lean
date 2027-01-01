module

public import Steering.Invariant
public import Steering.Typed
public import Steering.Assumptions

/-!
# The game of a network

The learner actions are the coordinates of all blocks and a guard for the source and for each edge.
The optimizer can use an edge, inject at the source, or change one gap.
-/

@[expose] public section

noncomputable section

open Matrix

set_option linter.unusedSectionVars false

namespace Steering.Network

variable {D V E : Type*} [Fintype D] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableEq D] (𝒩 : Network V E D)

/-- The learner actions. -/
abbrev Coord (V E D : Type*) := (V × D) ⊕ Option E

/-- The optimizer actions: transfers, the injection, and the changes of one gap. -/
abbrev Act (V E D : Type*) := (E × D) ⊕ Unit ⊕ (Coord V E D × Bool)

/-- The gap vector of a family of blocks: the guards follow the blocks. -/
def lift (X : V → D → ℝ) : Coord V E D → ℝ :=
  Sum.elim (fun p ↦ X p.1 p.2) (fun g ↦ 𝒩.guard g X)

/-- The gap changes of the optimizer actions. -/
def gaps : Act V E D → Coord V E D → ℝ
  | .inl (e, l) => 𝒩.lift (𝒩.blk e (Pi.single l 1))
  | .inr (.inl _) => 𝒩.lift (𝒩.inj 1)
  | .inr (.inr (i, b)) => if b then Pi.single i 1 else -Pi.single i 1

/-- The learner action in which an optimizer action is meant to be used. -/
def region : Act V E D → Option (Coord V E D)
  | .inl (e, _) => some (.inr (some e))
  | .inr (.inl _) => some (.inr none)
  | .inr (.inr _) => none

/-- The payoff of a transfer to the terminal. -/
def reward : Act V E D → ℝ
  | .inl (e, _) => if 𝒩.tgt e = 𝒩.t then 𝒩.ρ else 0
  | .inr _ => 0

/-- The price of an action outside its region. -/
def penalty : ℝ := 2 * Fintype.card (Coord V E D) * (𝒩.M + 1)

/-- The payoffs of the optimizer. -/
def payoff (a : Act V E D) (j : Coord V E D) : ℝ :=
  if region a = some j then 𝒩.reward a else -𝒩.penalty

theorem guard_add (g : Option E) (X Y : V → D → ℝ) :
    𝒩.guard g (X + Y) = 𝒩.guard g X + 𝒩.guard g Y := by
  cases g <;> simp only [guard, ← Finset.sum_add_distrib, Pi.add_apply, mass_add] <;>
    exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp

theorem guard_smul (g : Option E) (c : ℝ) (X : V → D → ℝ) :
    𝒩.guard g (c • X) = c * 𝒩.guard g X := by
  cases g <;> simp only [guard, Finset.mul_sum, Pi.smul_apply, mass_smul] <;>
    exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp

theorem lift_add (X Y : V → D → ℝ) : 𝒩.lift (X + Y) = 𝒩.lift X + 𝒩.lift Y := by
  funext i
  rcases i with p | g
  · rfl
  · exact 𝒩.guard_add g X Y

theorem lift_smul (c : ℝ) (X : V → D → ℝ) : 𝒩.lift (c • X) = c • 𝒩.lift X := by
  funext i
  rcases i with p | g
  · rfl
  · exact 𝒩.guard_smul g c X

theorem lift_zero : 𝒩.lift (0 : V → D → ℝ) = 0 := by
  have := 𝒩.lift_smul 0 0
  rwa [zero_smul, zero_smul] at this

theorem lift_sum {ι : Type*} (s : Finset ι) (f : ι → V → D → ℝ) :
    𝒩.lift (∑ i ∈ s, f i) = ∑ i ∈ s, 𝒩.lift (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact 𝒩.lift_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lift_add, ih]

theorem blk_eq_sum (e : E) (z : D → ℝ) : 𝒩.blk e z = ∑ l, z l • 𝒩.blk e (Pi.single l 1) := by
  have h : ∀ P : Matrix D D ℝ, P *ᵥ z = ∑ l, z l • P *ᵥ Pi.single l 1 := by
    intro P
    conv_lhs => rw [show z = ∑ l, z l • (Pi.single l 1 : D → ℝ) from by
      ext i
      simp [Pi.single_apply]]
    rw [mulVec_sum]
    simp only [mulVec_smul]
  funext v
  rw [Finset.sum_apply]
  simp only [blk, Pi.smul_apply, smul_sub, Finset.sum_sub_distrib]
  congr 1
  · split_ifs
    · rw [h, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
    · simp
  · split_ifs
    · exact h _
    · simp

theorem inj_eq (a : ℝ) : 𝒩.inj a = a • 𝒩.inj 1 := by
  funext v
  simp only [inj, Pi.smul_apply]
  split_ifs <;> simp

theorem guard_blk (e : E) (z : D → ℝ) : 𝒩.guard (some e) (𝒩.blk e z) = 0 :=
  Finset.sum_eq_zero fun u _ ↦ by
    split_ifs with h
    · rfl
    · rw [not_or] at h
      rw [mass_blk, ite_eq_right h.2, ite_eq_right h.1, sub_zero]

theorem guard_inj (a : ℝ) : 𝒩.guard none (𝒩.inj a) = 0 :=
  Finset.sum_eq_zero fun u _ ↦ by
    split_ifs with h
    · rfl
    · rw [mass_inj, ite_eq_right h]

/-- The blocks of a gap vector. -/
def blocks (x : Coord V E D → ℝ) : V → D → ℝ := fun v l ↦ x (.inl (v, l))

theorem gaps_region {a : Act V E D} {j : Coord V E D} (h : region a = some j) :
    𝒩.gaps a j = 0 := by
  rcases a with ⟨e, l⟩ | _ | ⟨i, b⟩
  · cases h
    exact 𝒩.guard_blk e _
  · cases h
    exact 𝒩.guard_inj 1
  · cases h

theorem abs_guard_le (g : Option E) (H : V → D → ℝ) : |𝒩.guard g H| ≤ size H := by
  cases g <;>
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    split_ifs
    · simpa using nrm_nonneg _
    · exact abs_mass_le _

theorem size_blocks (x : Coord V E D → ℝ) :
    size (blocks x) + ∑ g, |x (.inr g)| = ∑ i, |x i| := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem M_nonneg : 0 ≤ 𝒩.M := by linarith [𝒩.seven_le_M]

/-- The gap changes are at most one. -/
theorem abs_gaps_le (a : Act V E D) (i : Coord V E D) : |𝒩.gaps a i| ≤ 1 := by
  have h01 : ∀ l l' : D, 0 ≤ (Pi.single l 1 : D → ℝ) l' := fun l l' ↦ by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hent : ∀ {P : Matrix D D ℝ}, Stochastic P → ∀ l l', 0 ≤ (P *ᵥ Pi.single l 1) l' ∧
      (P *ᵥ Pi.single l 1) l' ≤ 1 := by
    intro P hP l l'
    have h0 := hP.mulVec_nonneg (h01 l)
    refine ⟨h0 l', ?_⟩
    have h1 := hP.mass_mulVec (Pi.single l 1)
    have h2 : mass (Pi.single l 1 : D → ℝ) = 1 := by simp [mass]
    rw [h2] at h1
    exact (Finset.single_le_sum (fun l _ ↦ h0 l) (Finset.mem_univ l')).trans h1.le
  have hρ := 𝒩.ρ_pos
  have hρ1 := 𝒩.ρ_le_one
  rcases a with ⟨e, l⟩ | _ | ⟨i', b⟩
  · rcases i with ⟨v, l'⟩ | g
    · obtain ⟨h1, h2⟩ := hent (𝒩.make_stoch e) l l'
      obtain ⟨h3, h4⟩ := hent (𝒩.use_stoch e) l l'
      have h5 := mul_nonneg hρ.le h1
      have h6 := (mul_le_mul hρ1 h2 h1 zero_le_one).trans_eq (one_mul 1)
      change |𝒩.blk e (Pi.single l 1) v l'| ≤ 1
      rw [blk, Pi.sub_apply, abs_le]
      split_ifs with h7 h8
      · exact absurd (h8.symm.trans h7) (𝒩.src_ne_tgt e)
      all_goals
        simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        constructor <;> linarith
    · have key : ∀ c : V → Prop, ∀ [DecidablePred c],
          |∑ u, if c u then 0 else mass (𝒩.blk e (Pi.single l 1) u)| ≤ 1 := by
        intro c _
        have hm : mass (Pi.single l 1 : D → ℝ) = 1 := by simp [mass]
        rw [abs_le]
        constructor
        · calc (-1 : ℝ) = ∑ u, if u = 𝒩.src e then -1 else 0 := by simp
            _ ≤ _ := Finset.sum_le_sum fun u _ ↦ by
              rw [mass_blk, hm]
              split_ifs <;> linarith
        · calc _ ≤ ∑ u, if u = 𝒩.tgt e then 1 else 0 := Finset.sum_le_sum fun u _ ↦ by
                rw [mass_blk, hm]
                split_ifs <;> linarith
            _ = (1 : ℝ) := by simp
      cases g
      · exact key _
      · exact key _
  · have hu : ∀ l, 𝒩.unit l ≤ 1 := fun l ↦ by
      rw [← 𝒩.unit_mass]
      exact Finset.single_le_sum (fun l _ ↦ 𝒩.unit_nonneg l) (Finset.mem_univ l)
    rcases i with ⟨v, l'⟩ | g
    · change |𝒩.inj 1 v l'| ≤ 1
      rw [inj, one_smul]
      split_ifs
      · rw [abs_of_nonneg (𝒩.unit_nonneg l')]
        exact hu l'
      · simp
    · have key : ∀ c : V → Prop, ∀ [DecidablePred c],
          |∑ u, if c u then 0 else mass (𝒩.inj 1 u)| ≤ 1 := by
        intro c _
        have h0 : ∀ u, 0 ≤ if c u then 0 else mass (𝒩.inj 1 u) := fun u ↦ by
          rw [mass_inj]
          split_ifs <;> norm_num
        rw [abs_of_nonneg (Finset.sum_nonneg fun u _ ↦ h0 u)]
        calc _ ≤ ∑ u, if u = 𝒩.s then 1 else 0 := Finset.sum_le_sum fun u _ ↦ by
                rw [mass_inj]
                split_ifs <;> norm_num
            _ = (1 : ℝ) := by simp
      cases g
      · exact key _
      · exact key _
  · have : |(Pi.single i' 1 : Coord V E D → ℝ) i| ≤ 1 := by
      rw [Pi.single_apply]
      split_ifs <;> simp
    cases b
    · change |(-Pi.single i' 1 : Coord V E D → ℝ) i| ≤ 1
      rwa [Pi.neg_apply, abs_neg]
    · exact this

/-- One step: a displacement by the intended actions and an error `η` of size `δ`. -/
theorem step_split (s : Act V E D → ℝ) (hs : ∀ a, 0 ≤ s a) (x : Coord V E D → ℝ)
    (j : Coord V E D) (hj : x j = 0) :
    ∃ (B : V → D → ℝ) (η : Coord V E D → ℝ) (δ : ℝ), ∑ i, |η i| ≤ δ ∧
      (fun i ↦ x i + ∑ a, s a * (𝒩.gaps a i - 𝒩.gaps a j)) = x + 𝒩.lift B + η ∧
      ∑ a, s a * 𝒩.payoff a j ≤ mass (B 𝒩.t) + mass (blocks η 𝒩.t) - 𝒩.M * δ ∧
      (B = 0 ∨ (∃ a, 0 ≤ a ∧ B = 𝒩.inj a ∧ x (.inr none) = 0) ∨
        ∃ e z, (∀ l, 0 ≤ z l) ∧ B = 𝒩.blk e z ∧ x (.inr (some e)) = 0) := by
  classical
  -- the errors
  let η : Coord V E D → ℝ := fun i ↦
    ∑ a, if region a = some j then 0 else s a * (𝒩.gaps a i - 𝒩.gaps a j)
  let δ : ℝ := ∑ a, if region a = some j then 0 else
    s a * ∑ i, |𝒩.gaps a i - 𝒩.gaps a j|
  have hη : ∑ i, |η i| ≤ δ := by
    calc ∑ i, |η i| ≤ ∑ i, ∑ a, if region a = some j then 0 else
          s a * |𝒩.gaps a i - 𝒩.gaps a j| := by
          refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs
          · simp
          · rw [abs_mul, abs_of_nonneg (hs a)]
      _ = δ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs
          · simp
          · rw [Finset.mul_sum]
  -- the unintended payoffs
  have hbad : ∀ a, region a ≠ some j → s a * 𝒩.payoff a j ≤
      s a * mass (blocks (fun i ↦ 𝒩.gaps a i - 𝒩.gaps a j) 𝒩.t) -
        𝒩.M * (s a * ∑ i, |𝒩.gaps a i - 𝒩.gaps a j|) := by
    intro a ha
    have h1 : ∑ i, |𝒩.gaps a i - 𝒩.gaps a j| ≤ 2 * Fintype.card (Coord V E D) := by
      calc _ ≤ ∑ _i : Coord V E D, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have h1 := abs_le.1 (𝒩.abs_gaps_le a i)
            have h2 := abs_le.1 (𝒩.abs_gaps_le a j)
            rw [abs_le]
            constructor <;> linarith
        _ = _ := by simp [mul_comm]
    have h2 : -∑ i, |𝒩.gaps a i - 𝒩.gaps a j| ≤
        mass (blocks (fun i ↦ 𝒩.gaps a i - 𝒩.gaps a j) 𝒩.t) := by
      have h3 := abs_mass_le (blocks (fun i ↦ 𝒩.gaps a i - 𝒩.gaps a j) 𝒩.t)
      have h4 : nrm (blocks (fun i ↦ 𝒩.gaps a i - 𝒩.gaps a j) 𝒩.t) ≤
          size (blocks fun i ↦ 𝒩.gaps a i - 𝒩.gaps a j) :=
        Finset.single_le_sum (f := fun u ↦ nrm (blocks (fun i ↦ 𝒩.gaps a i - 𝒩.gaps a j) u))
          (fun u _ ↦ nrm_nonneg _) (Finset.mem_univ 𝒩.t)
      have h5 := size_blocks fun i ↦ 𝒩.gaps a i - 𝒩.gaps a j
      have h6 : 0 ≤ ∑ g : Option E, |𝒩.gaps a (.inr g) - 𝒩.gaps a j| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h7 := neg_abs_le (mass (blocks (fun i ↦ 𝒩.gaps a i - 𝒩.gaps a j) 𝒩.t))
      linarith
    have h3 : 𝒩.payoff a j = -𝒩.penalty := ite_eq_right ha
    have h4 := 𝒩.M_nonneg
    have h5 : 𝒩.payoff a j ≤ mass (blocks (fun i ↦ 𝒩.gaps a i - 𝒩.gaps a j) 𝒩.t) -
        𝒩.M * ∑ i, |𝒩.gaps a i - 𝒩.gaps a j| := by
      rw [h3, penalty]
      nlinarith
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h5 (hs a)
      _ = _ := by ring
  have hηt : mass (blocks η 𝒩.t) = ∑ a, if region a = some j then 0 else
      s a * mass (blocks (fun i ↦ 𝒩.gaps a i - 𝒩.gaps a j) 𝒩.t) := by
    simp only [mass, blocks, η]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · simp
    · rw [Finset.mul_sum]
  have hbad' : (∑ a, if region a = some j then 0 else s a * 𝒩.payoff a j) ≤
      mass (blocks η 𝒩.t) - 𝒩.M * δ := by
    rw [hηt, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    split_ifs with h
    · simp
    · exact hbad a h
  -- it remains to describe the intended actions
  suffices h : ∃ B : V → D → ℝ,
      (∀ i, (∑ a, if region a = some j then s a * 𝒩.gaps a i else 0) = 𝒩.lift B i) ∧
      (∑ a, if region a = some j then s a * 𝒩.reward a else 0) = mass (B 𝒩.t) ∧
      (B = 0 ∨ (∃ a, 0 ≤ a ∧ B = 𝒩.inj a ∧ x (.inr none) = 0) ∨
        ∃ e z, (∀ l, 0 ≤ z l) ∧ B = 𝒩.blk e z ∧ x (.inr (some e)) = 0) by
    obtain ⟨B, h1, h2, h3⟩ := h
    refine ⟨B, η, δ, hη, ?_, ?_, h3⟩
    · funext i
      rw [Pi.add_apply, Pi.add_apply, ← h1, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs with h
      · rw [𝒩.gaps_region h, sub_zero, add_zero]
      · rw [zero_add]
    · rw [← h2, add_sub_assoc]
      refine le_trans (le_of_eq ?_) (add_le_add le_rfl hbad')
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs with h
      · rw [payoff, ite_eq_left h, add_zero]
      · rw [zero_add]
  rcases j with p | _ | e
  · refine ⟨0, fun i ↦ ?_, ?_, .inl rfl⟩
    · rw [lift_zero]
      exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right (by rcases a with _ | _ | _ <;> simp [region])
    · rw [Finset.sum_eq_zero fun a _ ↦ ite_eq_right (by rcases a with _ | _ | _ <;> simp [region])]
      simp [mass]
  · refine ⟨𝒩.inj (s (.inr (.inl ()))), fun i ↦ ?_, ?_, .inr (.inl ⟨_, hs _, rfl, hj⟩)⟩
    · rw [inj_eq, lift_smul]
      simp [Fintype.sum_sum_type, region, gaps]
    · rw [mass_inj, ite_eq_right 𝒩.t_ne_s]
      simp [Fintype.sum_sum_type, region, reward]
  · refine ⟨𝒩.blk e fun l ↦ s (.inl (e, l)), fun i ↦ ?_, ?_,
      .inr (.inr ⟨e, _, fun l ↦ hs _, rfl, hj⟩)⟩
    · rw [blk_eq_sum, lift_sum, Finset.sum_apply]
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, region, gaps, lift_smul]
    · rw [mass_blk, ite_eq_right (𝒩.src_ne_t e).symm, sub_zero]
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, region, reward]
      simp only [mass]
      simp [eq_comm (a := 𝒩.t), Finset.mul_sum, mul_comm]

/-- The facts about a state of a path from the origin. -/
theorem reach_good {n : ℕ} {x : Coord V E D → ℝ} {T R : ℝ}
    (h : LReach 𝒩.gaps 𝒩.payoff n x T R) :
    ∃ ε : ℝ, 0 ≤ ε ∧ R ≤ mass (blocks x 𝒩.t) - 𝒩.M * ε ∧ 𝒩.Good (blocks x) ε ∧
      (∀ g, |x (.inr g) - 𝒩.guard g (blocks x)| ≤ ε) ∧
      (n = 0 → total (blocks x) = 0) ∧
      (n ≤ 1 → total (blocks x) ≤ 𝒩.M * ε ∨ 𝒩.OnTrack (blocks x) ε 𝒩.s 𝒩.unit) := by
  induction h with
  | nil =>
    refine ⟨0, le_rfl, ?_, .inl ?_, ?_, fun _ ↦ ?_, fun _ ↦ .inl ?_⟩
    · simp [mass, blocks]
    · simp [total, mass, blocks]
    · intro g
      have : 𝒩.guard g (blocks (0 : Coord V E D → ℝ)) = 0 := congrFun 𝒩.lift_zero (.inr g)
      simp [this]
    · simp [total, mass, blocks]
    · simp [total, mass, blocks]
  | @snoc n x T R h s hs j hj hy ih =>
    obtain ⟨ε, hε, hR, hG, hg, h0, h1⟩ := ih
    obtain ⟨B, η, δ, hη, hx', hr, hB⟩ := 𝒩.step_split s hs x j hj
    have hsize := size_blocks η
    have hgs : ∀ g, |η (.inr g)| ≤ ∑ g, |η (.inr g)| := fun g ↦
      Finset.single_le_sum (f := fun g ↦ |η (.inr g)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ g)
    have hs0 : 0 ≤ size (blocks η) := Finset.sum_nonneg fun _ _ ↦ nrm_nonneg _
    have hg0 : 0 ≤ ∑ g, |η (.inr g)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hδ : 0 ≤ δ := by linarith
    have hsδ : size (blocks η) ≤ δ := by linarith
    rw [hx']
    have eb : blocks (x + 𝒩.lift B + η) = blocks x + B + blocks η := rfl
    have hX : ∀ u l, 0 ≤ blocks x u l := fun u l ↦ h.nonneg _
    have hguard : ∀ g, x (.inr g) = 0 → 𝒩.guard g (blocks x) ≤ ε := by
      intro g h0
      have := hg g
      rw [h0, zero_sub, abs_neg] at this
      exact (le_abs_self _).trans this
    have hG' : 𝒩.Good (blocks x + B) ε := by
      rcases hB with rfl | ⟨a, ha, rfl, h0⟩ | ⟨e, z, hz, rfl, h0⟩
      · rwa [add_zero]
      · exact .inr ⟨_, _, onTrack_inj hX (hguard _ h0) ha⟩
      · exact hG.blk hX hz (hguard _ h0)
    refine ⟨ε + δ, by linarith, ?_, ?_, ?_, by simp, ?_⟩
    · have : mass (blocks (x + 𝒩.lift B + η) 𝒩.t) =
          mass (blocks x 𝒩.t) + mass (B 𝒩.t) + mass (blocks η 𝒩.t) := by
        rw [eb, Pi.add_apply, Pi.add_apply, mass_add, mass_add]
      rw [this]
      linarith
    · rw [eb]
      rcases hG' with h | ⟨v, y, h⟩
      · exact .inl (small_perturb h hsδ)
      · exact .inr ⟨v, y, h.perturb hsδ⟩
    · intro g
      have e1 : (x + 𝒩.lift B + η) (.inr g) - 𝒩.guard g (blocks (x + 𝒩.lift B + η)) =
          (x (.inr g) - 𝒩.guard g (blocks x)) + (η (.inr g) - 𝒩.guard g (blocks η)) := by
        rw [eb, guard_add, guard_add]
        simp only [Pi.add_apply, lift, Sum.elim_inr]
        ring
      rw [e1]
      have h2 := abs_add_le (x (.inr g) - 𝒩.guard g (blocks x)) (η (.inr g) - 𝒩.guard g (blocks η))
      have h3 := abs_sub (η (.inr g)) (𝒩.guard g (blocks η))
      have h4 := 𝒩.abs_guard_le g (blocks η)
      have h5 := hg g
      have h6 := hgs g
      linarith
    · intro hn
      have h00 := h0 (by lia)
      have hM : 0 ≤ 𝒩.M * ε := mul_nonneg 𝒩.M_nonneg hε
      rw [eb]
      rcases hB with rfl | ⟨a, ha, rfl, h0⟩ | ⟨e, z, hz, rfl, h0⟩
      · exact .inl (small_perturb (by rw [add_zero]; linarith) hsδ)
      · exact .inr ((onTrack_inj hX (hguard _ h0) ha).perturb hsδ)
      · refine .inl (small_perturb ?_ hsδ)
        rw [total_add, total_blk]
        have := mul_le_of_le_one_left (mass_nonneg hz) 𝒩.ρ_le_one
        linarith

/-- If the track does not reach the terminal, no path has a positive payoff. -/
theorem payoff_nonpos (hT : ∀ y, ¬ 𝒩.Track 𝒩.t y) {n : ℕ} {x : Coord V E D → ℝ} {T R : ℝ}
    (h : LReach 𝒩.gaps 𝒩.payoff n x T R) : R ≤ 0 := by
  obtain ⟨ε, hε, hR, hG, -⟩ := 𝒩.reach_good h
  have := hG.mass_t_le (fun u l ↦ h.nonneg _) hε hT
  linarith

/-- One step never has a positive payoff. -/
theorem payoff_nonpos_one {x : Coord V E D → ℝ} {T R : ℝ}
    (h : LReach 𝒩.gaps 𝒩.payoff 1 x T R) : R ≤ 0 := by
  obtain ⟨ε, hε, hR, -, -, -, h1⟩ := 𝒩.reach_good h
  have hX : ∀ u l, 0 ≤ blocks x u l := fun u l ↦ h.nonneg _
  rcases h1 le_rfl with h1 | h1
  · have : mass (blocks x 𝒩.t) ≤ total (blocks x) :=
      Finset.single_le_sum (f := fun u ↦ mass (blocks x u)) (fun u _ ↦ mass_nonneg (hX u))
        (Finset.mem_univ 𝒩.t)
    linarith
  · have := h1.mass_t_le hX hε
    linarith

/-! ## Following the track -/

/-- The vertices and vectors that can be reached from the source without an error. -/
inductive Chain : V → (D → ℝ) → Prop
  | start : Chain 𝒩.s 𝒩.unit
  | step {e : E} {z : D → ℝ} (h : Chain (𝒩.src e) (𝒩.use e *ᵥ z)) (hz : ∀ l, 0 ≤ z l) :
      Chain (𝒩.tgt e) (𝒩.make e *ᵥ z)

/-- All mass at one vertex. -/
def onlyAt (v : V) (y : D → ℝ) : V → D → ℝ := fun u ↦ if u = v then y else 0

theorem lift_nonneg {X : V → D → ℝ} (h : ∀ u l, 0 ≤ X u l) (i : Coord V E D) : 0 ≤ 𝒩.lift X i := by
  rcases i with p | g | g
  · exact h _ _
  all_goals exact Finset.sum_nonneg fun u _ ↦ by split_ifs <;> simp [mass_nonneg (h u)]

theorem onlyAt_nonneg {v : V} {y : D → ℝ} (h : ∀ l, 0 ≤ y l) (u : V) (l : D) :
    0 ≤ onlyAt v y u l := by
  rw [onlyAt]
  split_ifs
  · exact h l
  · exact le_rfl

theorem Chain.exists_reach {v : V} {y : D → ℝ} (h : 𝒩.Chain v y) : (∀ l, 0 ≤ y l) ∧ mass y = 1 ∧
    ∃ n : ℕ, ∃ T R a : ℝ, 0 < a ∧ 0 < T ∧ 0 ≤ R ∧ (v = 𝒩.t → 0 < R) ∧
      LReach 𝒩.gaps 𝒩.payoff n (𝒩.lift (onlyAt v (a • y))) T R := by
  classical
  induction h with
  | start =>
    refine ⟨𝒩.unit_nonneg, 𝒩.unit_mass, 1, 1, 0, 1, one_pos, one_pos, le_rfl,
      fun h ↦ absurd h 𝒩.t_ne_s.symm, ?_⟩
    have hr : region (V := V) (E := E) (D := D) (.inr (.inl ())) = some (.inr none) := rfl
    have e1 : 𝒩.gaps (.inr (.inl ())) = 𝒩.lift (onlyAt 𝒩.s ((1 : ℝ) • 𝒩.unit)) := rfl
    have e2 : ∀ i, (0 : Coord V E D → ℝ) i + ∑ a, (Pi.single (.inr (.inl ())) 1 : Act V E D → ℝ) a *
        (𝒩.gaps a i - 𝒩.gaps a (.inr none)) = 𝒩.lift (onlyAt 𝒩.s ((1 : ℝ) • 𝒩.unit)) i := by
      intro i
      rw [Finset.sum_eq_single (.inr (.inl ()))]
      · rw [𝒩.gaps_region hr, e1]
        simp
      · intro a _ ha
        simp [ha]
      · simp
    have := (LReach.nil (d := 𝒩.gaps) (r := 𝒩.payoff)).snoc (Pi.single (.inr (.inl ())) 1)
      (fun a ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num) (.inr none) rfl
      (fun i ↦ by
        rw [e2]
        exact 𝒩.lift_nonneg (onlyAt_nonneg (by simpa using 𝒩.unit_nonneg)) i)
    rw [funext e2] at this
    convert this using 1
    · simp
    · rw [Finset.sum_eq_single (.inr (.inl ()))]
      · rw [payoff, ite_eq_left hr]
        simp [reward]
      · intro a _ ha
        simp [ha]
      · simp
  | @step e z h hz ih =>
    obtain ⟨hy, hm, n, T, R, a, ha, hT, hR, -, hreach⟩ := ih
    have hz1 : mass z = 1 := by rwa [(𝒩.use_stoch e).mass_mulVec] at hm
    have hρ := 𝒩.ρ_pos
    refine ⟨(𝒩.make_stoch e).mulVec_nonneg hz, by rwa [(𝒩.make_stoch e).mass_mulVec],
      n + 1, T + a, R + a * (if 𝒩.tgt e = 𝒩.t then 𝒩.ρ else 0), 𝒩.ρ * a, mul_pos hρ ha,
      by linarith, ?_, ?_, ?_⟩
    · split_ifs <;> positivity
    · intro h
      rw [ite_eq_left h]
      positivity
    · let s : Act V E D → ℝ := Sum.elim (fun p ↦ if p.1 = e then a * z p.2 else 0) fun _ ↦ 0
      have hsum : ∀ f : Act V E D → ℝ, ∑ b, s b * f b = ∑ l, a * z l * f (.inl (e, l)) := by
        intro f
        simp [s, Fintype.sum_sum_type, Fintype.sum_prod_type]
      have e0 : onlyAt (𝒩.src e) (a • 𝒩.use e *ᵥ z) + 𝒩.blk e (a • z) =
          onlyAt (𝒩.tgt e) ((𝒩.ρ * a) • 𝒩.make e *ᵥ z) := by
        funext v
        simp only [onlyAt, blk, Pi.add_apply, mulVec_smul, smul_smul]
        split_ifs <;> simp
      have hj : 𝒩.lift (onlyAt (𝒩.src e) (a • 𝒩.use e *ᵥ z)) (.inr (some e)) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        split_ifs with h
        · rfl
        · rw [not_or] at h
          simp [onlyAt, h.1, mass]
      have e2 : ∀ i, 𝒩.lift (onlyAt (𝒩.src e) (a • 𝒩.use e *ᵥ z)) i +
          ∑ b, s b * (𝒩.gaps b i - 𝒩.gaps b (.inr (some e))) =
          𝒩.lift (onlyAt (𝒩.tgt e) ((𝒩.ρ * a) • 𝒩.make e *ᵥ z)) i := by
        intro i
        rw [hsum, ← e0, lift_add, Pi.add_apply, blk_eq_sum, lift_sum, Finset.sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [𝒩.gaps_region (a := .inl (e, l)) rfl, sub_zero, lift_smul]
        rfl
      have := hreach.snoc s (fun b ↦ by
          rcases b with ⟨e', l⟩ | b
          · change 0 ≤ if e' = e then a * z l else 0
            split_ifs
            · exact mul_nonneg ha.le (hz l)
            · exact le_rfl
          · exact le_rfl) (.inr (some e)) hj
        (fun i ↦ by
          rw [e2]
          exact 𝒩.lift_nonneg (onlyAt_nonneg fun l ↦ mul_nonneg (mul_pos hρ ha).le
            ((𝒩.make_stoch e).mulVec_nonneg hz l)) i)
      rw [funext e2] at this
      convert this using 1
      · have := hsum fun _ ↦ 1
        simp only [mul_one] at this
        rw [this, ← Finset.mul_sum]
        change T + a = T + a * mass z
        rw [hz1, mul_one]
      · rw [hsum]
        have : ∀ l, 𝒩.payoff (.inl (e, l)) (.inr (some e)) = if 𝒩.tgt e = 𝒩.t then 𝒩.ρ else 0 :=
          fun l ↦ ite_eq_left rfl
        simp only [this, ← Finset.sum_mul, ← Finset.mul_sum]
        change _ = R + a * mass z * _
        rw [hz1, mul_one]

/-! ## The value of the game -/

theorem penalty_pos [Nonempty V] [Nonempty D] : 0 < 𝒩.penalty := by
  have := 𝒩.M_nonneg
  have : 0 < Fintype.card (Coord V E D) := Fintype.card_pos
  rw [penalty]
  positivity

theorem _root_.Steering.LReach.map_payoff {A I : Type*} [Fintype A] {d r : A → I → ℝ} {n : ℕ}
    {y : I → ℝ} {T R : ℝ} (h : LReach d r n y T R) (c : ℝ) :
    LReach d (fun a j ↦ c * r a j) n y T (c * R) := by
  induction h with
  | nil => simpa using LReach.nil
  | snoc _ s hs j hj hy ih =>
    have := ih.snoc s hs j hj hy
    convert this using 1
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable {m N : ℕ+} {G : Game m N} (eA : Fin m ≃ Act V E D) (eI : Fin N ≃ Coord V E D)
  (hL : ∀ a i, G.uL a i = -𝒩.gaps (eA a) (eI i)) {c : ℝ} (hc : 0 < c)
  (hO : ∀ a i, G.uO a i = c * 𝒩.payoff (eA a) (eI i))

include hL in
theorem generatesAll : GeneratesAll G.uL := by
  refine generatesAll_of_units fun i ↦ ?_
  constructor
  · refine ⟨eA.symm (.inr (.inr (eI i, false))), ?_⟩
    funext j
    rw [hL]
    simp [gaps, Pi.single_apply]
  · refine ⟨eA.symm (.inr (.inr (eI i, true))), ?_⟩
    funext j
    rw [hL]
    simp [gaps, Pi.single_apply]

include hc hL hO in
theorem reach_iff {n : ℕ} {y : State N} {T R : ℝ} (h : Reach G 0 n y T R) :
    LReach 𝒩.gaps 𝒩.payoff n (fun i ↦ y (eI.symm i)) T (c⁻¹ * R) := by
  have := (h.toLabels (r := fun a j ↦ c * 𝒩.payoff a j) eA eI hL hO).map_payoff c⁻¹
  simpa [inv_mul_cancel_left₀ hc.ne'] using this

include hc hL hO in
theorem V_eq_zero : Steering.V G = 0 := by
  apply le_antisymm
  · refine V_le fun y R h ↦ ?_
    have := 𝒩.payoff_nonpos_one (𝒩.reach_iff eA eI hL hc hO h)
    by_contra hR
    push Not at hR
    exact absurd this (not_le.2 (by positivity))
  · have hr : region (V := V) (E := E) (D := D) (.inr (.inl ())) = some (.inr none) := rfl
    have hsingle : ∀ (u : Payoffs ℝ m N) (a : Fin m) (j : Fin N),
        mixed u (.single a) j = u a j := by
      intro u a j
      simp [mixed, Convexity.StdSimplex.single, Finsupp.single_apply]
    have hS : mixed G.uL (.single (eA.symm (.inr (.inl ())))) ∈ S (eI.symm (.inr none)) := by
      intro i
      rw [hsingle, hsingle, hL, hL]
      simp only [Equiv.apply_symm_apply]
      rw [𝒩.gaps_region hr]
      have : 0 ≤ 𝒩.gaps (.inr (.inl ())) (eI i) := by
        refine 𝒩.lift_nonneg (fun u l ↦ ?_) _
        rw [inj, one_smul]
        split_ifs
        · exact 𝒩.unit_nonneg l
        · exact le_rfl
      linarith
    have := le_V hS
    rw [hsingle, hO] at this
    simpa [payoff, hr, reward] using this

include hc hL hO in
theorem Ustar_nonpos (hT : ∀ y, ¬ 𝒩.Track 𝒩.t y) : Ustar G ≤ 0 := by
  refine Ustar_le fun n y R h ↦ ?_
  have := 𝒩.payoff_nonpos hT (𝒩.reach_iff eA eI hL hc hO h)
  by_contra hR
  push Not at hR
  exact absurd this (not_le.2 (by positivity))

include hc hL hO in
theorem Ustar_pos {y : D → ℝ} (h : 𝒩.Chain 𝒩.t y) : 0 < Ustar G := by
  obtain ⟨-, -, n, T, R, a, -, hT, -, hR, hreach⟩ := h.exists_reach
  have h1 := (hreach.map_payoff c).toReach eA eI hL hO
  have hR := hR rfl
  exact lt_of_lt_of_le (by positivity) (le_Ustar h1 hT)

end Steering.Network
