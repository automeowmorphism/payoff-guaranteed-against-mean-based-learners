module

public import Steering.Defs

/-!
# The standing assumptions

If the learner's payoff vectors generate the state space, then no learner action is weakly
dominated. They generate it if every signed unit vector is among them.
-/

@[expose] public section

open scoped PNat NNReal

namespace Steering

variable {m N : ℕ+}

theorem row_mem_learnerCone (uL : Payoffs ℝ m N) (a : Fin m) : uL a ∈ learnerCone uL := by
  refine Submodule.subset_span ⟨.single a, ?_⟩
  ext j
  simp [mixed, Convexity.StdSimplex.single, Finsupp.single_apply]

theorem GeneratesAll.noWeakDominance {uL : Payoffs ℝ m N} (h : GeneratesAll uL) :
    NoWeakDominance uL := by
  rintro j ⟨β, hβ, hd⟩
  have key : ∀ P ∈ learnerCone uL, P j ≤ ∑ i, β.weights i * P i := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨α, rfl⟩ := hP
      calc mixed uL α j ≤ ∑ a, α.weights a * ∑ i, β.weights i * uL a i :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hd a) (α.nonneg a)
        _ = ∑ i, β.weights i * mixed uL α i := by
            simp only [mixed, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    | zero => simp
    | add P Q _ _ hP hQ =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact add_le_add hP hQ
    | smul c P _ hP =>
      have := mul_le_mul_of_nonneg_left hP c.2
      rw [Finset.mul_sum] at this
      refine this.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [Pi.smul_apply, NNReal.smul_def, smul_eq_mul]
      exact mul_left_comm _ _ _
  have := key (Pi.single j 1) (by rw [show learnerCone uL = ⊤ from h]; trivial)
  simp [Pi.single_apply, hβ] at this
  exact absurd this (by norm_num)

theorem generatesAll_of_units {uL : Payoffs ℝ m N}
    (h : ∀ i, (∃ a, uL a = Pi.single i 1) ∧ ∃ a, uL a = -Pi.single i 1) : GeneratesAll uL := by
  refine Submodule.eq_top_iff'.2 fun P ↦ ?_
  have : P = ∑ i, ((P i).toNNReal • (Pi.single i 1 : State N) +
      (-P i).toNNReal • (-Pi.single i 1 : State N)) := by
    ext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, NNReal.smul_def,
      Real.coe_toNNReal', Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      rcases le_total 0 (P j) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · intro i _ hi
      simp [hi.symm]
    · simp
  rw [this]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.add_mem _ ?_ ?_
  · obtain ⟨a, ha⟩ := (h i).1
    exact Submodule.smul_mem _ _ (ha ▸ row_mem_learnerCone uL a)
  · obtain ⟨a, ha⟩ := (h i).2
    exact Submodule.smul_mem _ _ (ha ▸ row_mem_learnerCone uL a)

end Steering
