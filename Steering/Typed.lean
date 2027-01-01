module

public import Steering.Gap

/-!
# Games with labelled actions

The actions of both players are elements of finite types. Each optimizer action has a vector of
gap changes and a vector of rewards.
-/

@[expose] public section

noncomputable section

open scoped PNat

namespace Steering

variable {A I : Type*} [Fintype A]

/-- `LReach d r n y T R`: some path of `n` steps leads from the origin to the gaps `y`, with total
duration `T` and total payoff `R`, when action `a` has gap changes `d a` and rewards `r a`. -/
inductive LReach (d r : A → I → ℝ) : ℕ → (I → ℝ) → ℝ → ℝ → Prop
  | nil : LReach d r 0 0 0 0
  | snoc {n : ℕ} {y : I → ℝ} {T R : ℝ} (h : LReach d r n y T R) (s : A → ℝ)
      (hs : ∀ a, 0 ≤ s a) (j : I) (hj : y j = 0)
      (hy : ∀ i, 0 ≤ y i + ∑ a, s a * (d a i - d a j)) :
      LReach d r (n + 1) (fun i ↦ y i + ∑ a, s a * (d a i - d a j)) (T + ∑ a, s a)
        (R + ∑ a, s a * r a j)

theorem LReach.nonneg {d r : A → I → ℝ} {n : ℕ} {y : I → ℝ} {T R : ℝ} (h : LReach d r n y T R)
    (i : I) : 0 ≤ y i := by
  cases h with
  | nil => exact le_rfl
  | snoc _ _ _ _ _ hy => exact hy i

variable {m N : ℕ+} {G : Game m N}

theorem Reach.toLabels {d r : A → I → ℝ} (eA : Fin m ≃ A) (eI : Fin N ≃ I)
    (hL : ∀ a i, G.uL a i = -d (eA a) (eI i)) (hO : ∀ a i, G.uO a i = r (eA a) (eI i))
    {n : ℕ} {y : State N} {T R : ℝ} (h : Reach G 0 n y T R) :
    LReach d r n (fun i ↦ y (eI.symm i)) T R := by
  induction h with
  | nil => exact .nil
  | @snoc n y T R h s hs j hj hy ih =>
    have e1 : ∀ i, move G y s j (eI.symm i) = y (eI.symm i) +
        ∑ a, s (eA.symm a) * (d a i - d a (eI j)) := by
      intro i
      rw [move, ← eA.sum_comp]
      simp [hL]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have := ih.snoc (fun a ↦ s (eA.symm a)) (fun _ ↦ hs _) (eI j) (by simpa using hj)
      (fun i ↦ by rw [← e1]; exact hy _)
    simp only [← e1] at this
    rw [← eA.sum_comp, ← eA.sum_comp] at this
    simpa [hO] using this

theorem LReach.toReach {d r : A → I → ℝ} (eA : Fin m ≃ A) (eI : Fin N ≃ I)
    (hL : ∀ a i, G.uL a i = -d (eA a) (eI i)) (hO : ∀ a i, G.uO a i = r (eA a) (eI i))
    {n : ℕ} {y : I → ℝ} {T R : ℝ} (h : LReach d r n y T R) :
    Reach G 0 n (fun i ↦ y (eI i)) T R := by
  induction h with
  | nil => exact .nil
  | @snoc n y T R h s hs j hj hy ih =>
    have e1 : ∀ i, move G (fun i ↦ y (eI i)) (fun a ↦ s (eA a)) (eI.symm j) i = y (eI i) +
        ∑ a, s a * (d a (eI i) - d a j) := by
      intro i
      rw [move, ← eA.sum_comp]
      simp [hL]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have := ih.snoc (fun a ↦ s (eA a)) (fun _ ↦ hs _) (eI.symm j) (by simpa using hj)
      (fun i ↦ by rw [e1]; exact hy _)
    rw [show move G (fun i ↦ y (eI i)) (fun a ↦ s (eA a)) (eI.symm j) = fun i ↦ y (eI i) +
        ∑ a, s a * (d a (eI i) - d a j) from funext e1] at this
    rw [← eA.sum_comp s, ← eA.sum_comp fun a ↦ s a * r a j]
    simpa [hO] using this

/-- A mixed action and a best response to it are a step of duration one from the origin. -/
theorem V_le {u : ℝ} (h : ∀ y R, Reach G 0 1 y 1 R → R ≤ u) : V G ≤ u := by
  have key : ∀ (α : Mixed m) (j : Fin N), mixed G.uL α ∈ S j → mixed G.uO α j ≤ u := by
    intro α j hj
    have := (Reach.nil (G := G) (x := 0)).snoc (fun a ↦ α.weights a) (fun a ↦ α.nonneg a) j rfl
      (fun i ↦ by
        have := hj i
        simp only [move, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
        simpa [mixed] using this)
    rw [Convexity.StdSimplex.total_of_fintype, zero_add, zero_add, zero_add] at this
    exact h _ _ this
  obtain ⟨j, hj⟩ := exists_mem_S (mixed G.uL (.single 0))
  refine csSup_le ⟨_, _, j, hj, rfl⟩ ?_
  rintro _ ⟨α, j, hj, rfl⟩
  exact key α j hj

theorem le_V {α : Mixed m} {j : Fin N} (hj : mixed G.uL α ∈ S j) : mixed G.uO α j ≤ V G := by
  obtain ⟨B, -, hB⟩ := exists_bound G
  refine le_csSup ⟨B, ?_⟩ ⟨α, j, hj, rfl⟩
  rintro _ ⟨α, j, -, rfl⟩
  calc mixed G.uO α j ≤ ∑ a, α.weights a * B :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB a j)) (α.nonneg a)
    _ = B := by rw [← Finset.sum_mul, Convexity.StdSimplex.total_of_fintype, one_mul]

end Steering
