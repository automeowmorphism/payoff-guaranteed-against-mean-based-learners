module

public import Steering.Code
public import Steering.Gap

/-!
# Strategies with rational numbers

Every payoff below the value is also below the payoff of a strategy with rational amounts, and a
search finds such strategies.
-/

@[expose] public section

noncomputable section

namespace Steering

/-! ## Rational approximation that keeps linear equations -/

/-- Linear maps to the rational numbers that move finitely many real numbers only a little. -/
theorem exists_approx (F : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, φ 1 = 1 ∧ ∀ r ∈ F, |(φ r : ℝ) - r| < ε := by
  classical
  have h1 : LinearIndepOn ℚ id ({1} : Set ℝ) := LinearIndepOn.singleton one_ne_zero
  let b := Module.Basis.extend h1
  have hb : ∀ x, b x = x := fun x ↦ Module.Basis.extend_apply_self h1 x
  let C : ℝ := ∑ r ∈ F, (b.repr r).sum fun _ c ↦ |(c : ℝ)|
  have hC : ∀ r ∈ F, (b.repr r).sum (fun _ c ↦ |(c : ℝ)|) ≤ C := fun r hr ↦
    Finset.single_le_sum (f := fun r ↦ (b.repr r).sum fun _ c ↦ |(c : ℝ)|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hr
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hδ : 0 < ε / (C + 1) := by positivity
  have : ∀ x : ℝ, ∃ q : ℚ, |(q : ℝ) - x| ≤ ε / (C + 1) ∧ (x = 1 → q = 1) := by
    intro x
    by_cases hx : x = 1
    · exact ⟨1, by simp [hx, hδ.le], fun _ ↦ rfl⟩
    · obtain ⟨q, h, h'⟩ := exists_rat_btwn (show x < x + ε / (C + 1) by linarith)
      exact ⟨q, abs_le.2 ⟨by linarith, by linarith⟩, fun h ↦ absurd h hx⟩
  choose q hq hq1 using this
  refine ⟨b.constr ℚ fun x ↦ q x, ?_, fun r hr ↦ ?_⟩
  · have hm : (1 : ℝ) ∈ h1.extend (Set.subset_univ _) := h1.subset_extend _ rfl
    have := b.constr_basis ℚ (fun x ↦ q x) ⟨1, hm⟩
    rw [hb] at this
    rw [this]
    exact hq1 _ rfl
  · have e1 : ((b.constr ℚ (fun x ↦ q x) r : ℚ) : ℝ) =
        (b.repr r).sum fun x c ↦ (c : ℝ) * q x := by
      rw [Module.Basis.constr_apply]
      simp [Finsupp.sum]
    have e2 : r = (b.repr r).sum fun x c ↦ (c : ℝ) * x := by
      conv_lhs => rw [← b.linearCombination_repr r]
      rw [Finsupp.linearCombination_apply]
      simp [Finsupp.sum, hb, Rat.smul_def]
    have e3 : ((b.constr ℚ (fun x ↦ q x) r : ℚ) : ℝ) - r =
        ∑ x ∈ (b.repr r).support, (b.repr r x : ℝ) * (q x - x) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [show ∑ x ∈ (b.repr r).support, (b.repr r x : ℝ) * (x : ℝ) = r from e2.symm, e1]
      rfl
    rw [e3]
    have h2 : |∑ x ∈ (b.repr r).support, (b.repr r x : ℝ) * (q x - x)| ≤ C * (ε / (C + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC r hr) hδ.le)
      rw [Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hq x) (abs_nonneg _)
    refine h2.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

/-- Such maps can keep the signs of the given numbers. -/
theorem exists_approx' (F : Finset ℝ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, φ 1 = 1 ∧ (∀ r ∈ F, 0 ≤ r → 0 ≤ φ r) ∧ |(φ r : ℝ) - r| < ε := by
  classical
  have : ∃ ρ > 0, ∀ r ∈ F, 0 < r → ρ ≤ r := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a s _ ih =>
      obtain ⟨ρ, hρ, h⟩ := ih
      by_cases ha : 0 < a
      · refine ⟨min ρ a, lt_min hρ ha, fun r hr h0 ↦ ?_⟩
        rcases Finset.mem_insert.1 hr with rfl | hr
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h r hr h0)
      · refine ⟨ρ, hρ, fun r hr h0 ↦ ?_⟩
        rcases Finset.mem_insert.1 hr with rfl | hr
        · exact absurd h0 ha
        · exact h r hr h0
  obtain ⟨ρ, hρ, h⟩ := this
  obtain ⟨φ, h1, h2⟩ := exists_approx (insert r F) (lt_min hε hρ)
  refine ⟨φ, h1, fun r hr h0 ↦ ?_, (h2 r (Finset.mem_insert_self _ _)).trans_le (min_le_left _ _)⟩
  rcases h0.eq_or_lt with rfl | h0
  · simp
  · have h3 := (h2 r (Finset.mem_insert_of_mem hr)).trans_le (min_le_right _ _)
    have h4 := (abs_lt.1 h3).1
    have h5 := h r hr h0
    have : (0 : ℝ) ≤ φ r := by linarith
    exact_mod_cast this

/-! ## Coded paths -/

/-- The entry for the actions `a` and `j` in the list of all entries. -/
def pay (n : ℕ) (u : List ℚ) (a j : ℕ) : ℚ := u.getD (a * (n + 1) + j) 0

/-- A coded path: `((((m, n), uO, uL), k), y)` and duration and payoff. -/
abbrev PJ := ((((ℕ × ℕ) × List ℚ × List ℚ) × ℕ) × List ℚ) × ℚ × ℚ

/-- The path without steps. -/
def PBase (p : PJ) : Prop :=
  p.1.1.2 = 0 ∧ (∀ i < p.1.1.1.1.2 + 1, p.1.2.getD i 0 = 0) ∧ p.2.1 = 0 ∧ p.2.2 = 0

/-- One more step after the path `q`. -/
def PNext (p q : PJ) : Prop :=
  q.1.1.1 = p.1.1.1 ∧ p.1.1.2 = q.1.1.2 + 1 ∧ ∃ s : List ℚ, (∀ a < p.1.1.1.1.1, 0 ≤ s.getD a 0) ∧
    ∃ j < p.1.1.1.1.2 + 1, q.1.2.getD j 0 = 0 ∧
      (∀ i < p.1.1.1.1.2 + 1, 0 ≤ p.1.2.getD i 0 ∧
        p.1.2.getD i 0 = q.1.2.getD i 0 + ∑ a ∈ Finset.range p.1.1.1.1.1, s.getD a 0 *
          (pay p.1.1.1.1.2 p.1.1.1.2.2 a j - pay p.1.1.1.1.2 p.1.1.1.2.2 a i)) ∧
      p.2.1 = q.2.1 + ∑ a ∈ Finset.range p.1.1.1.1.1, s.getD a 0 ∧
      p.2.2 = q.2.2 + ∑ a ∈ Finset.range p.1.1.1.1.1, s.getD a 0 *
        pay p.1.1.1.1.2 p.1.1.1.2.1 a j

/-- The first entry of a list. -/
def pj (w : List PJ) : PJ := w.getD 0 (((((0, 0), [], []), 0), []), 0, 0)

/-- A path in which all numbers are rational. -/
inductive RPath : PJ → Prop
  | base (p : PJ) (h : PBase p) : RPath p
  | step (p q : PJ) (h : PNext p q) (h' : RPath q) : RPath p

section

variable {α : Type*} [Primcodable α]

attribute [local irreducible] Computable

@[fun_prop]
theorem computable_pay {n a j : α → ℕ} {u : α → List ℚ} (hn : Computable n) (hu : Computable u)
    (ha : Computable a) (hj : Computable j) : Computable fun q ↦ pay (n q) (u q) (a q) (j q) := by
  unfold pay
  fun_prop

@[fun_prop]
theorem computable_pj {w : α → List PJ} (hw : Computable w) : Computable fun a ↦ pj (w a) :=
  Cp.getD hw (.const 0)

theorem search_pNext : Search fun q : PJ × PJ ↦ PNext q.1 q.2 := by
  unfold PNext
  refine Search.and ?_ (Search.and (by srch) (Search.ex (by srch)))
  classical
  exact Search.eq (by fun_prop) (by fun_prop)

theorem search_rPath : Search RPath := by
  classical
  refine Search.rec (J := PJ) (P := RPath) (fun p ↦ p.1.1.2) (base := PBase)
    (step := fun p w ↦ w.length = 1 ∧ PNext p (pj w)) (Dcd.search (by unfold PBase; dcd))
    (Search.and (by srch) (search_pNext.comp (f := fun q : PJ × List PJ ↦ (q.1, pj q.2))
      (by fun_prop))) ?_ fun p ↦ ⟨?_, ?_⟩
  · rintro p w ⟨hw, h⟩ y hy
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hw
    rw [List.mem_singleton.1 hy, h.2.1]
    exact Nat.lt_succ_self _
  · rintro (⟨_, h⟩ | ⟨_, q, h, h'⟩)
    · exact .inl h
    · exact .inr ⟨[q], ⟨rfl, h⟩, by simpa using h'⟩
  · rintro (h | ⟨w, ⟨hw, h⟩, h'⟩)
    · exact .base _ h
    · obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hw
      exact .step _ _ h (h' _ (List.mem_singleton.2 rfl))

end

variable {m : ℕ+} {n : ℕ} {G : Game m n.succPNat} {O L : List ℚ}

theorem RPath.reach (hO : ∀ a j, G.uO a j = pay n O a j) (hL : ∀ a j, G.uL a j = pay n L a j)
    {p : PJ} (h : RPath p) (e : p.1.1.1 = (((m : ℕ), n), O, L)) :
    Reach G 0 p.1.1.2 (cst (pt n p.1.2)) p.2.1 p.2.2 := by
  induction h with
  | base p h =>
    obtain ⟨⟨⟨d, k⟩, y⟩, T, R⟩ := p
    obtain ⟨h1, h2, h3, h4⟩ := h
    dsimp only at *
    subst e h1 h3 h4
    have : cst (pt n y) = (0 : Fin (n + 1) → ℝ) := by
      ext i
      simpa [cst, pt] using h2 i i.2
    refine (congrArg (fun z : State n.succPNat ↦ Reach G 0 0 z ((0 : ℚ) : ℝ) ((0 : ℚ) : ℝ))
      this).mpr ?_
    rw [Rat.cast_zero]
    exact .nil
  | step p q h h' ih =>
    obtain ⟨⟨⟨d, k⟩, y⟩, T, R⟩ := p
    obtain ⟨⟨⟨d', k'⟩, y'⟩, T', R'⟩ := q
    obtain ⟨h1, h2, s, hs, j, hj, hyj, hy, hT, hR⟩ := h
    dsimp only at *
    subst h1 e h2
    have h3 := ih rfl
    have e : move G (cst (pt n y')) (fun a ↦ (s.getD a 0 : ℝ)) ⟨j, hj⟩ = cst (pt n y) := by
      ext i
      have := (hy i i.2).2
      rw [Finset.sum_range] at this
      simp only [move, hL, cst, pt, this]
      push_cast
      rfl
    have h4 := h3.snoc (fun a ↦ (s.getD a 0 : ℝ)) (fun a ↦ by exact_mod_cast hs a a.2) ⟨j, hj⟩
      (by simp only [cst, pt, hyj, Rat.cast_zero]) (fun i ↦ by
        rw [e]
        simp only [cst, pt]
        exact_mod_cast (hy i i.2).1)
    rw [e] at h4
    rw [Finset.sum_range] at hT hR
    have eT : (T : ℝ) = T' + ∑ a : Fin m, (s.getD a 0 : ℝ) := by
      rw [hT]
      push_cast
      rfl
    have eR : (R : ℝ) = R' + ∑ a : Fin m, (s.getD a 0 : ℝ) * G.uO a ⟨j, hj⟩ := by
      rw [hR]
      simp only [hO]
      push_cast
      rfl
    rw [eT, eR]
    exact h4

/-- The image of a path under a rational linear map that keeps some signs. -/
theorem Reach.exists_signs (hO : ∀ a j, G.uO a j = pay n O a j)
    (hL : ∀ a j, G.uL a j = pay n L a j) {k : ℕ} {y : State n.succPNat} {T R : ℝ}
    (h : Reach G 0 k y T R) :
    ∃ F : Finset ℝ, ∀ φ : ℝ →ₗ[ℚ] ℚ, (∀ r ∈ F, 0 ≤ r → 0 ≤ φ r) → ∀ Y : List ℚ,
      (∀ i : Fin (n + 1), Y.getD i 0 = φ (y i)) →
        RPath ((((((m : ℕ), n), O, L), k), Y), φ T, φ R) := by
  classical
  have hmul : ∀ (φ : ℝ →ₗ[ℚ] ℚ) (q : ℚ) (r : ℝ), φ (r * q) = φ r * q := fun φ q r ↦ by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  induction h with
  | nil =>
    refine ⟨∅, fun φ _ Y hY ↦ .base _ ⟨rfl, fun i hi ↦ ?_, map_zero φ, map_zero φ⟩⟩
    exact (hY ⟨i, hi⟩).trans (map_zero φ)
  | @snoc k y T R h s hs j hj hy ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨F ∪ (Finset.univ.image s ∪ Finset.univ.image (move G y s j)), fun φ hφ Y hY ↦ ?_⟩
    obtain ⟨Y', hY'⟩ := exists_pt (n := n) fun i ↦ φ (y i)
    obtain ⟨s', hs'⟩ : ∃ s' : List ℚ, ∀ a : Fin m, s'.getD a 0 = φ (s a) :=
      ⟨List.ofFn fun a ↦ φ (s a), fun a ↦ by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact a.2), List.getElem_ofFn]⟩
    have hY'' : ∀ i : Fin (n + 1), Y'.getD i 0 = φ (y i) := fun i ↦ congrFun hY' i
    refine .step _ ((((((m : ℕ), n), O, L), k), Y'), φ T, φ R)
      ⟨rfl, rfl, s', fun a ha ↦ ?_, j, j.2, ?_, fun i hi ↦ ⟨?_, ?_⟩, ?_, ?_⟩
      (hF φ (fun r hr ↦ hφ r (Finset.mem_union_left _ hr)) Y' hY'')
    · rw [hs' ⟨a, ha⟩]
      exact hφ _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) (hs _)
    · exact (hY'' j).trans (by rw [hj, map_zero])
    · rw [hY ⟨i, hi⟩]
      exact hφ _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) (hy _)
    · dsimp only
      have e : move G y s j ⟨i, hi⟩ =
        y ⟨i, hi⟩ + ∑ a, s a * (G.uL a j - G.uL a ⟨i, hi⟩) := rfl
      rw [hY ⟨i, hi⟩, hY'' ⟨i, hi⟩, Finset.sum_range]
      refine (congrArg φ e).trans ?_
      rw [map_add, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hL, hL, hs' a, ← hmul]
      push_cast
      rfl
    · dsimp only
      rw [map_add, map_sum, Finset.sum_range]
      simp only [hs']
    · dsimp only
      rw [map_add, map_sum, Finset.sum_range]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hO, hs' a, ← hmul]

theorem exists_rPath (hO : ∀ a j, G.uO a j = pay n O a j) (hL : ∀ a j, G.uL a j = pay n L a j)
    {u : ℝ} (hu : u < Ustar G) :
    ∃ (k : ℕ) (Y : List ℚ) (R : ℚ), RPath ((((((m : ℕ), n), O, L), k), Y), 1, R) ∧ u < R := by
  obtain ⟨p₀⟩ := exists_strategy G
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_lt_of_lt_csSup ⟨_, Set.mem_range_self p₀⟩ hu
  have h := p.reach
  rw [gap_zero] at h
  obtain ⟨F, hF⟩ := h.exists_signs hO hL
  obtain ⟨φ, h1, h2, h3⟩ := exists_approx' F p.payoff (sub_pos.2 hp)
  obtain ⟨Y, hY⟩ := exists_pt (n := n) fun i ↦ φ (gap (p.state (Fin.last p.k)) i)
  have := hF φ h2 Y fun i ↦ congrFun hY i
  rw [h1] at this
  exact ⟨_, Y, _, this, by linarith [(abs_lt.1 h3).1]⟩

end Steering
