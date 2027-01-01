module

public import Steering.Network

/-!
# Stacks as probability vectors

A stack is written as a number in base `B`, and several stacks as one probability vector. Reading
and replacing the top symbol are stochastic matrices. A wrong guess of the top symbol leads to a
vector that is far away.
-/

@[expose] public section

noncomputable section

open Matrix Function

namespace Steering.Stack

variable {K Γ : Type*} [Fintype K] [DecidableEq K] [Fintype Γ]

/-! ## The code of a stack -/

variable (Γ) in
/-- The base. -/
def B : ℚ := 2 * Fintype.card Γ + 2

/-- The digits of the symbols are odd. -/
def digit (a : Γ) : ℚ := 2 * (Fintype.equivFin Γ a : ℕ) + 1

/-- The number `0.d₁d₂…` in base `B`, for the digits `dᵢ` of the symbols from the top down. -/
def enc : List Γ → ℚ
  | [] => 0
  | a :: l => (digit a + enc l) / B Γ

theorem two_le_B : 2 ≤ B Γ := by
  rw [B]
  linarith [Nat.cast_nonneg (α := ℚ) (Fintype.card Γ)]

theorem B_pos : 0 < B Γ := by linarith [two_le_B (Γ := Γ)]

theorem one_le_digit (a : Γ) : 1 ≤ digit a := by
  rw [digit]
  linarith [Nat.cast_nonneg (α := ℚ) (Fintype.equivFin Γ a : ℕ)]

theorem digit_le (a : Γ) : digit a + 1 ≤ B Γ := by
  rw [digit, B]
  have : ((Fintype.equivFin Γ a : ℕ) : ℚ) ≤ Fintype.card Γ := by
    exact_mod_cast (Fintype.equivFin Γ a).2.le
  linarith

theorem digit_sep {a b : Γ} (h : a ≠ b) : digit a + 2 ≤ digit b ∨ digit b + 2 ≤ digit a := by
  have : (Fintype.equivFin Γ a : ℕ) ≠ Fintype.equivFin Γ b := fun h' ↦
    h ((Fintype.equivFin Γ).injective (Fin.ext h'))
  rw [digit, digit]
  rcases lt_or_gt_of_ne this with h | h
  · left
    have : ((Fintype.equivFin Γ a : ℕ) : ℚ) + 1 ≤ (Fintype.equivFin Γ b : ℕ) := by exact_mod_cast h
    linarith
  · right
    have : ((Fintype.equivFin Γ b : ℕ) : ℚ) + 1 ≤ (Fintype.equivFin Γ a : ℕ) := by exact_mod_cast h
    linarith

theorem enc_append (w l : List Γ) : enc (w ++ l) = enc w + (1 / B Γ) ^ w.length * enc l := by
  induction w with
  | nil => simp [enc]
  | cons a w ih =>
    rw [List.cons_append, enc, enc, ih, List.length_cons, pow_succ]
    ring

theorem enc_nonneg (l : List Γ) : 0 ≤ enc l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact div_nonneg (by linarith [one_le_digit a]) B_pos.le

theorem enc_add_le (l : List Γ) : enc l + (1 / B Γ) ^ l.length ≤ 1 := by
  induction l with
  | nil => simp [enc]
  | cons a l ih =>
    have : enc (a :: l) + (1 / B Γ) ^ (a :: l).length =
        (digit a + (enc l + (1 / B Γ) ^ l.length)) / B Γ := by
      rw [enc, List.length_cons, pow_succ]
      ring
    rw [this, div_le_one B_pos]
    linarith [digit_le a]

theorem inv_B_pow_nonneg (n : ℕ) : 0 ≤ (1 / B Γ) ^ n :=
  pow_nonneg (one_div_pos.2 B_pos).le n

theorem enc_le_one (l : List Γ) : enc l ≤ 1 := by
  linarith [enc_add_le l, inv_B_pow_nonneg (Γ := Γ) l.length]

/-! ## Matrices that act on one stack -/

/-- The matrix that sends the pair `(x, x')` of the stack `k` to the pair with first entry
`α x + β (x + x')` and the same sum. -/
def T (k : K) (α β : ℝ) : Matrix (K × Bool) (K × Bool) ℝ := fun x y ↦
  if x.1 = y.1 then
    if x.1 = k then
      match x.2, y.2 with
      | false, false => α + β
      | false, true => β
      | true, false => 1 - α - β
      | true, true => 1 - β
    else if x.2 = y.2 then 1 else 0
  else 0

theorem stochastic_T (k : K) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β ≤ 1) :
    Stochastic (T k α β) where
  nonneg := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    rw [T]
    split_ifs
    · cases i₁ <;> cases i₂ <;> dsimp only <;> linarith
    all_goals norm_num
  sum := by
    rintro ⟨k₂, i₂⟩
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k₂ (fun k' _ hk ↦ by simp [T, hk]) (by simp),
      Fintype.sum_bool]
    by_cases hk : k₂ = k <;> cases i₂ <;> simp [T, hk]

theorem T_mulVec (k k' : K) (α β : ℝ) (z : K × Bool → ℝ) (i : Bool) :
    (T k α β *ᵥ z) (k', i) =
      T k α β (k', i) (k', true) * z (k', true) + T k α β (k', i) (k', false) * z (k', false) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single k' (fun k'' _ hk ↦ by simp [T, hk.symm]) (by simp), Fintype.sum_bool]

theorem T_false (k : K) (α β : ℝ) (z : K × Bool → ℝ) : (T k α β *ᵥ z) (k, false) =
    α * z (k, false) + β * (z (k, false) + z (k, true)) := by
  rw [T_mulVec]
  simp only [T, ite_true]
  ring

theorem T_true (k : K) (α β : ℝ) (z : K × Bool → ℝ) : (T k α β *ᵥ z) (k, true) =
    z (k, false) + z (k, true) - (α * z (k, false) + β * (z (k, false) + z (k, true))) := by
  rw [T_mulVec]
  simp only [T, ite_true]
  ring

theorem T_off {k k' : K} (h : k' ≠ k) (α β : ℝ) (z : K × Bool → ℝ) (i : Bool) :
    (T k α β *ᵥ z) (k', i) = z (k', i) := by
  rw [T_mulVec]
  cases i <;> simp [T, h]

/-- The part of the norm outside the stack `k`. -/
def rest (k : K) (x : K × Bool → ℝ) : ℝ := ∑ k' ∈ Finset.univ.erase k, ∑ i, |x (k', i)|

theorem nrm_split (k : K) (x : K × Bool → ℝ) :
    nrm x = |x (k, false)| + |x (k, true)| + rest k x := by
  rw [nrm, Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    Fintype.sum_bool, rest]
  ring

theorem rest_nonneg (k : K) (x : K × Bool → ℝ) : 0 ≤ rest k x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem rest_T (k : K) (α β : ℝ) (z : K × Bool → ℝ) : rest k (T k α β *ᵥ z) = rest k z :=
  Finset.sum_congr rfl fun k' hk ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [T_off (Finset.ne_of_mem_erase hk)]

/-! ## Reading and writing -/

/-- Put the symbol `o` back on the stack `k`. -/
def putBack (k : K) : Option Γ → Matrix (K × Bool) (K × Bool) ℝ
  | none => T k 0 0
  | some a => T k (1 / B Γ : ℚ) (digit a / B Γ : ℚ)

/-- Put the word `w` on the stack `k`, from which the symbol `o` was removed. -/
def write (k : K) (w : List Γ) : Option Γ → Matrix (K × Bool) (K × Bool) ℝ
  | none => T k 0 (enc w : ℚ)
  | some _ => T k ((1 / B Γ) ^ w.length : ℚ) (enc w : ℚ)

theorem stochastic_putBack (k : K) (o : Option Γ) : Stochastic (putBack k o) := by
  cases o with
  | none => exact stochastic_T k le_rfl le_rfl (by norm_num)
  | some a =>
    refine stochastic_T k ?_ ?_ ?_
    · exact_mod_cast (one_div_pos.2 B_pos).le
    · exact_mod_cast div_nonneg (by linarith [one_le_digit a]) B_pos.le
    · rw [← Rat.cast_add, ← add_div]
      exact_mod_cast (div_le_one B_pos).2 (by linarith [digit_le a])

theorem stochastic_write (k : K) (w : List Γ) (o : Option Γ) : Stochastic (write k w o) := by
  cases o with
  | none =>
    exact stochastic_T k le_rfl (by exact_mod_cast enc_nonneg w)
      (by rw [zero_add]; exact_mod_cast enc_le_one w)
  | some a =>
    refine stochastic_T k ?_ ?_ ?_
    · exact_mod_cast inv_B_pow_nonneg _
    · exact_mod_cast enc_nonneg w
    · rw [← Rat.cast_add, add_comm]
      exact_mod_cast enc_add_le w

/-- The probability vector of several stacks. -/
def vec (S : K → List Γ) : K × Bool → ℝ := fun x ↦
  ((if x.2 then 1 - enc (S x.1) else enc (S x.1)) / Fintype.card K : ℚ)

/-- Remove the top symbol of the stack `k`. -/
def pop (S : K → List Γ) (k : K) : K → List Γ := update S k (S k).tail

omit [DecidableEq K] in
theorem vec_nonneg (S : K → List Γ) (x : K × Bool) : 0 ≤ vec S x := by
  rw [vec]
  have := enc_nonneg (S x.1)
  have := enc_le_one (S x.1)
  split_ifs <;> exact_mod_cast div_nonneg (by linarith) (Nat.cast_nonneg _)

omit [DecidableEq K] in
theorem mass_vec [Nonempty K] (S : K → List Γ) : mass (vec S) = 1 := by
  have h : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mass, Fintype.sum_prod_type]
  calc ∑ k, ∑ i, vec S (k, i) = ∑ _k : K, 1 / (Fintype.card K : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fintype.sum_bool]
        simp only [vec, ite_true, Bool.false_eq_true, ite_false]
        push_cast
        ring
    _ = 1 := by simp [h]

theorem putBack_vec (S : K → List Γ) (k : K) :
    putBack k (S k).head? *ᵥ vec (pop S k) = vec S := by
  ext ⟨k', i⟩
  by_cases hk : k' = k
  · subst hk
    rcases hS : S k' with _ | ⟨a, l⟩ <;> cases i <;>
      simp only [List.head?_nil, List.head?_cons, putBack, T_false, T_true] <;>
      simp [vec, pop, hS, enc] <;> ring
  · cases h : (S k).head? <;> simp only [putBack, T_off hk] <;> simp [vec, pop, hk]

theorem write_vec (S : K → List Γ) (k : K) (w : List Γ) :
    write k w (S k).head? *ᵥ vec (pop S k) = vec (update S k (w ++ (S k).tail)) := by
  ext ⟨k', i⟩
  by_cases hk : k' = k
  · subst hk
    rcases hS : S k' with _ | ⟨a, l⟩ <;> cases i <;>
      simp only [List.head?_nil, List.head?_cons, write, T_false, T_true] <;>
      simp [vec, pop, hS, enc, enc_append] <;> ring
  · cases h : (S k).head? <;> simp only [write, T_off hk] <;> simp [vec, pop, hk]

/-- The error grows at most by a constant factor when the right symbol is read. -/
theorem nrm_write_le (k : K) (w : List Γ) (o : Option Γ) (h : K × Bool → ℝ) :
    nrm (write k w o *ᵥ h) ≤ (4 * B Γ + 3) * nrm (putBack k o *ᵥ h) := by
  have hB : (0 : ℝ) < B Γ := by exact_mod_cast B_pos (Γ := Γ)
  have hw0 : (0 : ℝ) ≤ enc w := by exact_mod_cast enc_nonneg w
  have hw1 : (enc w : ℝ) ≤ 1 := by exact_mod_cast enc_le_one w
  rw [nrm_split k, nrm_split k]
  cases o with
  | none =>
    simp only [write, putBack, T_false, T_true, rest_T]
    have hr := rest_nonneg k h
    set s := h (k, false) + h (k, true)
    have h1 : |0 * h (k, false) + (enc w : ℝ) * s| ≤ |s| := by
      rw [zero_mul, zero_add, abs_mul, abs_of_nonneg hw0]
      exact mul_le_of_le_one_left (abs_nonneg _) hw1
    have h2 : |s - (0 * h (k, false) + (enc w : ℝ) * s)| ≤ |s| + |s| := (abs_sub _ _).trans
      (by linarith)
    have h3 : |0 * h (k, false) + 0 * s| + |s - (0 * h (k, false) + 0 * s)| = |s| := by simp
    rw [h3]
    nlinarith [abs_nonneg s]
  | some a =>
    simp only [write, putBack, T_false, T_true, rest_T]
    have hr := rest_nonneg k h
    set s := h (k, false) + h (k, true)
    set u := ((1 / B Γ : ℚ) : ℝ) * h (k, false) + ((digit a / B Γ : ℚ) : ℝ) * s with hu
    have hd0 : (0 : ℝ) ≤ digit a := by exact_mod_cast (by linarith [one_le_digit a] : 0 ≤ digit a)
    have hd1 : (digit a : ℝ) ≤ B Γ := by exact_mod_cast (by linarith [digit_le a])
    have hs : |s| ≤ |u| + |s - u| := by
      calc |s| = |u + (s - u)| := by rw [add_sub_cancel]
        _ ≤ _ := abs_add_le _ _
    have hh : h (k, false) = B Γ * u - digit a * s := by
      rw [hu]
      push_cast
      field_simp
      ring
    have h0 : |h (k, false)| ≤ B Γ * |u| + B Γ * |s| := by
      rw [hh]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hB]
      · rw [abs_mul, abs_of_nonneg hd0]
        exact mul_le_mul_of_nonneg_right hd1 (abs_nonneg _)
    have hp0 : (0 : ℝ) ≤ ((1 / B Γ) ^ w.length : ℚ) := by exact_mod_cast inv_B_pow_nonneg _
    have hp1 : (((1 / B Γ) ^ w.length : ℚ) : ℝ) ≤ 1 := by
      exact_mod_cast (by linarith [enc_add_le w, enc_nonneg w] : (1 / B Γ) ^ w.length ≤ 1)
    have h1 : |(((1 / B Γ) ^ w.length : ℚ) : ℝ) * h (k, false) + (enc w : ℝ) * s| ≤
        |h (k, false)| + |s| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hp0]
        exact mul_le_of_le_one_left (abs_nonneg _) hp1
      · rw [abs_mul, abs_of_nonneg hw0]
        exact mul_le_of_le_one_left (abs_nonneg _) hw1
    have h2 := abs_sub s ((((1 / B Γ) ^ w.length : ℚ) : ℝ) * h (k, false) + (enc w : ℝ) * s)
    have h3 : (B Γ : ℝ) * |s| ≤ B Γ * (|u| + |s - u|) := mul_le_mul_of_nonneg_left hs hB.le
    nlinarith [abs_nonneg u, abs_nonneg (s - u)]

/-- The vector that belongs to a wrong symbol is far away. -/
theorem le_nrm_putBack (S : K → List Γ) (k : K) {o : Option Γ} (ho : o ≠ (S k).head?)
    {z : K × Bool → ℝ} (hz : ∀ l, 0 ≤ z l) {m : ℝ} (_ : 0 ≤ m) :
    1 / ((B Γ + 1) * Fintype.card K) * m ≤ nrm (putBack k o *ᵥ z - m • vec S) := by
  have hB : (0 : ℝ) < B Γ := by exact_mod_cast B_pos (Γ := Γ)
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos_iff.2 ⟨k⟩
  have he0 : (0 : ℝ) ≤ enc (S k) := by exact_mod_cast enc_nonneg (S k)
  have he1 : (enc (S k) : ℝ) ≤ 1 := by exact_mod_cast enc_le_one (S k)
  have hz0 := hz (k, false)
  have hz1 := hz (k, true)
  obtain ⟨X, hX, hX', hsep⟩ : ∃ X : ℝ, (putBack k o *ᵥ z) (k, false) = X ∧
      (putBack k o *ᵥ z) (k, true) = z (k, false) + z (k, true) - X ∧
      z (k, false) + z (k, true) ≤ B Γ * |X - enc (S k) * (z (k, false) + z (k, true))| := by
    set s := z (k, false) + z (k, true) with hs
    have key : ∀ X Y : ℝ, B Γ * (X - enc (S k) * s) = Y → s ≤ |Y| →
        s ≤ B Γ * |X - enc (S k) * s| := by
      rintro X Y rfl h
      rwa [abs_mul, abs_of_pos hB] at h
    cases o with
    | none =>
      refine ⟨_, T_false _ _ _ _, T_true _ _ _ _, ?_⟩
      rcases hS : S k with _ | ⟨a, l⟩
      · simp [hS] at ho
      have h1 : (1 : ℝ) ≤ digit a := by exact_mod_cast one_le_digit a
      have h2 : (0 : ℝ) ≤ enc l := by exact_mod_cast enc_nonneg l
      rw [← hS]
      refine key _ (-((digit a + enc l) * s)) ?_ ?_
      · rw [hS, enc]
        push_cast
        field_simp
        ring
      · rw [abs_neg]
        exact le_trans (by nlinarith) (le_abs_self _)
    | some b =>
      refine ⟨_, T_false _ _ _ _, T_true _ _ _ _, ?_⟩
      have hb : (1 : ℝ) ≤ digit b := by exact_mod_cast one_le_digit b
      rcases hS : S k with _ | ⟨a, l⟩
      · rw [← hS]
        refine key _ (z (k, false) + digit b * s) ?_ ?_
        · rw [hS, enc]
          push_cast
          field_simp
          ring
        · exact le_trans (by nlinarith) (le_abs_self _)
      have hab : b ≠ a := by
        rintro rfl
        simp [hS] at ho
      have h2 : (0 : ℝ) ≤ enc l := by exact_mod_cast enc_nonneg l
      have h3 : (enc l : ℝ) ≤ 1 := by exact_mod_cast enc_le_one l
      rw [← hS]
      refine key _ (z (k, false) + (digit b - digit a - enc l) * s) ?_ ?_
      · rw [hS, enc]
        push_cast
        field_simp
        ring
      · rcases digit_sep hab with h | h
        · have h : (digit b : ℝ) + 2 ≤ digit a := by exact_mod_cast h
          exact le_trans (by nlinarith) (neg_le_abs _)
        · have h : (digit a : ℝ) + 2 ≤ digit b := by exact_mod_cast h
          exact le_trans (by nlinarith) (le_abs_self _)
  set s := z (k, false) + z (k, true)
  set e : ℝ := (enc (S k) : ℝ)
  have hu : (putBack k o *ᵥ z - m • vec S) (k, false) = X - m * (e / Fintype.card K) := by
    simp [hX, vec, e]
  have hv : (putBack k o *ᵥ z - m • vec S) (k, true) = s - X - m * ((1 - e) / Fintype.card K) := by
    simp [hX', vec, e]
  rw [nrm_split k, hu, hv]
  have hr := rest_nonneg k (putBack k o *ᵥ z - m • vec S)
  set u := X - m * (e / Fintype.card K) with hu'
  set v := s - X - m * ((1 - e) / Fintype.card K) with hv'
  have h1 : X - e * s = (1 - e) * u - e * v := by rw [hu', hv']; ring
  have h2 : |X - e * s| ≤ |u| + |v| := by
    rw [h1]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    · rw [abs_mul, abs_of_nonneg he0]
      exact mul_le_of_le_one_left (abs_nonneg _) he1
  have h3 : m / Fintype.card K = s - (u + v) := by rw [hu', hv']; ring
  have h4 : m / Fintype.card K ≤ s + (|u| + |v|) := by
    rw [h3]
    linarith [neg_abs_le u, neg_abs_le v]
  have h5 : s ≤ B Γ * (|u| + |v|) := hsep.trans (mul_le_mul_of_nonneg_left h2 hB.le)
  have h6 : 1 / ((B Γ + 1) * Fintype.card K) * m = m / Fintype.card K / (B Γ + 1) := by
    field_simp
  rw [h6, div_le_iff₀ (by linarith)]
  nlinarith

end Steering.Stack
