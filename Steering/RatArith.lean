module

public import Steering.RatEncoding

/-!
# Rational arithmetic is computable
-/

public section

namespace Steering.RatEncoding

open Encodable Denumerable

/-! ## Integers -/

theorem primrec_ofNat : Primrec Int.ofNat :=
  Primrec.encode_iff.1 ((Primrec.nat_mul.comp (.const 2) .id).of_eq fun _ ↦ rfl)

theorem primrec_negSucc : Primrec Int.negSucc :=
  Primrec.encode_iff.1 ((Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id)).of_eq
    fun _ ↦ rfl)

theorem primrec_subNatNat : Primrec₂ Int.subNatNat := by
  refine (Primrec.ite (Primrec.nat_le.comp .snd .fst)
    (primrec_ofNat.comp (Primrec.nat_sub.comp .fst .snd))
    (primrec_negSucc.comp (Primrec.pred.comp (Primrec.nat_sub.comp .snd .fst)))).of_eq ?_
  rintro ⟨m, n⟩
  dsimp only
  split_ifs with h
  · rw [Int.subNatNat_of_le h]; rfl
  · rw [Int.subNatNat_of_lt (by lia)]

theorem primrec_toNat : Primrec Int.toNat :=
  (Primrec.ite (c := fun z : ℤ ↦ decide (z < 0) = true)
    (Primrec.eq.comp primrec_lt_zero (.const true)) (.const 0) primrec_natAbs).of_eq fun z ↦ by
      simp only [decide_eq_true_eq]
      split_ifs <;> lia

theorem primrec_neg : Primrec fun z : ℤ ↦ -z :=
  (Primrec.ite (c := fun z : ℤ ↦ decide (z < 0) = true)
    (Primrec.eq.comp primrec_lt_zero (.const true)) (primrec_ofNat.comp primrec_natAbs)
    (primrec_subNatNat.comp (.const 0) primrec_natAbs)).of_eq fun z ↦ by
      simp only [decide_eq_true_eq, Int.subNatNat_eq_coe, Int.ofNat_eq_natCast]
      split_ifs <;> lia

theorem primrec_int_add : Primrec₂ fun z w : ℤ ↦ z + w := by
  have h1 := primrec_toNat
  have h2 := primrec_toNat.comp primrec_neg
  refine (primrec_subNatNat.comp (Primrec.nat_add.comp (h1.comp .fst) (h1.comp .snd))
    (Primrec.nat_add.comp (h2.comp .fst) (h2.comp .snd))).of_eq ?_
  rintro ⟨z, w⟩
  simp only [Int.subNatNat_eq_coe]
  lia

theorem primrec_int_mul : Primrec₂ fun z w : ℤ ↦ z * w := by
  have h1 := primrec_toNat
  have h2 := primrec_toNat.comp primrec_neg
  refine (primrec_subNatNat.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (h1.comp .fst) (h1.comp .snd))
      (Primrec.nat_mul.comp (h2.comp .fst) (h2.comp .snd)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (h1.comp .fst) (h2.comp .snd))
      (Primrec.nat_mul.comp (h2.comp .fst) (h1.comp .snd)))).of_eq ?_
  rintro ⟨z, w⟩
  simp only [Int.subNatNat_eq_coe]
  push_cast
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  conv_rhs => rw [← hz, ← hw]
  ring

/-! ## Rational numbers -/

variable {α : Type*} [Primcodable α]

theorem computable_div {f : α → ℤ} {g : α → ℕ} (hf : Computable f) (hg : Computable g)
    (h : ∀ a, 0 < g a) : Computable fun a ↦ (f a : ℚ) / g a := by
  have hr : Computable fun p : α × ℕ ↦ ofNat ℚ p.2 := (Computable.ofNat ℚ).comp .snd
  have hi : Computable (Nat.cast : ℕ → ℤ) := primrec_ofNat.to_comp
  have hp : Partrec₂ fun (a : α) (n : ℕ) ↦
      Part.some (decide ((ofNat ℚ n).num * g a = f a * (ofNat ℚ n).den)) := by
    refine Computable.partrec ?_
    exact (Primrec.eq.decide.to_comp.comp
      (primrec_int_mul.to_comp.comp (computable_num.comp hr) (hi.comp (hg.comp .fst)))
      (primrec_int_mul.to_comp.comp (hf.comp .fst) (hi.comp (computable_den.comp hr))))
  have key : ∀ (a : α) (q : ℚ), q.num * g a = f a * q.den ↔ q = (f a : ℚ) / g a := by
    intro a q
    have h1 : (g a : ℚ) ≠ 0 := by exact_mod_cast (h a).ne'
    have h2 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    conv_rhs => rw [← Rat.num_div_den q, div_eq_div_iff h2 h1]
    exact_mod_cast Iff.rfl
  refine Computable.encode_iff.1 (Partrec.of_eq_tot (Partrec.rfind hp) fun a ↦ ?_)
  refine Nat.mem_rfind.2 ⟨?_, fun {n} hn ↦ ?_⟩
  · simp only [Denumerable.ofNat_encode, (key a _).2 rfl, decide_true, Part.mem_some_iff]
  · rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not, key]
    intro h'
    rw [← h', Denumerable.encode_ofNat] at hn
    exact lt_irrefl _ hn

theorem computable_intCast : Computable fun z : ℤ ↦ (z : ℚ) :=
  (computable_div .id (.const 1) fun _ ↦ one_pos).of_eq fun _ ↦ by simp

theorem computable_natCast : Computable fun n : ℕ ↦ (n : ℚ) :=
  (computable_intCast.comp primrec_ofNat.to_comp).of_eq fun _ ↦ by simp

theorem computable_add : Computable₂ fun q r : ℚ ↦ q + r := by
  have hi : Computable (Nat.cast : ℕ → ℤ) := primrec_ofNat.to_comp
  refine (computable_div (α := ℚ × ℚ)
    (f := fun p ↦ p.1.num * p.2.den + p.2.num * p.1.den) (g := fun p ↦ p.1.den * p.2.den)
    (primrec_int_add.to_comp.comp
      (primrec_int_mul.to_comp.comp (computable_num.comp .fst) (hi.comp (computable_den.comp .snd)))
      (primrec_int_mul.to_comp.comp (computable_num.comp .snd)
        (hi.comp (computable_den.comp .fst))))
    (Primrec.nat_mul.to_comp.comp (computable_den.comp .fst) (computable_den.comp .snd))
    fun p ↦ Nat.mul_pos p.1.den_pos p.2.den_pos).of_eq ?_
  rintro ⟨q, r⟩
  have h1 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have h2 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  conv_rhs => rw [← Rat.num_div_den q, ← Rat.num_div_den r]
  push_cast
  field_simp

theorem computable_mul : Computable₂ fun q r : ℚ ↦ q * r := by
  refine (computable_div (α := ℚ × ℚ)
    (f := fun p ↦ p.1.num * p.2.num) (g := fun p ↦ p.1.den * p.2.den)
    (primrec_int_mul.to_comp.comp (computable_num.comp .fst) (computable_num.comp .snd))
    (Primrec.nat_mul.to_comp.comp (computable_den.comp .fst) (computable_den.comp .snd))
    fun p ↦ Nat.mul_pos p.1.den_pos p.2.den_pos).of_eq ?_
  rintro ⟨q, r⟩
  conv_rhs => rw [← Rat.num_div_den q, ← Rat.num_div_den r]
  push_cast
  rw [div_mul_div_comm]

theorem computable_neg : Computable fun q : ℚ ↦ -q :=
  (computable_mul.comp (.const (-1)) .id).of_eq fun q ↦ by simp

theorem computable_le : Computable₂ fun q r : ℚ ↦ decide (q ≤ r) := by
  have h : Computable fun p : ℚ × ℚ ↦ decide ((p.2 + -p.1).num < 0) :=
    primrec_lt_zero.to_comp.comp (computable_num.comp
      (computable_add.comp .snd (computable_neg.comp .fst)))
  refine (Primrec.not.to_comp.comp h).of_eq ?_
  rintro ⟨q, r⟩
  rw [← decide_not, decide_eq_decide, not_lt, Rat.num_nonneg]
  constructor <;> intro h <;> linarith

end Steering.RatEncoding
