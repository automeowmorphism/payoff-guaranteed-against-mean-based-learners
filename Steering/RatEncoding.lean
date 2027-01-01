module

public import Mathlib
import all Mathlib.Basic.Denumerable
import all Mathlib.Data.Rat.Denumerable
import all Mathlib.Data.Rat.Encodable

/-!
# The encoding of the rational numbers is effective

`Computable` on `ℚ` refers to Mathlib's numbering of `ℚ`. It lists the pairs of a reduced
numerator and denominator in the order of their codes. We show that numerator and denominator
can be computed from this numbering.
-/

public section

namespace Steering.RatEncoding

open Encodable Denumerable

/-- The code of the reduced pair of numerator and denominator. -/
def code (q : ℚ) : ℕ := Nat.pair (encode q.num) q.den

/-- The natural numbers that are codes of a reduced pair. -/
def IsCode (x : ℕ) : Prop :=
  0 < x.unpair.2 ∧ (ofNat ℤ x.unpair.1).natAbs.Coprime x.unpair.2

theorem encodable_encode (q : ℚ) : @encode ℚ Rat.instEncodable q = code q := by
  rfl

theorem isCode_iff (x : ℕ) : IsCode x ↔ x ∈ Set.range (@encode ℚ Rat.instEncodable) := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨⟨ofNat ℤ x.unpair.1, x.unpair.2, h.ne', h'⟩, ?_⟩
    rw [encodable_encode, code, Denumerable.encode_ofNat, Nat.pair_unpair]
  · rintro ⟨q, rfl⟩
    rw [encodable_encode, IsCode, code, Nat.unpair_pair, Denumerable.ofNat_encode]
    exact ⟨q.den_pos, q.reduced⟩

theorem encode_ofEncodableOfInfinite {α : Type*} [e : Encodable α] [Infinite α] (a : α)
    [DecidablePred (· ∈ Set.range (@encode α e))] :
    @encode α (ofEncodableOfInfinite α).toEncodable a =
      (List.range (@encode α e a)).countP (· ∈ Set.range (@encode α e)) := by
  have : @encode α (ofEncodableOfInfinite α).toEncodable a =
      (List.range (@encode α e a)).countP
        (fun x ↦ @decide (x ∈ Set.range (@encode α e)) (decidableRangeEncode α x)) := by
    rfl
  rw [this]
  exact List.countP_congr fun x _ ↦ by simp

/-- The number of a rational that `Computable` uses. -/
abbrev number (q : ℚ) : ℕ := @encode ℚ Primcodable.toEncodable q

/-- The number of a rational is the number of codes below its own. -/
theorem encode_eq (q : ℚ) [DecidablePred IsCode] :
    number q = (List.range (code q)).countP (fun x ↦ decide (IsCode x)) := by
  classical
  refine (encode_ofEncodableOfInfinite (e := Rat.instEncodable) q).trans ?_
  rw [encodable_encode]
  exact List.countP_congr fun x _ ↦ by simp [isCode_iff]

theorem natAbs_eq (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  have h : encode z = Equiv.intEquivNat z := rfl
  rw [h]
  cases z with
  | ofNat n => change n = (2 * n + 1) / 2; lia
  | negSucc n => change n + 1 = (2 * n + 1 + 1) / 2; lia

theorem primrec_natAbs : Primrec Int.natAbs :=
  (Primrec.nat_div.comp (Primrec.succ.comp Primrec.encode) (Primrec.const 2)).of_eq
    fun z ↦ (natAbs_eq z).symm

theorem primrecPred_isCode : PrimrecPred IsCode := by
  have hb : Primrec fun p : ℕ × ℕ ↦ p.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp .snd)
  have ha : Primrec fun p : ℕ × ℕ ↦ (ofNat ℤ p.2.unpair.1).natAbs :=
    primrec_natAbs.comp ((Primrec.ofNat ℤ).comp (Primrec.fst.comp (Primrec.unpair.comp .snd)))
  have hR : PrimrecRel fun k x : ℕ ↦
      ¬ ((ofNat ℤ x.unpair.1).natAbs % k = 0 ∧ x.unpair.2 % k = 0) ∨ k = 1 :=
    ((((Primrec.eq.comp (Primrec.nat_mod.comp ha .fst) (.const 0)).and
      (Primrec.eq.comp (Primrec.nat_mod.comp hb .fst) (.const 0))).not).or
      (Primrec.eq.comp .fst (.const 1)))
  have hb' : Primrec fun x : ℕ ↦ x.unpair.2 := Primrec.snd.comp Primrec.unpair
  refine ((Primrec.nat_lt.comp (.const 0) hb').and
    (hR.forall_lt.comp (Primrec.succ.comp hb') .id)).of_eq fun x ↦ and_congr_right fun h ↦ ?_
  simp only [← Nat.dvd_iff_mod_eq_zero, id]
  constructor
  · intro H
    refine (H _ (Nat.lt_succ_of_le (Nat.gcd_le_right _ h))).resolve_left fun h' ↦ h' ?_
    exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  · intro H k _
    by_contra hk
    push Not at hk
    exact hk.2 (Nat.dvd_one.1 (H ▸ Nat.dvd_gcd hk.1.1 hk.1.2))

/-- The code of a rational can be computed from its number. -/
theorem computable_code : Computable code := by
  classical
  have hc : Primrec fun n : ℕ ↦ (List.range n).countP fun x ↦ decide (IsCode x) :=
    ((Primrec.list_length.comp ((Primrec.listFilter primrecPred_isCode).comp
      Primrec.list_range)).of_eq fun n ↦ by rw [List.countP_eq_length_filter])
  have hp : PrimrecPred fun p : ℚ × ℕ ↦
      IsCode p.2 ∧ (List.range p.2).countP (fun x ↦ decide (IsCode x)) = number p.1 :=
    (primrecPred_isCode.comp .snd).and
      (Primrec.eq.comp (hc.comp .snd) (Primrec.encode.comp .fst))
  have hs : Partrec fun q : ℚ ↦ Nat.rfind fun n ↦ Part.some (decide
      (IsCode n ∧ (List.range n).countP (fun x ↦ decide (IsCode x)) = number q)) :=
    Partrec.rfind (p := fun q n ↦ Part.some (decide
      (IsCode n ∧ (List.range n).countP (fun x ↦ decide (IsCode x)) = number q)))
      hp.decide.to_comp.partrec
  refine Partrec.of_eq_tot hs fun q ↦ ?_
  have hu : ∀ n, IsCode n → (List.range n).countP (fun x ↦ decide (IsCode x)) = number q →
      n = code q := by
    intro n hn h
    obtain ⟨r, rfl⟩ := (isCode_iff n).1 hn
    rw [encodable_encode] at h ⊢
    rw [← encode_eq] at h
    rw [@encode_injective ℚ Primcodable.toEncodable _ _ h]
  have hq : IsCode (code q) := (isCode_iff _).2 ⟨q, rfl⟩
  obtain ⟨n, hn, -⟩ := Nat.rfind_min' (p := fun n ↦ decide
      (IsCode n ∧ (List.range n).countP (fun x ↦ decide (IsCode x)) = number q))
      (m := code q) (by simpa using ⟨hq, (encode_eq q).symm⟩)
  have h := Nat.rfind_spec hn
  have h' := of_decide_eq_true (Part.mem_some_iff.1 h).symm
  rw [← hu n h'.1 h'.2]
  exact hn

/-- The numerator of a rational is computable. -/
theorem computable_num : Computable Rat.num :=
  ((Computable.ofNat ℤ).comp (Computable.fst.comp (Computable.unpair.comp computable_code))).of_eq
    fun q ↦ by simp only [code, Nat.unpair_pair, Denumerable.ofNat_encode]

/-- The denominator of a rational is computable. -/
theorem computable_den : Computable Rat.den :=
  (Computable.snd.comp (Computable.unpair.comp computable_code)).of_eq
    fun q ↦ by simp only [code, Nat.unpair_pair]

/-- The sign of an integer is primitive recursive. -/
theorem primrec_lt_zero : Primrec fun z : ℤ ↦ decide (z < 0) := by
  classical
  refine (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (.const 2))
    (.const 1)).decide.of_eq fun z ↦ ?_
  cases z with
  | ofNat n =>
    have : encode (Int.ofNat n) = 2 * n := rfl
    have h : ¬ Int.ofNat n < 0 := by simp
    simp only [this, h]
    simp
  | negSucc n =>
    have : encode (Int.negSucc n) = 2 * n + 1 := rfl
    simp only [this, Int.negSucc_lt_zero]
    simp [Nat.add_mod]

end Steering.RatEncoding
