module

public import Steering.CertCode
public import Steering.Exists
public import Steering.Potential
public import Steering.RatPath

/-!
# The algorithm

The algorithm searches for a certificate of an upper bound and a strategy that is nearly as good.
-/

@[expose] public section

noncomputable section

namespace Steering

/-- List a rational payoff matrix one optimizer action after another. -/
def entries {m N : ℕ+} (u : Payoffs ℚ m N) : List ℚ :=
  (List.ofFn fun a ↦ List.ofFn (u a)).flatten

theorem pay_entries {m : ℕ+} {n : ℕ} (u : Payoffs ℚ m n.succPNat) (a : Fin m) (j : Fin (n + 1)) :
    pay n (entries u) a j = u a j := by
  have hlt : ∀ a : Fin m, ∀ j : Fin (n + 1), (a : ℕ) * (n + 1) + j < m * (n + 1) := fun a j ↦
    calc (a : ℕ) * (n + 1) + j < (a + 1) * (n + 1) := by rw [Nat.add_mul, one_mul]; lia
      _ ≤ _ := Nat.mul_le_mul_right _ a.2
  let f : Fin (m * (n + 1)) → ℚ := fun k ↦ u ⟨k / (n + 1), Nat.div_lt_of_lt_mul
    (k.2.trans_eq (Nat.mul_comm _ _))⟩ ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  have hf : ∀ a : Fin m, ∀ j : Fin (n + 1), f ⟨a * (n + 1) + j, hlt a j⟩ = u a j := by
    intro a j
    have h1 : ((a : ℕ) * (n + 1) + j) / (n + 1) = a := by
      rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt j.2, add_zero]
    have h2 : ((a : ℕ) * (n + 1) + j) % (n + 1) = j := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    exact congrArg₂ u (Fin.ext h1) (Fin.ext h2)
  have e : entries u = List.ofFn f := by
    rw [List.ofFn_mul]
    exact congrArg List.flatten (congrArg List.ofFn (funext fun a ↦
      congrArg List.ofFn (funext fun j ↦ (hf a j).symm)))
  rw [pay, e, getD_ofFn f 0 ⟨_, hlt a j⟩, hf]

/-- The input of the algorithm: the sizes, both payoff matrices and the precision. -/
abbrev Input := ℕ × ℕ × List ℚ × List ℚ × ℕ

/-- The number `p` is the payoff of a strategy, and a certificate shows that it is nearly the
value. -/
def Accept (i : Input) (p : ℚ) : Prop :=
  ∃ (t : ℕ) (q θ C : ℚ) (v : List (List (List ℚ))) (c : List (List ℚ)) (s : List ℕ) (k : ℕ)
    (Y : List ℚ),
    ((∀ j < i.2.1 - 1 + 1, s.getD j 0 = 1) ∧
      (∀ a < i.1, ∀ j < i.2.1 - 1 + 1, ∀ k < i.2.1 - 1 + 1, (row v a j).getD k 0 =
        pay (i.2.1 - 1) i.2.2.2.1 a j - pay (i.2.1 - 1) i.2.2.2.1 a k) ∧
      (∀ a < i.1, ∀ j < i.2.1 - 1 + 1, ent c a j = q - pay (i.2.1 - 1) i.2.2.1 a j) ∧
      0 ≤ θ ∧ 0 ≤ C ∧
      (∀ a < i.1, ∀ j < i.2.1 - 1 + 1, ∀ k < i.2.1 - 1 + 1,
        |pay (i.2.1 - 1) i.2.2.2.1 a j - pay (i.2.1 - 1) i.2.2.2.1 a k| ≤ C) ∧
      (q + θ * C - p) * ((i.2.2.2.2 : ℚ) + 1) ≤ 1) ∧
    CodeC (((i.1, i.2.1 - 1), t), ([], s), v, c) ∧
    LowOK (i.2.1 - 1) t [] s θ ∧
    RPath ((((((i.1, i.2.1 - 1), i.2.2.1, i.2.2.2.1), k), Y), 1, p) : PJ)

section

attribute [local irreducible] Computable

theorem search_accept : Search fun i : Input × ℚ ↦ Accept i.1 i.2 := by
  unfold Accept
  refine Search.ex (Search.ex (Search.ex (Search.ex (Search.ex (Search.ex (Search.ex (Search.ex
    (Search.ex (Search.and (Dcd.search ?_) (Search.and ?_ (Search.and ?_ ?_)))))))))))
  · dcd
  · srch using search_codeC
  · exact search_lowOK.comp
      (f := fun q : (((((((((Input × ℚ) × ℕ) × ℚ) × ℚ) × ℚ) × List (List (List ℚ))) ×
        List (List ℚ)) × List ℕ) × ℕ) × List ℚ ↦
        ((((q.1.1.1.1.1.1.1.1.1.1.2.1 - 1, q.1.1.1.1.1.1.1.1.2), []), q.1.1.2),
          q.1.1.1.1.1.1.2)) (by fun_prop)
  · srch using search_rPath

end

section

variable {m : ℕ+} {n : ℕ} {O L : Payoffs ℚ m n.succPNat}

theorem norm_vec_le {C : ℚ} (h0 : 0 ≤ C) (h : ∀ a < (m : ℕ), ∀ j < n + 1, ∀ k < n + 1,
    |pay n (entries L) a j - pay n (entries L) a k| ≤ C) (a : Fin m) (j : Fin (n + 1)) :
    ‖vec (Game.ofRat O L) a j‖ ≤ C := by
  refine (pi_norm_le_iff_of_nonneg (by exact_mod_cast h0)).2 fun k ↦ ?_
  have : |L a j - L a k| ≤ C := (congrArg₂ (fun x y : ℚ ↦ |x - y|) (pay_entries L a j)
    (pay_entries L a k)).symm.trans_le (h a a.2 j j.2 k k.2)
  rw [Real.norm_eq_abs]
  change |(L a j : ℝ) - L a k| ≤ C
  exact_mod_cast this

theorem Accept.sound {k : ℕ} {p : ℚ}
    (h : Accept ((m : ℕ), n + 1, entries O, entries L, k) p) :
    |(p : ℝ) - Ustar (Game.ofRat O L)| ≤ 1 / ((k : ℝ) + 1) := by
  obtain ⟨t, q, θ, C, v, c, s, l, Y, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hC, hl, hr⟩ := h
  simp only [Nat.add_sub_cancel] at *
  have hs : sel n s = Finset.univ := by
    ext j
    simpa [mem_sel] using h1 j j.2
  have hz : sel n [] = ∅ := by
    ext j
    simp [mem_sel]
  have hv : (fun a j ↦ cst (vecs m n v a j)) = vec (Game.ofRat O L) := by
    ext a j k
    have := h2 a a.2 j j.2 k k.2
    rw [pay_entries, pay_entries] at this
    change ((row v a j).getD k 0 : ℝ) = L a j - L a k
    rw [this]
    push_cast
    rfl
  have hc : (fun a j ↦ (csts m n c a j : ℝ)) = fun a j ↦ (q : ℝ) - (Game.ofRat O L).uO a j := by
    ext a j
    have := h3 a a.2 j j.2
    rw [pay_entries] at this
    change (ent c a j : ℝ) = q - O a j
    rw [this]
    push_cast
    rfl
  have hsol := hC.sound.solves
  dsimp only at hsol
  rw [hs, hz, hv, hc] at hsol
  have hlow := hl.sound
  rw [hs, hz] at hlow
  have up := Ustar_le_of_solves (G := Game.ofRat O L) hsol (homog_fn n t).zero
    (by exact_mod_cast h4) (norm_vec_le h5 h6) hlow
  have hreach := hr.reach (G := Game.ofRat O L)
    (fun a j ↦ congrArg (Rat.cast (K := ℝ)) (pay_entries O a j).symm)
    (fun a j ↦ congrArg (Rat.cast (K := ℝ)) (pay_entries L a j).symm) rfl
  dsimp only at hreach
  rw [Rat.cast_one] at hreach
  have lo := le_Ustar hreach one_pos
  rw [div_one] at lo
  have h7' : ((q : ℝ) + θ * C - p) * ((k : ℝ) + 1) ≤ 1 := by exact_mod_cast h7
  rw [← le_div_iff₀ (by positivity)] at h7'
  exact abs_le.2 ⟨by linarith, by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]⟩

theorem exists_accept (hG : GeneratesModConstants (Game.ofRat O L).uL) (k : ℕ) :
    ∃ p, Accept ((m : ℕ), n + 1, entries O, entries L, k) p := by
  classical
  set G := Game.ofRat O L
  have hε : (0 : ℝ) < 1 / (3 * ((k : ℝ) + 1)) := by positivity
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_add_of_pos_right (Ustar G) hε)
  obtain ⟨l, Y, p, hp, hp'⟩ := exists_rPath (G := G) (O := entries O) (L := entries L)
    (fun a j ↦ congrArg (Rat.cast (K := ℝ)) (pay_entries O a j).symm)
    (fun a j ↦ congrArg (Rat.cast (K := ℝ)) (pay_entries L a j).symm) (sub_lt_self (Ustar G) hε)
  let C : ℚ := 1 + ∑ a, ∑ j, ∑ k, |L a j - L a k|
  have hC : ∀ a j k, |L a j - L a k| ≤ C := by
    intro a j k
    have h1 := Finset.single_le_sum (f := fun k ↦ |L a j - L a k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ k)
    have h2 := Finset.single_le_sum (f := fun j ↦ ∑ k, |L a j - L a k|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h3 := Finset.single_le_sum (f := fun a ↦ ∑ j, ∑ k, |L a j - L a k|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ a)
    exact (h1.trans (h2.trans h3)).trans (le_add_of_nonneg_left zero_le_one)
  have hC0 : 0 < C := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let θ : ℚ := 1 / (3 * ((k : ℚ) + 1)) / C
  have hθ : 0 < θ := by positivity
  have hθC : (θ : ℝ) * C = 1 / (3 * ((k : ℝ) + 1)) := by
    have : θ * C = 1 / (3 * ((k : ℚ) + 1)) := div_mul_cancel₀ _ hC0.ne'
    have := congrArg (Rat.cast (K := ℝ)) this
    push_cast at this
    exact this
  -- the certificate
  let w : Fin m → Fin (n + 1) → Fin (n + 1) → ℚ := fun a j k ↦ L a j - L a k
  have hw : (fun a j ↦ cst (w a j)) = vec G := by
    ext a j k
    change ((L a j - L a k : ℚ) : ℝ) = L a j - L a k
    push_cast
    rfl
  obtain ⟨B, hB, hf⟩ := exists_nice_pot hG le_rfl
  have hη : 0 < min (θ / 2 : ℝ) (q - Ustar G) :=
    lt_min (by have : (0 : ℝ) < θ := by exact_mod_cast hθ
               linarith) (sub_pos.2 hq)
  obtain ⟨g, hg, hg'⟩ := approx (m := m) (N := n + 1) _ ∅ Finset.univ le_rfl
    (Finset.disjoint_empty_right _) Finset.univ_nonempty w (fun a j ↦ Ustar G - G.uO a j)
    (fun a j ↦ q - O a j) B _ (pot G (Ustar G)) hη hB (fun a j _ ↦ sub_self _)
    (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _)) hf
    (by rw [hw]; exact solves_pot hG le_rfl) (fun a j _ ↦ by
      have := min_le_right (θ / 2 : ℝ) (q - Ustar G)
      change Ustar G - (O a j : ℝ) + _ ≤ _
      push_cast
      linarith)
  obtain ⟨t, rfl, ht⟩ := hg.exists_code
  obtain ⟨s, hs⟩ := exists_sel (n := n) Finset.univ
  obtain ⟨v, hv⟩ := exists_vecs w
  obtain ⟨c, hc⟩ := exists_csts (fun (a : Fin m) (j : Fin (n + 1)) ↦ q - O a j)
  have hz : sel n [] = ∅ := by
    ext j
    simp [mem_sel]
  refine ⟨p, t, q, θ, C, v, c, s, l, Y, ⟨fun j hj ↦ ?_, fun a ha j hj i hi ↦ ?_,
    fun a ha j hj ↦ ?_, hθ.le, hC0.le, fun a ha j hj i hi ↦ ?_, ?_⟩, ht _ _ _ _ hz hs hv hc, ?_, hp⟩
  · exact mem_sel.1 (hs ▸ Finset.mem_univ (⟨j, hj⟩ : Fin (n + 1)))
  · exact (congrFun (congrFun (congrFun hv ⟨a, ha⟩) ⟨j, hj⟩) ⟨i, hi⟩).trans (congrArg₂ _
      (pay_entries L ⟨a, ha⟩ ⟨j, hj⟩).symm (pay_entries L ⟨a, ha⟩ ⟨i, hi⟩).symm)
  · exact (congrFun (congrFun hc ⟨a, ha⟩) ⟨j, hj⟩).trans
      (congrArg _ (pay_entries O ⟨a, ha⟩ ⟨j, hj⟩).symm)
  · exact (congrArg _ (congrArg₂ _ (pay_entries L ⟨a, ha⟩ ⟨j, hj⟩)
      (pay_entries L ⟨a, ha⟩ ⟨i, hi⟩))).trans_le (hC _ _ _)
  · have h1 : (q : ℝ) + θ * C - p ≤ 1 / ((k : ℝ) + 1) := by
      have : 1 / ((k : ℝ) + 1) = 3 * (1 / (3 * ((k : ℝ) + 1))) := by field_simp
      rw [hθC, this]
      linarith
    rw [le_div_iff₀ (by positivity)] at h1
    exact_mod_cast h1
  · refine LowOK.complete fun x hx hx0 ↦ ?_
    change x ∈ Dom (sel n []) (sel n s) at hx
    rw [hz, hs] at hx
    have h1 := (hg' x hx).1
    have h2 := pot_nonneg (G := G) le_rfl x
    have h3 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h4 : min (θ / 2 : ℝ) (q - Ustar G) * ‖x‖ ≤ θ / 2 * ‖x‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) h3.le
    have h5 : (0 : ℝ) < θ * ‖x‖ := mul_pos (by exact_mod_cast hθ) h3
    change -(θ * ‖x‖) < fn n t x
    linarith

end

/-- One algorithm approximates the value of every rational game with the given sizes that satisfies
the assumption. -/
theorem uniform_approximation :
    ∃ f : (ℕ × ℕ × List ℚ × List ℚ × ℕ) → Part ℚ, Partrec f ∧
      ∀ (m N : ℕ+) (O L : Payoffs ℚ m N) (n : ℕ),
        let G := Game.ofRat O L
        GeneratesModConstants G.uL →
          ∃ q ∈ f ((m : ℕ), (N : ℕ), entries O, entries L, n),
            |(q : ℝ) - Ustar G| ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨f, hf, H⟩ := Search.exists_partrec search_accept
  refine ⟨f, hf, fun m N O L k ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n.succPNat := ⟨N.natPred, (PNat.succPNat_natPred N).symm⟩
  intro G hG
  obtain ⟨q, hq, h⟩ := H _ (exists_accept hG k)
  exact ⟨q, hq, h.sound⟩

end Steering
