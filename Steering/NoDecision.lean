module

public import Steering.Compile
public import Steering.RatArith
public import Steering.Assumptions

/-!
# Deciding whether there is any gain

The games of the machine with an undecidable halting problem depend on the input only through one
rational number, which is computable.
-/

public section

noncomputable section

open Matrix Function Turing.PartrecToTM2 Steering.Network

namespace Steering.Machine

variable {Q : Type} [Fintype Q] [DecidableEq Q] (m : Machine Q K' Γ')

/-- The code of the input stack. -/
def x (n : ℕ) : ℚ := Stack.enc (List.replicate n Γ'.bit0 ++ [Γ'.bit1, Γ'.cons])

theorem computable_x : Computable x := by
  refine (Computable.nat_rec (f := fun n : ℕ ↦ n) (g := fun _ ↦ Stack.enc [Γ'.bit1, Γ'.cons])
    (h := fun _ p ↦ (Stack.digit Γ'.bit0 + p.2) * (Stack.B Γ')⁻¹) .id (.const _) ?_).of_eq ?_
  · exact (RatEncoding.computable_mul.comp (RatEncoding.computable_add.comp (.const _)
      (Computable.snd.comp .snd)) (.const _)).to₂
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only at ih ⊢
      rw [ih, x, x, List.replicate_succ, List.cons_append, Stack.enc, div_eq_mul_inv]

/-- The rational numbers inside the real numbers. -/
abbrev F : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange

theorem ratCast_mem (q : ℚ) : (q : ℝ) ∈ F := ⟨q, rfl⟩

/-- Rational combinations of `1` and the code of the input. -/
def Aff (f : ℕ → ℝ) : Prop := ∃ a b : ℚ, ∀ n, f n = a + b * x n

theorem Aff.const {r : ℝ} (h : r ∈ F) : Aff fun _ ↦ r :=
  let ⟨q, hq⟩ := h
  ⟨q, 0, fun _ ↦ by simp [← hq]⟩

theorem Aff.add {f g : ℕ → ℝ} (hf : Aff f) (hg : Aff g) : Aff fun n ↦ f n + g n :=
  let ⟨a, b, h⟩ := hf
  let ⟨a', b', h'⟩ := hg
  ⟨a + a', b + b', fun n ↦ by dsimp only; rw [h, h']; push_cast; ring⟩

theorem Aff.mul {r : ℝ} (hr : r ∈ F) {f : ℕ → ℝ} (hf : Aff f) : Aff fun n ↦ r * f n :=
  let ⟨q, hq⟩ := hr
  let ⟨a, b, h⟩ := hf
  ⟨q * a, q * b, fun n ↦ by dsimp only; rw [h, ← hq]; simp; ring⟩

theorem Aff.neg {f : ℕ → ℝ} (hf : Aff f) : Aff fun n ↦ -f n :=
  let ⟨a, b, h⟩ := hf
  ⟨-a, -b, fun n ↦ by dsimp only; rw [h]; push_cast; ring⟩

theorem Aff.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} (h : ∀ i, Aff (f i)) :
    Aff fun n ↦ ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Aff.const (zero_mem F)
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem Aff.ite (p : Prop) [Decidable p] {f g : ℕ → ℝ} (hf : Aff f) (hg : Aff g) :
    Aff fun n ↦ if p then f n else g n := by
  split_ifs
  · exact hf
  · exact hg

theorem aff_vec (y : K' × Bool) : Aff fun n ↦ Stack.vec (input n) y := by
  obtain ⟨k, i⟩ := y
  have h : ∃ a b : ℚ, ∀ n, Stack.enc (input n k) = a + b * x n := by
    cases k with
    | main => exact ⟨0, 1, fun n ↦ by simp [input, x]⟩
    | _ => exact ⟨0, 0, fun n ↦ by simp [input, Stack.enc]⟩
  obtain ⟨a, b, h⟩ := h
  cases i
  · refine ⟨a / Fintype.card K', b / Fintype.card K', fun n ↦ ?_⟩
    simp only [Stack.vec, h, Bool.false_eq_true, ite_false]
    push_cast
    ring
  · refine ⟨(1 - a) / Fintype.card K', -b / Fintype.card K', fun n ↦ ?_⟩
    simp only [Stack.vec, h, ite_true]
    push_cast
    ring

theorem T_mem (k : K') {α β : ℝ} (hα : α ∈ F) (hβ : β ∈ F) (i j : K' × Bool) :
    Stack.T k α β i j ∈ F := by
  obtain ⟨k₁, i⟩ := i
  obtain ⟨k₂, j⟩ := j
  rw [Stack.T]
  split_ifs
  · cases i <;> cases j
    · exact add_mem hα hβ
    · exact hβ
    · exact sub_mem (sub_mem (one_mem _) hα) hβ
    · exact sub_mem (one_mem _) hβ
  · exact one_mem _
  · exact zero_mem _
  · exact zero_mem _

theorem one_apply_mem (i j : K' × Bool) : (1 : Matrix (K' × Bool) (K' × Bool) ℝ) i j ∈ F := by
  rw [Matrix.one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

omit [Fintype Q] [DecidableEq Q] in
theorem aff_use (e : Edge Q Γ') (i j : K' × Bool) :
    Aff fun n ↦ (m.network (input n)).use e i j := by
  rcases e with _ | ⟨q, _ | a, _⟩ | _
  · exact .const (one_apply_mem i j)
  · exact .const (T_mem _ (zero_mem _) (zero_mem _) i j)
  · exact .const (T_mem _ (ratCast_mem _) (ratCast_mem _) i j)
  · exact .const (one_apply_mem i j)

omit [Fintype Q] [DecidableEq Q] in
theorem aff_make (e : Edge Q Γ') (i j : K' × Bool) :
    Aff fun n ↦ (m.network (input n)).make e i j := by
  rcases e with _ | _ | ⟨q, _ | a, _⟩
  · exact aff_vec i
  · exact .const (one_apply_mem i j)
  · exact .const (T_mem _ (zero_mem _) (ratCast_mem _) i j)
  · exact .const (T_mem _ (ratCast_mem _) (ratCast_mem _) i j)

theorem L_mem : (4 * Stack.B Γ' + 3 : ℝ) ∈ F := by
  exact_mod_cast ratCast_mem (4 * Stack.B Γ' + 3)

omit [Fintype Q] [DecidableEq Q] in
theorem ρ_mem (S : K' → List Γ') : (m.network S).ρ ∈ F :=
  div_mem (one_mem _) (mul_mem (ofNat_mem _ 2) L_mem)

omit [DecidableEq Q] in
theorem penalty_mem (S : K' → List Γ') : (m.network S).penalty ∈ F := by
  refine mul_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ _)) (add_mem (add_mem (mul_mem
    (ofNat_mem _ 5) (add_mem (one_mem _) (div_mem (one_mem _) ?_))) (ofNat_mem _ 2)) (one_mem _))
  exact div_mem (one_mem _) (mul_mem (add_mem (ratCast_mem _) (one_mem _)) (natCast_mem _ _))

omit [Fintype Q] in
theorem aff_blk (e : Edge Q Γ') (l : K' × Bool) (v : Vert Q Γ') (i : K' × Bool) :
    Aff fun n ↦ (m.network (input n)).blk e (Pi.single l 1) v i := by
  have h1 := Aff.ite (v = (m.network (input 0)).tgt e) ((aff_make m e i l).mul (ρ_mem m (input 0)))
    (.const (zero_mem F))
  have h2 := Aff.ite (v = (m.network (input 0)).src e) (aff_use m e i l) (.const (zero_mem F))
  refine (congrArg Aff (funext fun n ↦ ?_)).mp (h1.add h2.neg)
  rw [Network.blk, Pi.sub_apply, sub_eq_add_neg]
  congr 1
  · change _ = (if v = (m.network (input 0)).tgt e then _ else _ : K' × Bool → ℝ) i
    split_ifs
    · rw [mulVec_single_one]; rfl
    · rfl
  · change _ = -(if v = (m.network (input 0)).src e then _ else _ : K' × Bool → ℝ) i
    split_ifs
    · rw [mulVec_single_one]; rfl
    · rfl

theorem aff_lift {X : ℕ → Vert Q Γ' → K' × Bool → ℝ} (h : ∀ v i, Aff fun n ↦ X n v i)
    (i : Coord (Vert Q Γ') (Edge Q Γ') (K' × Bool)) :
    Aff fun n ↦ (m.network (input n)).lift (X n) i := by
  rcases i with ⟨v, i⟩ | _ | e
  · exact h v i
  · exact Aff.sum _ fun u ↦ Aff.ite (u = (m.network (input 0)).s) (.const (zero_mem F))
      (Aff.sum _ fun l ↦ h u l)
  · exact Aff.sum _ fun u ↦ Aff.ite
      (u = (m.network (input 0)).src e ∨ u = (m.network (input 0)).tgt e) (.const (zero_mem F))
      (Aff.sum _ fun l ↦ h u l)

theorem aff_gaps (a : Act (Vert Q Γ') (Edge Q Γ') (K' × Bool))
    (i : Coord (Vert Q Γ') (Edge Q Γ') (K' × Bool)) :
    Aff fun n ↦ (m.network (input n)).gaps a i := by
  have hs : ∀ {ι : Type} [DecidableEq ι] (i j : ι), (Pi.single i 1 : ι → ℝ) j ∈ F := by
    intro ι _ i j
    rw [Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  rcases a with ⟨e, l⟩ | _ | ⟨j, b⟩
  · exact aff_lift m (fun v i ↦ aff_blk m e l v i) i
  · refine aff_lift m (fun v i ↦ ?_) i
    change Aff fun n ↦ (if v = Vert.s then _ else _ : K' × Bool → ℝ) i
    split_ifs
    · exact .const (mul_mem (one_mem _) (hs _ _))
    · exact .const (zero_mem F)
  · cases b
    · exact .const (neg_mem (hs j i))
    · exact .const (hs j i)

theorem payoff_mem (a : Act (Vert Q Γ') (Edge Q Γ') (K' × Bool))
    (i : Coord (Vert Q Γ') (Edge Q Γ') (K' × Bool)) : (m.network (input 0)).payoff a i ∈ F := by
  rw [Network.payoff]
  split_ifs
  · rcases a with ⟨e, l⟩ | _
    · rw [Network.reward]
      split_ifs
      · exact ρ_mem _ _
      · exact zero_mem _
    · exact zero_mem _
  · exact neg_mem (penalty_mem _ _)

theorem abs_payoff_le (𝒩 : Network (Vert Q Γ') (Edge Q Γ') (K' × Bool))
    (a : Act (Vert Q Γ') (Edge Q Γ') (K' × Bool))
    (i : Coord (Vert Q Γ') (Edge Q Γ') (K' × Bool)) : |𝒩.payoff a i| ≤ 𝒩.penalty := by
  have : Nonempty (Vert Q Γ') := ⟨.s⟩
  have h0 := 𝒩.penalty_pos
  have h1 : 1 ≤ 𝒩.penalty := by
    have : (1 : ℝ) ≤ Fintype.card (Coord (Vert Q Γ') (Edge Q Γ') (K' × Bool)) := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    have := 𝒩.M_nonneg
    rw [Network.penalty]
    nlinarith
  rw [Network.payoff]
  split_ifs
  · have h2 : 0 ≤ 𝒩.reward a ∧ 𝒩.reward a ≤ 1 := by
      rcases a with ⟨e, l⟩ | _
      · rw [Network.reward]
        split_ifs
        · exact ⟨𝒩.ρ_pos.le, 𝒩.ρ_le_one⟩
        · norm_num
      · exact ⟨le_rfl, zero_le_one⟩
    rw [abs_of_nonneg h2.1]
    exact h2.2.trans h1
  · rw [abs_neg, abs_of_pos h0]

theorem computable_finArrow {α σ : Type*} [Primcodable α] [Primcodable σ] {k : ℕ}
    {f : α → Fin k → σ} (h : ∀ i, Computable fun a ↦ f a i) : Computable f :=
  ((Primrec.of_equiv_symm (e := (Equiv.vectorEquivFin σ k).symm)).to_comp.comp
    (Computable.vector_ofFn h)).of_eq fun a ↦ by
      ext i
      simp [Equiv.vectorEquivFin]

theorem no_decision :
    ∃ (m N : ℕ+) (O : Payoffs ℚ m N), (∀ a j, |O a j| ≤ 1) ∧
      ∀ D : Payoffs ℚ m N → Part Bool, Partrec D →
        ∃ L : Payoffs ℚ m N,
          let G := Game.ofRat O L
          (∀ a j, |L a j| ≤ 1) ∧
          GeneratesAll G.uL ∧
          NoWeakDominance G.uL ∧
          V G = 0 ∧
          decide (Ustar G > 0) ∉ D L ∧
          decide (Ustar G > V G) ∉ D L := by
  classical
  obtain ⟨Q, _, _, M, hM⟩ := exists_undecidable
  let A := Act (Vert Q Γ') (Edge Q Γ') (K' × Bool)
  let I := Coord (Vert Q Γ') (Edge Q Γ') (K' × Bool)
  let m : ℕ+ := ⟨Fintype.card A, Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩⟩
  let N : ℕ+ := ⟨Fintype.card I, Fintype.card_pos_iff.2 ⟨.inr none⟩⟩
  let eA : Fin m ≃ A := (Fintype.equivFin A).symm
  let eI : Fin N ≃ I := (Fintype.equivFin I).symm
  have : Nonempty (Vert Q Γ') := ⟨.s⟩
  have hp := (M.network (input 0)).penalty_pos
  have hO : ∀ a j, ∃ q : ℚ, (q : ℝ) =
      (M.network (input 0)).penalty⁻¹ * (M.network (input 0)).payoff (eA a) (eI j) := fun a j ↦
    mul_mem (inv_mem (penalty_mem M _)) (payoff_mem M _ _)
  choose O hO using hO
  have hL : ∀ a j, ∃ b c : ℚ, ∀ n, -(M.network (input n)).gaps (eA a) (eI j) = b + c * x n :=
    fun a j ↦ (aff_gaps M _ _).neg
  choose b c hL using hL
  let L : ℕ → Payoffs ℚ m N := fun n a j ↦ b a j + c a j * x n
  have hLc : Computable L := computable_finArrow fun a ↦ computable_finArrow fun j ↦
    RatEncoding.computable_add.comp (.const _)
      (RatEncoding.computable_mul.comp (.const _) computable_x)
  have hL' : ∀ n a j, (Game.ofRat O (L n)).uL a j = -(M.network (input n)).gaps (eA a) (eI j) := by
    intro n a j
    rw [hL]
    simp [Game.ofRat, L]
  have hO' : ∀ n a j, (Game.ofRat O (L n)).uO a j =
      (M.network (input 0)).penalty⁻¹ * (M.network (input n)).payoff (eA a) (eI j) := by
    intro n a j
    exact hO a j
  have hc := inv_pos.2 hp
  refine ⟨m, N, O, fun a j ↦ ?_, fun D hD ↦ ?_⟩
  · have h : |(O a j : ℝ)| ≤ 1 := by
      rw [hO, abs_mul, abs_of_pos hc, inv_mul_le_one₀ hp]
      exact abs_payoff_le _ _ _
    exact_mod_cast h
  by_contra hcon
  rw [not_exists] at hcon
  refine hM ⟨Classical.decPred _, Partrec.of_eq_tot (hD.comp hLc) fun n ↦ ?_⟩
  have hV : V (Game.ofRat O (L n)) = 0 := Network.V_eq_zero _ eA eI (hL' n) hc (hO' n)
  have hG := Network.generatesAll _ eA eI (hL' n)
  have hU : Ustar (Game.ofRat O (L n)) > 0 ↔ M.Halts (input n) := by
    constructor
    · intro h
      by_contra hn
      exact absurd (Network.Ustar_nonpos _ eA eI (hL' n) hc (hO' n) (not_track hn)) (not_le.2 h)
    · intro h
      obtain ⟨y, hy⟩ := chain_t h
      exact Network.Ustar_pos _ eA eI (hL' n) hc (hO' n) hy
  have hb : ∀ a j, |L n a j| ≤ 1 := by
    intro a j
    have h : |((L n a j : ℚ) : ℝ)| ≤ 1 := by
      have := hL' n a j
      rw [show ((L n a j : ℚ) : ℝ) = _ from this, abs_neg]
      exact Network.abs_gaps_le _ _ _
    exact_mod_cast h
  have h : decide (Ustar (Game.ofRat O (L n)) > 0) ∈ D (L n) := by
    by_contra h
    refine hcon (L n) ⟨hb, hG, hG.noWeakDominance, hV, h, ?_⟩
    rwa [hV]
  convert h using 2
  exact hU.symm

end Steering.Machine
