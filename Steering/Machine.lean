module

public import Steering.Stack
public import Steering.NetworkGame

/-!
# The network of a stack machine

The network follows the run of the machine. Its track reaches the terminal exactly when the machine
halts.
-/

@[expose] public section

noncomputable section

open Matrix Function StateTransition

namespace Steering

/-- A machine with several stacks. A step removes the top symbol of the stack `stack q`, if there is
one, puts the word `word q o` in its place, and goes to the next state or halts. -/
structure Machine (Q K Γ : Type*) where
  start : Q
  stack : Q → K
  next : Q → Option Γ → Option Q
  word : Q → Option Γ → List Γ

namespace Machine

variable {Q K Γ : Type*} [DecidableEq K]

/-- One step. The state `none` is the halting state. -/
def step (m : Machine Q K Γ) :
    Option Q × (K → List Γ) → Option (Option Q × (K → List Γ))
  | (none, _) => none
  | (some q, S) => some (m.next q (S (m.stack q)).head?,
      update S (m.stack q) (m.word q (S (m.stack q)).head? ++ (S (m.stack q)).tail))

/-- The machine halts when it starts with the stacks `S`. -/
def Halts (m : Machine Q K Γ) (S : K → List Γ) : Prop :=
  ∃ S', Reaches m.step (some m.start, S) (none, S')

/-- The vertices of the network. The bit makes the graph free of short cycles. -/
inductive Vert (Q Γ : Type*)
  | s
  | t
  | a (q : Q) (i : Bool)
  | b (q : Q) (o : Option Γ) (i : Bool)
  deriving DecidableEq, Fintype

/-- The edges: the start, reading the symbol `o`, and writing. -/
inductive Edge (Q Γ : Type*)
  | start
  | read (q : Q) (o : Option Γ) (i : Bool)
  | write (q : Q) (o : Option Γ) (i : Bool)
  deriving DecidableEq, Fintype

/-- The vertex of a state. -/
def vert (i : Bool) : Option Q → Vert Q Γ
  | none => .t
  | some q => .a q i

variable [Fintype K] [Fintype Γ] (m : Machine Q K Γ)

/-- The matrix with all columns `x`. -/
def allCols (x : K × Bool → ℝ) : Matrix (K × Bool) (K × Bool) ℝ := fun i _ ↦ x i

omit [DecidableEq K] in
theorem allCols_mulVec (x z : K × Bool → ℝ) : allCols x *ᵥ z = mass z • x := by
  ext i
  simp [allCols, mulVec, dotProduct, mass, ← Finset.mul_sum, mul_comm]

theorem mass_single (k : K) (i : Bool) : mass (Pi.single (k, i) (1 : ℝ)) = 1 := by
  simp [mass]

omit [Fintype K] [Fintype Γ] in
theorem mem_step {q : Q} {S : K → List Γ} {c : Option Q × (K → List Γ)}
    (h : c ∈ m.step (some q, S)) : c = (m.next q (S (m.stack q)).head?,
      update S (m.stack q) (m.word q (S (m.stack q)).head? ++ (S (m.stack q)).tail)) :=
  (Option.some.inj h).symm

/-- The network of the machine with the initial stacks `S₀`. -/
def network (S₀ : K → List Γ) : Network (Vert Q Γ) (Edge Q Γ) (K × Bool) where
  s := .s
  t := .t
  src
    | .start => .s
    | .read q _ i => .a q i
    | .write q o i => .b q o i
  tgt
    | .start => .a m.start false
    | .read q o i => .b q o i
    | .write q o i => vert (!i) (m.next q o)
  use
    | .read q o _ => Stack.putBack (m.stack q) o
    | _ => 1
  make
    | .start => allCols (Stack.vec S₀)
    | .read _ _ _ => 1
    | .write q o _ => Stack.write (m.stack q) (m.word q o) o
  read
    | .read q o _ => Stack.putBack (m.stack q) o
    | _ => 1
  dec
    | .s => allCols (Stack.vec S₀)
    | .b q o _ => Stack.write (m.stack q) (m.word q o) o
    | _ => 1
  unit := Pi.single (m.stack m.start, false) 1
  L := 4 * Stack.B Γ + 3
  κ := 1 / ((Stack.B Γ + 1) * Fintype.card K)
  Track
    | .s, y => y = Pi.single (m.stack m.start, false) 1
    | .t, y => ∃ S, Reaches m.step (some m.start, S₀) (none, S) ∧ y = Stack.vec S
    | .a q _, y => ∃ S, Reaches m.step (some m.start, S₀) (some q, S) ∧ y = Stack.vec S
    | .b q o _, y => ∃ S, Reaches m.step (some m.start, S₀) (some q, S) ∧
        o = (S (m.stack q)).head? ∧ y = Stack.vec (Stack.pop S (m.stack q))
  use_stoch := by
    rintro (_ | _ | _)
    · exact stochastic_one
    · exact Stack.stochastic_putBack _ _
    · exact stochastic_one
  make_stoch := by
    have : Nonempty K := ⟨m.stack m.start⟩
    rintro (_ | _ | _)
    · exact ⟨fun i _ ↦ Stack.vec_nonneg _ _, fun _ ↦ Stack.mass_vec _⟩
    · exact stochastic_one
    · exact Stack.stochastic_write _ _ _
  read_stoch := by
    rintro (_ | _ | _)
    · exact stochastic_one
    · exact Stack.stochastic_putBack _ _
    · exact stochastic_one
  dec_stoch := by
    have : Nonempty K := ⟨m.stack m.start⟩
    rintro (_ | _ | _ | _)
    · exact ⟨fun i _ ↦ Stack.vec_nonneg _ _, fun _ ↦ Stack.mass_vec _⟩
    · exact stochastic_one
    · exact stochastic_one
    · exact Stack.stochastic_write _ _ _
  dec_use := by rintro (_ | _ | _) <;> simp
  edge_ext := by rintro (_ | _ | _) (_ | _ | _) h h' <;> simp_all
  two_steps := by
    have hv : ∀ (i : Bool) (o : Option Q) (v : Vert Q Γ), vert i o = v →
        v = .t ∨ ∃ q, v = .a q i := by
      rintro i (_ | q) v rfl
      · exact .inl rfl
      · exact .inr ⟨q, rfl⟩
    rintro (_ | ⟨q, o, i⟩ | ⟨q, o, i⟩) (_ | ⟨q', o', i'⟩ | ⟨q', o', i'⟩) h
    · simp at h
    · refine ⟨by simp, ?_⟩
      rintro (_ | _ | _) <;> simp
    · simp at h
    · simp at h
    · simp at h
    · simp only [Vert.b.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      constructor
      · intro h
        rcases hv _ _ _ h with h | ⟨_, h⟩ <;> simp at h
      · rintro (_ | _ | _) he h
        · simp at he
        · rcases hv _ _ _ h with h | ⟨_, h⟩ <;> simp at h
        · simp at he
    · rcases hv _ _ _ h.symm with h | ⟨_, h⟩ <;> simp at h
    · rcases hv _ _ _ h.symm with h' | ⟨_, h'⟩
      · simp at h'
      simp only [Vert.a.injEq] at h'
      refine ⟨by simp [h'.2], ?_⟩
      rintro (_ | _ | _) he h
      · simp at he
      · simp at he
      · rcases hv _ _ _ h.symm with h | ⟨_, h⟩ <;> simp at h
    · rcases hv _ _ _ h.symm with h | ⟨_, h⟩ <;> simp at h
  src_ne_t := by rintro (_ | _ | _) <;> simp
  tgt_ne_s := by
    rintro (_ | _ | ⟨q, o, i⟩)
    · simp
    · simp
    · cases h : m.next q o <;> simp [vert, h]
  t_ne_s := by simp
  s_not_to_t := by rintro (_ | _ | _) <;> simp
  only_to_t := by rintro (_ | _ | _) (_ | _ | _) h h' <;> simp_all
  unit_nonneg := fun l ↦ by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  unit_mass := mass_single _ _
  dec_s := fun x ↦ by simp only [allCols_mulVec, mass_single, one_smul]
  one_le_L := by
    have : (0 : ℝ) < Stack.B Γ := by exact_mod_cast Stack.B_pos (Γ := Γ)
    linarith
  κ_pos := by
    have : (0 : ℝ) < Stack.B Γ := by exact_mod_cast Stack.B_pos (Γ := Γ)
    have : (0 : ℝ) < Fintype.card K := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨m.stack m.start⟩
    positivity
  track_s := rfl
  track_mass := by
    have : Nonempty K := ⟨m.stack m.start⟩
    rintro (_ | _ | _ | _) y h
    · rw [show y = _ from h, mass_single]
    · obtain ⟨S, -, rfl⟩ := h
      exact Stack.mass_vec _
    · obtain ⟨S, -, rfl⟩ := h
      exact Stack.mass_vec _
    · obtain ⟨S, -, -, rfl⟩ := h
      exact Stack.mass_vec _
  next := by
    have hB : (0 : ℝ) < Stack.B Γ := by exact_mod_cast Stack.B_pos (Γ := Γ)
    have hL : ∀ x : K × Bool → ℝ, nrm x ≤ (4 * Stack.B Γ + 3) * nrm x := fun x ↦
      le_mul_of_one_le_left (nrm_nonneg x) (by linarith)
    rintro (_ | _ | ⟨q, i⟩ | ⟨q, o, i⟩) y h hv
    · obtain rfl : y = _ := h
      refine ⟨.start, Stack.vec S₀, rfl, ⟨S₀, .refl, rfl⟩, fun z _ c _ ↦ ?_, ?_⟩
      · simp only [allCols_mulVec, mass_single, one_smul, one_mulVec]
        exact hL _
      · rintro (_ | _ | _) h1 h2 <;> simp at h1 h2
    · exact absurd rfl hv
    · obtain ⟨S, hS, rfl⟩ := h
      refine ⟨.read q (S (m.stack q)).head? i, Stack.vec (Stack.pop S (m.stack q)), rfl,
        ⟨S, hS, rfl, rfl⟩, fun z _ c _ ↦ ?_, ?_⟩
      · have := Stack.nrm_write_le (m.stack q) (m.word q (S (m.stack q)).head?)
          (S (m.stack q)).head? (z - c • Stack.vec (Stack.pop S (m.stack q)))
        simp only [mulVec_sub, mulVec_smul, Stack.putBack_vec] at this
        simpa only [one_mulVec] using this
      · rintro (_ | ⟨q', o, i'⟩ | _) h1 h2 z hz c hc
        · simp at h1
        · simp only [Vert.a.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          simp only [one_mulVec]
          exact Stack.le_nrm_putBack S _ (fun h ↦ h2 (by rw [h])) hz hc
        · simp at h1
    · obtain ⟨S, hS, rfl, rfl⟩ := h
      have hS' := hS.tail (show _ ∈ m.step (some q, S) from rfl)
      refine ⟨.write q (S (m.stack q)).head? i, Stack.vec (update S (m.stack q)
        (m.word q (S (m.stack q)).head? ++ (S (m.stack q)).tail)), rfl, ?_, fun z _ c _ ↦ ?_, ?_⟩
      · cases h : m.next q (S (m.stack q)).head? with
        | none =>
          rw [h] at hS'
          simp only [vert, h]
          exact ⟨_, hS', rfl⟩
        | some q' =>
          rw [h] at hS'
          simp only [vert, h]
          exact ⟨_, hS', rfl⟩
      · rw [Stack.write_vec]
        cases h : m.next q (S (m.stack q)).head? <;> simp only [vert, h, one_mulVec] <;>
          exact hL _
      · rintro (_ | _ | ⟨q', o, i'⟩) h1 h2 <;> simp_all

variable {m}

theorem not_track {S₀ : K → List Γ} (h : ¬ m.Halts S₀) (y : K × Bool → ℝ) :
    ¬ (m.network S₀).Track (m.network S₀).t y := by
  rintro ⟨S, hS, -⟩
  exact h ⟨S, hS⟩

/-- The run of the machine gives a way through the network. -/
theorem chain {S₀ : K → List Γ} {c : Option Q × (K → List Γ)}
    (h : Reaches m.step (some m.start, S₀) c) :
    ∃ i, (m.network S₀).Chain (vert i c.1) (Stack.vec c.2) := by
  induction h with
  | refl =>
    refine ⟨false, ?_⟩
    have h0 : (m.network S₀).Chain .s
        ((1 : Matrix (K × Bool) (K × Bool) ℝ) *ᵥ Pi.single (m.stack m.start, false) 1) := by
      rw [one_mulVec]
      exact .start
    have h1 : (m.network S₀).Chain (.a m.start false)
        (allCols (Stack.vec S₀) *ᵥ Pi.single (m.stack m.start, false) 1) :=
      Network.Chain.step (𝒩 := m.network S₀) (e := .start) h0 (m.network S₀).unit_nonneg
    rwa [allCols_mulVec, mass_single, one_smul] at h1
  | @tail c c' _ hc ih =>
    obtain ⟨i, ih⟩ := ih
    rcases c with ⟨_ | q, S⟩
    · simp [step] at hc
    obtain rfl := m.mem_step hc
    refine ⟨!i, ?_⟩
    have hz := Stack.vec_nonneg (Stack.pop S (m.stack q))
    have h0 : (m.network S₀).Chain (.a q i) (Stack.putBack (m.stack q) (S (m.stack q)).head? *ᵥ
        Stack.vec (Stack.pop S (m.stack q))) := by
      rw [Stack.putBack_vec]
      exact ih
    have h1 := Network.Chain.step (𝒩 := m.network S₀) (e := .read q (S (m.stack q)).head? i) h0 hz
    have h2 : (m.network S₀).Chain (vert (!i) (m.next q (S (m.stack q)).head?))
        (Stack.write (m.stack q) (m.word q (S (m.stack q)).head?) (S (m.stack q)).head? *ᵥ
          Stack.vec (Stack.pop S (m.stack q))) :=
      Network.Chain.step (𝒩 := m.network S₀) (e := .write q (S (m.stack q)).head? i) h1 hz
    rwa [Stack.write_vec] at h2

theorem chain_t {S₀ : K → List Γ} (h : m.Halts S₀) :
    ∃ y, (m.network S₀).Chain (m.network S₀).t y :=
  let ⟨S, hS⟩ := h
  let ⟨_, hi⟩ := chain hS
  ⟨Stack.vec S, hi⟩

end Machine

end Steering
