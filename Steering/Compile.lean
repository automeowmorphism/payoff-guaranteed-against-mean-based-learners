module

public import Steering.Machine
import all Mathlib.Computability.TuringMachine.ToPartrec
import all Mathlib.Computability.TuringMachine.StackTuringMachine

/-!
# A stack machine with an undecidable halting problem

Mathlib compiles partial recursive functions to programs for the model `TM2`. We turn such a
program into a `Machine`, one primitive statement at a time.
-/

@[expose] public section

noncomputable section

open Function StateTransition Turing

namespace Steering.Machine

theorem halts_iff {Q K Γ : Type*} [DecidableEq K] (m : Machine Q K Γ) (S : K → List Γ) :
    m.Halts S ↔ (eval m.step (some m.start, S)).Dom := by
  constructor
  · rintro ⟨S', h⟩
    exact Part.dom_iff_mem.2 ⟨_, mem_eval.2 ⟨h, rfl⟩⟩
  · intro h
    obtain ⟨⟨_ | q, S'⟩, hc⟩ := Part.dom_iff_mem.1 h
    · exact ⟨S', (mem_eval.1 hc).1⟩
    · exact absurd (mem_eval.1 hc).2 (by simp [step])

section Restrict

variable {Q K Γ : Type*} [DecidableEq K] (m : Machine Q K Γ) (P : Set Q) (hs : m.start ∈ P)
  (hP : ∀ q ∈ P, ∀ o, ∀ q' ∈ m.next q o, q' ∈ P)

/-- The machine on a set of states that contains the start and is closed under steps. -/
def restrict : Machine P K Γ where
  start := ⟨m.start, hs⟩
  stack q := m.stack q
  next q o := (m.next q o).pmap Subtype.mk (hP q q.2 o)
  word q o := m.word q o

theorem halts_restrict (S : K → List Γ) : (m.restrict P hs hP).Halts S ↔ m.Halts S := by
  rw [halts_iff, halts_iff]
  symm
  refine tr_eval_dom (tr := fun a b ↦ (Prod.map (Option.map Subtype.val) id a) = b) ?_ rfl
  rintro ⟨_ | q, S⟩ _ rfl
  · rfl
  · refine ⟨_, rfl, .single ?_⟩
    simp only [step, restrict, Prod.map, Option.map_some, id, Option.mem_def, Option.some.injEq,
      Prod.mk.injEq, and_true]
    have h : ∀ (x : Option Q) (h : ∀ q ∈ x, q ∈ P), x = (x.pmap Subtype.mk h).map Subtype.val := by
      rintro (_ | _) _ <;> rfl
    exact h _ _

end Restrict

section TM2

variable {K Γ Λ σ : Type*} [DecidableEq K] (M : Λ → TM2.Stmt (fun _ : K ↦ Γ) Λ σ) (k₀ : K)

/-- The machine of a program. A state is the rest of a statement and the value of the variable. -/
def ofTM2 (l : Λ) (v : σ) : Machine (TM2.Stmt (fun _ : K ↦ Γ) Λ σ × σ) K Γ where
  start := (M l, v)
  stack
    | (.push k _ _, _) | (.peek k _ _, _) | (.pop k _ _, _) => k
    | _ => k₀
  next
    | (.push _ _ q, v), _ => some (q, v)
    | (.peek _ f q, v), o | (.pop _ f q, v), o => some (q, f v o)
    | (.load f q, v), _ => some (q, f v)
    | (.branch f q₁ q₂, v), _ => some (cond (f v) q₁ q₂, v)
    | (.goto f, v), _ => some (M (f v), v)
    | (.halt, _), _ => none
  word
    | (.push _ f _, v), o => f v :: o.toList
    | (.pop _ _ _, _), _ => []
    | _, o => o.toList

/-- The configuration of the machine at the start of a statement. -/
def ofCfg (c : TM2.Cfg (fun _ : K ↦ Γ) Λ σ) :
    Option (TM2.Stmt (fun _ : K ↦ Γ) Λ σ × σ) × (K → List Γ) :=
  (c.l.map fun l ↦ (M l, c.var), c.stk)

theorem head_append_tail (l : List Γ) : l.head?.toList ++ l.tail = l := by
  cases l <;> rfl

theorem reaches_stepAux (l : Λ) (v₀ : σ) (q : TM2.Stmt (fun _ : K ↦ Γ) Λ σ) (v : σ)
    (S : K → List Γ) :
    Reaches₁ (ofTM2 M k₀ l v₀).step (some (q, v), S) (ofCfg M (TM2.stepAux q v S)) := by
  induction q generalizing v S with
  | push k f q ih =>
    refine .head ?_ (ih v (update S k (f v :: S k)))
    simp [step, ofTM2, head_append_tail]
  | peek k f q ih =>
    refine .head ?_ (ih (f v (S k).head?) S)
    simp [step, ofTM2, head_append_tail]
  | pop k f q ih =>
    refine .head ?_ (ih (f v (S k).head?) (update S k (S k).tail))
    simp [step, ofTM2]
  | load f q ih =>
    refine .head ?_ (ih (f v) S)
    simp [step, ofTM2, head_append_tail]
  | branch f q₁ q₂ ih₁ ih₂ =>
    have : (some (cond (f v) q₁ q₂, v), S) ∈
        (ofTM2 M k₀ l v₀).step (some (.branch f q₁ q₂, v), S) := by
      simp [step, ofTM2, head_append_tail]
    refine .head this ?_
    rw [TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    refine .single ?_
    simp [step, ofTM2, ofCfg, head_append_tail, TM2.stepAux]
  | halt =>
    refine .single ?_
    simp [step, ofTM2, ofCfg, head_append_tail, TM2.stepAux]

theorem halts_ofTM2 (l : Λ) (v : σ) (S : K → List Γ) :
    (ofTM2 M k₀ l v).Halts S ↔ (eval (TM2.step M) ⟨some l, v, S⟩).Dom := by
  rw [halts_iff]
  refine tr_eval_dom (tr := fun a b ↦ ofCfg M a = b) ?_ rfl
  rintro ⟨_ | l', v', S'⟩ _ rfl
  · rfl
  · exact ⟨_, rfl, reaches_stepAux M k₀ l v _ _ _⟩

/-- The states of a program with finitely many labels. -/
def states (A : Finset Λ) : Set (TM2.Stmt (fun _ : K ↦ Γ) Λ σ × σ) :=
  {q | some q.1 ∈ TM2.stmts M A}

omit [DecidableEq K] in
theorem finite_states [Finite σ] (A : Finset Λ) : (states M A).Finite := by
  refine (((TM2.stmts M A).finite_toSet.preimage (Option.some_injective _).injOn).prod
    (Set.finite_univ (α := σ))).subset ?_
  rintro ⟨q, v⟩ h
  exact ⟨h, trivial⟩

omit [DecidableEq K] in
theorem mem_states {A : Finset Λ} {l : Λ} (h : l ∈ A) (v : σ) : (M l, v) ∈ states M A := by
  classical
  simp only [states, TM2.stmts, Set.mem_ofPred_eq, Finset.mem_insertNone, Finset.mem_biUnion,
    Option.mem_def, Option.some.injEq, forall_eq']
  exact ⟨l, h, TM2.stmts₁_self⟩

omit [DecidableEq K] in
theorem next_mem_states {A : Finset Λ} (hA : ∀ l ∈ A, TM2.SupportsStmt A (M l)) (l : Λ) (v : σ) :
    ∀ q ∈ states M A, ∀ o, ∀ q' ∈ (ofTM2 M k₀ l v).next q o, q' ∈ states M A := by
  classical
  rintro ⟨q, v'⟩ hq o q' h
  have hsub : ∀ q₁, q₁ ∈ TM2.stmts₁ q → ∀ v, (q₁, v) ∈ states M A := fun q₁ h₁ _ ↦
    TM2.stmts_trans h₁ hq
  cases q with
  | push k f q | peek k f q | pop k f q | load f q =>
    obtain rfl := Option.some.inj h
    exact hsub _ (by simp [TM2.stmts₁, TM2.stmts₁_self]) _
  | branch f q₁ q₂ =>
    obtain rfl := Option.some.inj h
    refine hsub _ ?_ _
    cases f v' <;> simp [TM2.stmts₁, TM2.stmts₁_self]
  | goto f =>
    obtain rfl := Option.some.inj h
    simp only [states, TM2.stmts, Set.mem_ofPred_eq, Finset.mem_insertNone, Finset.mem_biUnion,
      Option.mem_def, Option.some.injEq, forall_eq'] at hq
    obtain ⟨l', hl', hq⟩ := hq
    exact mem_states M (TM2.stmts₁_supportsStmt_mono hq (hA l' hl') v') _
  | halt => simp [ofTM2] at h

end TM2

/-! ## The machine -/

open PartrecToTM2

deriving instance Fintype for K'

/-- The stacks with the number `2 ^ n` as the input. -/
def input (n : ℕ) : K' → List Γ' :=
  K'.elim (List.replicate n Γ'.bit0 ++ [Γ'.bit1, Γ'.cons]) [] [] []

theorem trList_two_pow (n : ℕ) :
    trList [2 ^ n] = List.replicate n Γ'.bit0 ++ [Γ'.bit1, Γ'.cons] := by
  have h1 : ∀ n : ℕ, ∃ p : PosNum, ((2 ^ n : ℕ) : Num) = .pos p ∧
      trPosNum p = List.replicate n Γ'.bit0 ++ [Γ'.bit1] := by
    intro n
    induction n with
    | zero => exact ⟨.one, by simp; rfl, rfl⟩
    | succ n ih =>
      obtain ⟨p, hp, h⟩ := ih
      refine ⟨.bit0 p, ?_, by rw [trPosNum, h, List.replicate_succ, List.cons_append]⟩
      rw [pow_succ, mul_two, Nat.cast_add, hp, Num.bit0_of_bit0]
      rfl
  obtain ⟨p, hp, h⟩ := h1 n
  rw [trList, trList, trNat, hp, trNum, h]
  simp

/-- There is a machine whose halting problem is undecidable. -/
theorem exists_undecidable : ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q)
    (m : Machine Q K' Γ'), ¬ ComputablePred fun n : ℕ ↦ m.Halts (input n) := by
  classical
  let g : ℕ →. ℕ := fun x ↦ (Nat.rfind fun n ↦ Part.some (decide (2 ^ n = x))) >>= fun n ↦
    (Denumerable.ofNat Nat.Partrec.Code n).eval 0
  have hpow : Primrec fun n : ℕ ↦ 2 ^ n :=
    (Primrec.nat_rec₁ (f := fun _ m ↦ 2 * m) 1
      (Primrec.nat_mul.comp (.const 2) .snd).to₂).of_eq fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg (2 * ·) ih).trans (by rw [pow_succ, mul_comm])
  have hg : Partrec g := by
    refine Partrec.bind (Partrec.rfind (p := fun x n ↦ Part.some (decide (2 ^ n = x))) ?_) ?_
    · exact ((Primrec.eq.comp (hpow.comp .snd) .fst).decide.to_comp).partrec
    · exact Nat.Partrec.Code.eval_part.comp ((Computable.ofNat _).comp .snd) (.const 0)
  have hg2 : ∀ n, g (2 ^ n) = (Denumerable.ofNat Nat.Partrec.Code n).eval 0 := by
    intro n
    have : (Nat.rfind fun n' ↦ Part.some (decide (2 ^ n' = 2 ^ n))) = Part.some n := by
      refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨by simp, fun {k} hk ↦ ?_⟩)
      simpa using hk.ne
    simp only [g, this]
    exact Part.bind_some _ _
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hg)
  have hA := (tr_supports c .halt)
  let m := ofTM2 tr K'.main (trNormal c .halt) none
  let P := states tr (codeSupp c .halt)
  have : Finite P := finite_states tr _
  refine ⟨P, Fintype.ofFinite _, inferInstance,
    m.restrict P (mem_states _ hA.1 _) (next_mem_states _ _ hA.2 _ _), fun h ↦ ?_⟩
  have key : ∀ n, m.Halts (input n) ↔ ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom := by
    intro n
    have h1 := hc ⟨[2 ^ n], rfl⟩
    have h2 : m.Halts (input n) ↔ (eval (TM2.step tr) (init c [2 ^ n])).Dom := by
      rw [init, trList_two_pow]
      exact halts_ofTM2 _ _ _ _ _
    rw [h2, PartrecToTM2.tr_eval, h1, ← hg2]
    exact Iff.rfl
  refine ComputablePred.halting_problem 0 ?_
  obtain ⟨_, h⟩ := h
  refine ⟨inferInstance, (h.comp (Computable.encode (α := Nat.Partrec.Code))).of_eq fun c ↦ ?_⟩
  rw [decide_eq_decide]
  exact (halts_restrict m P _ _ _).trans ((key _).trans (by rw [Denumerable.ofNat_encode]))

end Steering.Machine
