module

public import Steering.Search

/-!
# Automation for searches

`srch` splits a property into parts for which a search is known.
-/

@[expose] public section

namespace Steering

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- The norm of the vector of the first `n` values of `f`. -/
def maxAbs (n : ℕ) (f : ℕ → ℚ) : ℚ := Nat.rec 0 (fun k b ↦ max b |f k|) n

theorem Cp.comp' {f : β → γ} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f (g a) := hf.comp hg

theorem Cp.maxAbs {n : α → ℕ} {f : α → ℕ → ℚ} (hn : Computable n)
    (hf : Computable fun p : α × ℕ ↦ f p.1 p.2) : Computable fun a ↦ maxAbs (n a) (f a) := by
  refine Cp.natRec (h := fun a k b ↦ Max.max b |f a k|) hn (.const 0) ?_
  have h : Computable fun p : α × ℕ × ℚ ↦ f p.1 p.2.1 :=
    hf.comp (f := fun p : α × ℕ ↦ f p.1 p.2) (g := fun p : α × ℕ × ℚ ↦ (p.1, p.2.1))
      (Cp.pair (Cp.fst Cp.id') (Cp.fst (Cp.snd Cp.id')))
  exact Cp.max (f := fun p : α × ℕ × ℚ ↦ p.2.2) (Computable.snd.comp .snd) (Cp.abs h)

theorem Cp.pred' {f : α → ℕ} (hf : Computable f) : Computable fun a ↦ f a - 1 :=
  Primrec.nat_sub.to_comp.comp hf (.const 1)

attribute [fun_prop] Computable
attribute [fun_prop] Cp.id' Computable.const Cp.comp' Cp.pair Cp.fst Cp.snd Cp.nadd Cp.nmul Cp.ndiv
  Cp.nmod Cp.npow Cp.natCast Cp.add Cp.mul Cp.neg Cp.sub Cp.max Cp.abs Cp.getD Cp.length Cp.maxAbs
  Cp.pred' Cp.sum

/-- A property with a computable test. -/
def Dcd (p : α → Prop) : Prop := ∃ f : α → Bool, Computable f ∧ ∀ a, p a ↔ f a = true

namespace Dcd

variable {p q : α → Prop}

theorem dec [DecidablePred p] (h : Computable fun a ↦ decide (p a)) : Dcd p :=
  ⟨_, h, fun a ↦ by simp⟩

theorem and (hp : Dcd p) (hq : Dcd q) : Dcd fun a ↦ p a ∧ q a :=
  let ⟨_, hf, h⟩ := hp
  let ⟨_, hg, h'⟩ := hq
  ⟨_, Primrec.and.to_comp.comp hf hg, fun a ↦ by simp [h, h']⟩

theorem or (hp : Dcd p) (hq : Dcd q) : Dcd fun a ↦ p a ∨ q a :=
  let ⟨_, hf, h⟩ := hp
  let ⟨_, hg, h'⟩ := hq
  ⟨_, Primrec.or.to_comp.comp hf hg, fun a ↦ by simp [h, h']⟩

theorem not (hp : Dcd p) : Dcd fun a ↦ ¬ p a :=
  let ⟨_, hf, h⟩ := hp
  ⟨_, Primrec.not.to_comp.comp hf, fun a ↦ by simp [h]⟩

theorem imp (hp : Dcd p) (hq : Dcd q) : Dcd fun a ↦ p a → q a :=
  let ⟨f, hf, h⟩ := hp.not.or hq
  ⟨f, hf, fun a ↦ imp_iff_not_or.trans (h a)⟩

theorem iff (hp : Dcd p) (hq : Dcd q) : Dcd fun a ↦ p a ↔ q a :=
  let ⟨f, hf, h⟩ := (hp.imp hq).and (hq.imp hp)
  ⟨f, hf, fun a ↦ iff_iff_implies_and_implies.trans (h a)⟩

theorem all {n : α → ℕ} {p : α → ℕ → Prop} (hn : Computable n)
    (h : Dcd fun q : α × ℕ ↦ p q.1 q.2) : Dcd fun a ↦ ∀ i < n a, p a i := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, Cp.all (g := fun a i ↦ f (a, i)) hn hf, fun a ↦ by simp [← h]⟩

theorem ex {n : α → ℕ} {p : α → ℕ → Prop} (hn : Computable n)
    (h : Dcd fun q : α × ℕ ↦ p q.1 q.2) : Dcd fun a ↦ ∃ i < n a, p a i := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, Cp.any (g := fun a i ↦ f (a, i)) hn hf, fun a ↦ by simp [← h]⟩

theorem neq {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Dcd fun a ↦ f a = g a :=
  dec (Primrec.eq.decide.to_comp.comp hf hg)

theorem nlt {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Dcd fun a ↦ f a < g a :=
  dec (Primrec.nat_lt.decide.to_comp.comp hf hg)

theorem qeq {f g : α → ℚ} (hf : Computable f) (hg : Computable g) : Dcd fun a ↦ f a = g a :=
  dec (Primrec.eq.decide.to_comp.comp hf hg)

theorem le {f g : α → ℚ} (hf : Computable f) (hg : Computable g) : Dcd fun a ↦ f a ≤ g a :=
  dec (RatEncoding.computable_le.comp hf hg)

theorem lt {f g : α → ℚ} (hf : Computable f) (hg : Computable g) : Dcd fun a ↦ f a < g a :=
  let ⟨f, h, h'⟩ := (le hg hf).not
  ⟨f, h, fun a ↦ not_le.symm.trans (h' a)⟩

theorem search (h : Dcd p) : Search p :=
  let ⟨f, hf, h⟩ := h
  ⟨fun a _ ↦ f a, hf.comp .fst, fun a ↦ by simp [h]⟩

end Dcd

theorem Search.imp {p q : α → Prop} (hp : Dcd p) (hq : Search q) : Search fun a ↦ p a → q a :=
  (hp.not.search.or hq).of_eq fun _ ↦ imp_iff_not_or.symm

/-- Prove that a property has a computable test. -/
macro "dcd" : tactic => `(tactic| repeat' (beta_reduce; first
  | with_reducible refine Dcd.and ?_ ?_
  | with_reducible refine Dcd.or ?_ ?_
  | with_reducible refine Dcd.all ?_ ?_
  | with_reducible refine Dcd.ex ?_ ?_
  | with_reducible refine Dcd.not ?_
  | with_reducible refine Dcd.iff ?_ ?_
  | with_reducible refine Dcd.imp ?_ ?_
  | with_reducible refine Dcd.neq ?_ ?_
  | with_reducible refine Dcd.nlt ?_ ?_
  | with_reducible refine Dcd.qeq ?_ ?_
  | with_reducible refine Dcd.le ?_ ?_
  | with_reducible refine Dcd.lt ?_ ?_
  | fun_prop))

/-- Prove that a search confirms a property. -/
macro "srch" : tactic => `(tactic| repeat' (beta_reduce; first
  | (refine Dcd.search ?_; dcd; done)
  | with_reducible refine Search.and ?_ ?_
  | with_reducible refine Search.or ?_ ?_
  | with_reducible refine Search.all ?_ ?_
  | with_reducible refine Search.ex ?_
  | (with_reducible refine Search.imp ?_ ?_; · dcd; done)
  | fun_prop))

/-- The same, with a property for which a search is known. -/
macro "srch" "using" t:term : tactic => `(tactic| repeat' (beta_reduce; first
  | (refine Dcd.search ?_; dcd; done)
  | (with_reducible refine Search.comp $t ?_; fun_prop; done)
  | with_reducible refine Search.and ?_ ?_
  | with_reducible refine Search.or ?_ ?_
  | with_reducible refine Search.all ?_ ?_
  | with_reducible refine Search.ex ?_
  | (with_reducible refine Search.imp ?_ ?_; · dcd; done)
  | fun_prop))

theorem norm_eq_nrm {n : ℕ} (f : ℕ → ℚ) : ‖fun k : Fin n ↦ (f k : ℝ)‖ = maxAbs n f := by
  have h : ∀ n, 0 ≤ maxAbs n f ∧ (∀ k < n, |f k| ≤ maxAbs n f) ∧
      (maxAbs n f = 0 ∨ ∃ k < n, maxAbs n f = |f k|) := by
    intro n
    induction n with
    | zero => simp [maxAbs]
    | succ n ih =>
      have e : maxAbs (n + 1) f = max (maxAbs n f) |f n| := rfl
      rw [e]
      refine ⟨ih.1.trans (le_max_left _ _), (Nat.forall_lt_succ_right).2
        ⟨fun k hk ↦ (ih.2.1 k hk).trans (le_max_left _ _), le_max_right _ _⟩, ?_⟩
      rcases max_choice (maxAbs n f) |f n| with h | h
      · rw [h]
        refine ih.2.2.imp_right ?_
        rintro ⟨k, hk, h'⟩
        exact ⟨k, by lia, h'⟩
      · exact .inr ⟨n, by lia, h⟩
  obtain ⟨h0, h1, h2⟩ := h n
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by exact_mod_cast h0)).2 fun k ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact_mod_cast h1 k k.2
  · rcases h2 with h2 | ⟨k, hk, h2⟩
    · rw [h2]
      simp
    · have := norm_le_pi_norm (fun k : Fin n ↦ (f k : ℝ)) ⟨k, hk⟩
      rw [Real.norm_eq_abs] at this
      rw [h2]
      exact_mod_cast this

end Steering
