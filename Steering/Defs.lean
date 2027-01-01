module

public import Mathlib

/-!
# Steering a mean-based learner

The learner's state records the cumulative payoffs of its actions. During each step the
optimizer plays a fixed mixed action and chooses a learner action that is best at both
endpoints.

We ask how much the optimizer can earn starting at the origin, how accurately this value
can be computed, and what can be achieved with a bounded number of steps.
-/

@[expose] public section

noncomputable section

open scoped PNat NNReal

namespace Steering

/-! ## The game -/

/-- A payoff matrix with optimizer actions as rows and learner actions as columns. -/
abbrev Payoffs (R : Type) (m N : ℕ+) := Fin m → Fin N → R

/-- A game with `m` optimizer actions and `N` learner actions. -/
structure Game (m N : ℕ+) where
  uO : Payoffs ℝ m N
  uL : Payoffs ℝ m N

variable {m N : ℕ+}

/-- Regard two rational payoff matrices as a game with real payoffs. -/
def Game.ofRat (O L : Payoffs ℚ m N) : Game m N where
  uO := fun a j ↦ (O a j : ℝ)
  uL := fun a j ↦ (L a j : ℝ)

/-- A probability distribution on `m` actions. -/
abbrev Mixed (m : ℕ+) := Convexity.StdSimplex ℝ (Fin m)

/-- The expected payoffs against each learner action when the optimizer plays `α`. -/
def mixed (u : Payoffs ℝ m N) (α : Mixed m) : Fin N → ℝ :=
  fun j ↦ ∑ a, α.weights a * u a j

/-- The learner's cumulative payoffs, one for each of its actions. -/
abbrev State (N : ℕ+) := Fin N → ℝ

/-- The region `S_j` where action `j` has maximal cumulative payoff, ties included. -/
def S (j : Fin N) : Set (State N) :=
  {P | ∀ i, P i ≤ P j}

/-! ## Paths and payoffs -/

/-- A step from `P` to `Q`. The optimizer plays `α` for time `t` and chooses a
learner action `j` that is best at both endpoints. -/
structure Step (G : Game m N) (P Q : State N) where
  α : Mixed m
  t : ℝ
  nonneg : 0 ≤ t
  j : Fin N
  move : Q = P + t • mixed G.uL α
  start_mem : P ∈ S j
  end_mem : Q ∈ S j

/-- A finite path from `P` of total duration one, with a state at each endpoint. -/
structure Path (G : Game m N) (P : State N) where
  k : ℕ
  state : Fin (k + 1) → State N
  start : state 0 = P
  step : (i : Fin k) → Step G (state i.castSucc) (state i.succ)
  duration : (∑ i, (step i).t) = 1

/-- A strategy is a path starting at the origin. -/
abbrev Strategy (G : Game m N) := Path G 0

/-- The optimizer's average payoff along the path. -/
def Path.payoff {G : Game m N} {P : State N} (p : Path G P) : ℝ :=
  ∑ i, (p.step i).t * mixed G.uO (p.step i).α (p.step i).j

/-- The optimal value `U*`, taking the supremum over strategies of every finite length. -/
def Ustar (G : Game m N) : ℝ :=
  sSup (Set.range (fun p : Strategy G ↦ Path.payoff p))

/-- The Stackelberg value, maximizing over mixed actions and learner best responses, with ties
resolved in the optimizer's favour. -/
def V (G : Game m N) : ℝ :=
  sSup {v : ℝ | ∃ (α : Mixed m) (j : Fin N),
    mixed G.uL α ∈ S j ∧ v = mixed G.uO α j}

/-! ## Standing assumptions -/

/-- All finite nonnegative combinations of the learner's payoff vectors. -/
def learnerCone (uL : Payoffs ℝ m N) : Submodule ℝ≥0 (State N) :=
  Submodule.span ℝ≥0 (Set.range (mixed uL))

/-- The learner's payoff vectors generate every state up to a common additive constant. -/
def GeneratesModConstants (uL : Payoffs ℝ m N) : Prop :=
  ∀ P : State N, ∃ c : ℝ, (fun j ↦ P j + c) ∈ learnerCone uL

/-- The learner's payoff vectors generate the whole state space. -/
def GeneratesAll (uL : Payoffs ℝ m N) : Prop :=
  learnerCone uL = ⊤

/-- For each learner action `j`, no mixture of the other learner actions does at least
as well as `j` against every optimizer action. -/
def NoWeakDominance (uL : Payoffs ℝ m N) : Prop :=
  ∀ j : Fin N, ¬ ∃ β : Mixed N,
    β.weights j = 0 ∧ ∀ a, uL a j ≤ ∑ i, β.weights i * uL a i

end Steering
