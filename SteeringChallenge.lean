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

/-! ## Computability

`Partrec f` means that some algorithm computes `f` and may fail to halt on some inputs. Then
`y ∈ f x` says that it halts on `x` with output `y`, so `y ∉ f x` also holds if it does not halt.
`decide P` is the truth value of `P`, and using it does not assert that `P` can be computed. -/

/-- The entries of a rational payoff matrix in row-major order. -/
def entries (u : Payoffs ℚ m N) : List ℚ :=
  (List.ofFn fun a : Fin m ↦ List.ofFn (u a)).flatten

/-- One algorithm approximates `U*` within `1 / (n + 1)` for rational games of all sizes.
It is only promised to halt on games where the learner's payoff vectors generate every
state up to a constant. -/
theorem uniform_approximation :
    ∃ f : (ℕ × ℕ × List ℚ × List ℚ × ℕ) → Part ℚ,
      Partrec f ∧
      ∀ (m N : ℕ+) (O L : Payoffs ℚ m N) (n : ℕ),
        let G := Game.ofRat O L
        GeneratesModConstants G.uL →
          ∃ q ∈ f ((m : ℕ), (N : ℕ), entries O, entries L, n),
            |(q : ℝ) - Ustar G| ≤ 1 / ((n : ℝ) + 1) := by
  sorry

/-- For some fixed action counts and optimizer payoffs, no algorithm decides from the learner's
payoffs whether `U* > 0` or whether `U* > V`. For every algorithm there is a learner matrix
satisfying both standing assumptions with `V = 0` on which it fails to halt or answers both
questions incorrectly. All payoffs have absolute value at most one. -/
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
  sorry

/-! ## A game with five learner actions -/

namespace Five

/-- The gap vectors `d = -uL`, with coordinates in the order `x, w, y, z₁, z₂`.
The first three rows are `I, A, B`, followed by the five pairs `eᵢ, -eᵢ`. -/
def gaps : Payoffs ℚ 13 5 :=
  let e (i j : Fin 5) : ℚ := if i = j then 1 else 0
  ![![1, 0, 0, 0, 0],
    ![-1, (1 / 2 : ℚ), 1, 0, 0],
    ![(1 / 2 : ℚ), -1, 1, 0, 0],
    e 0, -(e 0),
    e 1, -(e 1),
    e 2, -(e 2),
    e 3, -(e 3),
    e 4, -(e 4)]

/-- The designated rewards of `I, A, B` are `0, 1, 1` in regions `3, 4, 5`
respectively, counting from one. Every undesignated reward is `-10`. -/
def rewards : Payoffs ℚ 13 5 :=
  fun a j ↦
    if a = 0 ∧ j = 2 then 0
    else if (a = 1 ∧ j = 3) ∨ (a = 2 ∧ j = 4) then 1
    else -10

/-- The game with thirteen optimizer actions and five learner actions. -/
def game : Game 13 5 :=
  Game.ofRat rewards (-gaps)

/-- The optimal value is `2/3`. Paths with at most `K` steps earn at most `b < 2/3`, both
from the origin and from `P` to `r • P` with `r ≥ 1`, even when regions may be revisited.
Some strategy with `K` steps earns exactly `b`. -/
theorem value_and_path_bound :
    GeneratesAll game.uL ∧
    NoWeakDominance game.uL ∧
    Ustar game = 2 / 3 ∧
    ∀ K : ℕ, 1 ≤ K →
      let c : ℝ := (2 : ℝ) ^ (1 - (K : ℤ))
      let b : ℝ := (2 - 2 * c) / (3 - 2 * c)
      b < 2 / 3 ∧
      (∀ (P : State 5) (p : Path game P), p.k ≤ K →
        (P = 0 ∨ ∃ r : ℝ, 1 ≤ r ∧ p.state (Fin.last p.k) = r • P) →
        p.payoff ≤ b) ∧
      ∃ p : Strategy game, p.k = K ∧ p.payoff = b := by
  sorry

end Five

end Steering
