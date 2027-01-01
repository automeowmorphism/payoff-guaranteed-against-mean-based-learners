module

public import Steering.Approximation
public import Steering.NoDecision
public import Steering.Five

/-!
# Steering a mean-based learner

The solution to `SteeringChallenge`.
-/

@[expose] public section

noncomputable section

open scoped PNat

namespace Steering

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
          decide (Ustar G > V G) ∉ D L :=
  Machine.no_decision

end Steering
