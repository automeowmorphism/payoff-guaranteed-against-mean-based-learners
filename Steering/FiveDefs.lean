module

public import Steering.Defs

@[expose] public section

noncomputable section

open scoped PNat

namespace Steering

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

end Five

end Steering
