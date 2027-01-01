# Approximating the payoff guaranteed against mean-based learners

[Paper](paper.pdf) · [Lean statements](SteeringChallenge.lean) · [Lean proof](Steering)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** ([Yuan Deng, Jon Schneider and Balasubramanian Sivan, 2019](https://arxiv.org/abs/1909.13861), Section 4): a player repeats a game against a learner that mostly plays the actions that have done best so far. By planning ahead, the player can steer the learner and may earn more than with any fixed mixed action. Under the authors' assumptions, the supremum of the expected payoffs per round that a plan fixed in advance can guarantee in the long run against all such learners is the value U* of a control problem. Can it be computed?

**Answer:** U* can be approximated to any accuracy, by one algorithm for all rational games in which the learner's payoffs generate every state up to a constant. But no algorithm can always decide whether U* is positive, or whether steering earns more than the best fixed mixed action.

## Details

- **Undecidable part:** this holds already for some fixed numbers of actions and fixed payoffs of the player, when only the learner's payoffs vary. These games are artificial.
- **Number of steps:** in one game with five learner actions, U* = 2/3, but no bounded number of steps reaches it. As we read it, this does not agree with Conjecture 11 of the authors, but we may have misread it. Their theorems are not affected.
- **What it does not say:** we give no estimate of the running time. Our results do not answer the same question for contracts ([Guruganesh et al., 2024](https://arxiv.org/abs/2401.16198)).
- **Known before:** the control problem and its connection with learners are due to Deng, Schneider and Sivan. Asarin, Maler and Pnueli proved a related undecidability result in 1995. We found no earlier answer, but could not search everywhere. A [record by Yuanhongde Wang](https://doi.org/10.5281/zenodo.25745211), found after our proof was finished, describes a different example, for paths through distinct regions.
- **In Lean:** all three main theorems, with nothing assumed beyond Lean's standard axioms. The theorem that connects U* with learners is cited, not formalized.
- **Written by:** GPT-6.3 Astra and Claude Opus 5.6. The paper says what each contributed. Not peer reviewed.

## Checking the Lean proof

[`SteeringChallenge.lean`](SteeringChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
