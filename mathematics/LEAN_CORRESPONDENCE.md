# Manuscript and Lean correspondence

The field is a Mathlib `RCLike` field specialized to `ℝ` or `ℂ`. The finite-dimensional model uses chronological lists, a unit probe and the self-adjoint identity in [Words.lean](../lean/Words.lean). The inner product is linear in the second argument, and a complex observation retains its full value.

| ID | Number and result | Lean file | Declaration in namespace `Genesis` |
|---|---|---|---|
| W | 2.1 Word and grade tests | [Words.lean](../lean/Words.lean) | `WordSystem.wordAndGradeTests` |
| O | 2.2 Omission and repeated values | [OmissionProjection.lean](../lean/OmissionProjection.lean) | `WordSystem.omissionAndRepeatedValues` |
| P | 3.1 Penultimate layer | [PenultimateLayer.lean](../lean/PenultimateLayer.lean) | `WordSystem.penultimateLayer` |
| DL | 4.1 Difference lower bound | [DifferenceLowerBound.lean](../lean/DifferenceLowerBound.lean) | `WordSystem.differenceLowerBound` |
| A | 4.2 Absolute terminal Gram | [AbsoluteGramMinimum.lean](../lean/AbsoluteGramMinimum.lean) | `prescribedAbsoluteGram` |
| D | 4.3 Prescribed differences | [PrescribedDifferences.lean](../lean/PrescribedDifferences.lean) | `prescribedDifferences` |
| H | 4.4 Positive-rank hierarchy | [RankHierarchy.lean](../lean/RankHierarchy.lean) | `positiveRankHierarchy` |
| Z | 5.1 Coincident terminals | [ZeroRankMinimum.lean](../lean/ZeroRankMinimum.lean) | `WordSystem.coincidentTerminalMinimum` |
| F | 6.1 Finite four-label witness | [AttainmentTerminal.lean](../lean/AttainmentTerminal.lean) | `FiniteAttainment.finiteFourLabelWitness` |

The Lean proof of P uses the generic rational Jacobian kernel. Norm descent and a rational derivative degree argument supply the needed characteristic-zero exact-log rigidity. The manuscript presents the geometric fiber argument. [Rational rank proof](../lean/PenultimateRationalRank.lean) · [Exact-log rigidity](../lean/ExactLogRigidity.lean)

The axiom reports for the nine declarations and their supporting lemmas are checked by [the build script](../scripts/build-lean.sh). The included [theorem inventory](theorem_inventory.json) records additional identifiers and dependencies.
