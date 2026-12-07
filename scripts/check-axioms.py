"""Check baseline axiom parity and require standard axioms for the new proofs."""
import re
import sys
from pathlib import Path

def declarations(text):
    results = {}
    diagnostic = re.search(r"^.*(?:\b(?:warning|error):|sorryAx).*$", text, re.M | re.I)
    if diagnostic:
        raise ValueError(f"Unexpected compiler diagnostic: {diagnostic[0]}")
    pattern = r"^'(Genesis(?:\.\w+)+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$"
    for name, axioms in re.findall(pattern, text, re.M | re.S):
        if name in results:
            raise ValueError(f"Duplicate declaration: {name}")
        results[name] = {item.strip() for item in axioms.split(",")} if axioms else set()
    return results

root = Path(__file__).resolve().parents[1]
logs = Path(sys.argv[1])
allow = {"propext", "Classical.choice", "Quot.sound"}
count = 0
for name, prior in [("FiniteGrade", "lean-run.txt"), ("TriangularCertificates", "lean-mathlib-run.txt")]:
    expected = declarations((root / "lean" / prior).read_text(encoding="utf-8-sig"))
    actual = declarations((logs / (name + ".txt")).read_text(encoding="utf-8-sig"))
    if actual != expected or any(not axioms <= allow for axioms in actual.values()):
        raise SystemExit(f"Axiom audit mismatch for {name}: {actual}")
    count += len(actual)
if count != 9:
    raise SystemExit(f"Expected nine baseline declarations, got {count}")
proof_modules = {
    "Words": (
        "WordSystem.wordToGram",
        "WordSystem.normSquareSwap",
        "WordSystem.proper_vector_eq_through",
        "WordSystem.wordAndGradeTests",
    ),
    "FinitePenultimate": (
        "finiteWitness_penultimate_line_core",
        "finiteWitness_penultimate_finrank",
    ),
    "FourLabel": (
        "WordSystem.linearIndependent_of_positiveDifferenceGram",
        "WordSystem.fourLabelGradeTests",
        "WordSystem.fourLabelEarlyFinrank",
        "WordSystem.fourLabelTopFinrank",
        "WordSystem.fourLabelPenultimateFinrank",
        "WordSystem.finiteFourLabelLowerBound",
    ),
    "Omission": (
        "WordSystem.omission_orthogonality",
        "WordSystem.repeatedDifferences_orthogonal",
        "WordSystem.twoOmissions_orthogonal",
        "WordSystem.coloop_value_singleton",
        "WordSystem.affineIndependent_of_all_coloops",
    ),
    "OmissionProjection": (
        "WordSystem.terminalProjection_mem_omissionLine",
        "WordSystem.terminalProjection_eq_zero_of_twoOmissions",
        "WordSystem.coloop_omissionLine_finrank",
        "WordSystem.omissionAndRepeatedValues",
    ),
    "FullPasses": (
        "WordSystem.vector_eq_through_full_of_coincident",
    ),
    "AttainmentCarrier": (
        "FiniteAttainment.finrank_space",
        "FiniteAttainment.system",
        "FiniteAttainment.operator_core",
        "FiniteAttainment.operator_ancillary",
    ),
    "AttainmentTerminal": (
        "FiniteAttainment.finiteFourLabelAttainment",
        "FiniteAttainment.finiteFourLabelWitness",
    ),
    "ZeroRankBlocks": (
        "WordSystem.eq_of_contextual_adjacent_swaps",
        "WordSystem.star_observation_eq_reverse",
        "WordSystem.observation_swap_blocks",
        "WordSystem.observation_blockWord_perm",
        "WordSystem.star_observation_blockWord",
        "WordSystem.inner_exterior_normal_form",
        "WordSystem.inner_exterior_swap_endpoints",
    ),
    "ZeroRankMiddle": (
        "WordSystem.exists_nonzero_middle_pairing",
        "WordSystem.commutator_pairing_mixed",
        "WordSystem.balancedDefect_nonzero",
    ),
    "ZeroRankLower": (
        "WordSystem.properSquarefreeVectorsIndependent",
        "WordSystem.reachableDimension_ge_of_properSquarefreeTests",
        "WordSystem.coincidentTerminalLowerBound",
    ),
    "ZeroRankAttainment": (
        "ZeroRankAttainment.finrank_space",
        "ZeroRankAttainment.system",
        "ZeroRankAttainment.vector_proper",
        "ZeroRankAttainment.terminalRank_eq_zero",
        "ZeroRankAttainment.reachableDimension_eq",
        "ZeroRankAttainment.agreeOnProper",
        "ZeroRankAttainment.agreeThrough",
        "ZeroRankAttainment.attainment",
    ),
    "ZeroRankMinimum": (
        "WordSystem.coincidentTerminalMinimum",
    ),
    "ExactLogRigidity": (
        "not_exactLog_of_rationalCoordinate",
        "isAlgebraic_of_exactLog",
        "derivation_eq_zero_of_isAlgebraic",
    ),
    "RationalTangent": (
        "intermediateDerivation_polynomial_eq_sum_pderiv",
        "adjoin_rational_variables_eq_top",
        "exists_finset_adjoin_rational_eq_top",
        "mvPolynomial_mkDerivation_eq_sum_pderiv",
        "exists_derivation_of_rational_jacobian_kernel",
    ),
    "PenultimateRationalRank": (
        "scalarComponent_vanishes_on_tangent",
        "penultimate_rank_of_rational_curvature",
        "alternating_on_rational_jacobian_kernel",
    ),
    "PolynomialWords": (
        "coeff_pderiv_shift",
        "coeff_polynomialFromDegree",
        "pderiv_prod_X_erase",
    ),
    "PenultimateCoordinates": (
        "WordSystem.alphaPolynomial_eq_sum",
    ),
    "OperatorCurvature": (
        "WordSystem.operator_curvature",
        "WordSystem.pderiv_penultimatePrimitive",
    ),
    "PenultimateLayer": (
        "exists_zero_sum_coordinates_of_mem_differenceSpan",
        "weightedLog_surjective_on_logSum_ker_of_basis",
        "WordSystem.terminalCoord_exists_zero_sum_basis",
        "WordSystem.terminalCoord_weightedLog_surjective_on_logSum_ker",
        "WordSystem.penultimateLayer",
    ),
    "DifferenceEarlyGrades": (
        "DifferenceEarlyGrades.card_inventories",
        "DifferenceEarlyGrades.earlyFinrank_ge_grouped",
        "DifferenceEarlyGrades.earlyFinrank_ge",
        "DifferenceEarlyGrades.earlyFinrank_ge_tests_add_repeats",
        "DifferenceEarlyGrades.earlyFinrank_ge_add_repeats",
    ),
    "DifferenceTests": (
        "WordSystem.difference_early_tests",
        "WordSystem.penultimateDimension_ge_of_offDiagonal_zero",
        "WordSystem.offDiagonal_zero_of_rank_one_distinct",
    ),
    "DifferenceLowerBound": (
        "WordSystem.exists_repeated_word_outside_filtration_of_offDiagonal",
        "WordSystem.differenceLowerBound",
    ),
    "AbsoluteAttainment": (
        "AbsoluteAttainment.CubeData.system",
        "AbsoluteAttainment.CubeData.operator_classicalVector",
        "AbsoluteAttainment.CubeData.agreeOnProper",
        "AbsoluteAttainment.CubeData.agreeThrough",
        "AbsoluteAttainment.CubeData.terminal_join",
        "AbsoluteAttainment.CubeData.absoluteGram",
        "AbsoluteAttainment.CubeData.firstContrast",
        "AbsoluteAttainment.CubeData.finrank_space",
        "AbsoluteAttainment.CubeData.reachableDimension_eq",
    ),
    "RankHierarchy": (
        "WordSystem.rankHierarchyLowerBound",
        "WordSystem.rankHierarchy_optimizer_partition",
        "WordSystem.terminalRank_le_card_sub_one",
        "AbsoluteAttainment.rankHierarchyAttainment",
        "positiveRankHierarchy",
    ),
    "TerminalGram": (
        "rank_gramOf",
        "rank_basedGram",
        "exists_vectors_of_posSemidef",
        "gramOf_projection",
    ),
    "AbsoluteUpper": (
        "exists_absolute_realization",
    ),
    "AbsoluteRows": (
        "WordSystem.oppositeFaceTargets_card",
        "WordSystem.active_outside_of_mem_oppositeFaceTargets",
        "WordSystem.oppositeFaceRow_diag",
        "WordSystem.oppositeFaceRow_kills_lower",
        "WordSystem.oppositeFaceRow_nonzero_off",
    ),
    "AbsoluteEarlyGrades": (
        "WordSystem.oppositeFaceRow_kills_two_missing_coloops",
        "WordSystem.earlierOppositeFaceTargets_card",
        "WordSystem.absolute_early_lower_bound",
        "WordSystem.coloop_mem_early_target_without_exteriorPair",
        "WordSystem.exists_early_oppositeFace_row",
        "WordSystem.earlierOppositeFaceTargets_card_le_filtration",
        "WordSystem.absolute_early_lower_bound_add_with_rows",
        "WordSystem.absolute_early_lower_bound_add_repeated_omissions",
    ),
    "AbsoluteSeveralColoops": (
        "WordSystem.absolute_lower_bound_of_several_coloops_with_noncoloop",
        "WordSystem.absoluteActiveLabels_card_le_penultimate_of_offDiagonal_zero",
        "WordSystem.coloop_of_projected_facet_offDiagonal_ne_zero",
        "WordSystem.exists_repeated_prefixes_omitting_two_coloops",
    ),
    "AbsoluteThreeLabels": (
        "absoluteThreeLabel_grade_finrank",
        "WordSystem.absoluteThreeLabel_penultimate_ge",
        "WordSystem.absolute_lower_bound_three_labels_all_active",
    ),
    "AbsoluteTwoColoops": (
        "WordSystem.absolute_lower_bound_of_two_coloops_at_least_four",
        "WordSystem.absolute_lower_bound_of_atMostOne_coloop",
    ),
    "AbsoluteLowerBound": (
        "WordSystem.terminal_injective_of_two_coloops_three_labels",
        "WordSystem.absolute_lower_bound_of_two_coloops_three_labels",
        "WordSystem.terminalRank_ge_of_all_coloops",
        "WordSystem.absolute_lower_bound_of_all_coloops_inactive",
        "WordSystem.absolute_lower_bound_of_all_coloops_at_least_four",
        "WordSystem.absoluteLowerBound",
    ),
    "AbsoluteGramMinimum": (
        "WordSystem.absoluteGramLowerBound",
        "absoluteGramAttainment",
        "prescribedAbsoluteGram",
    ),
    "PrescribedDifferences": (
        "rank_relativeGram",
        "WordSystem.prescribedDifferences_lowerBound",
        "prescribedDifferences_attainment",
        "prescribedDifferences",
    ),
}
for module, names in proof_modules.items():
    actual = declarations((logs / (module + ".txt")).read_text(encoding="utf-8-sig"))
    expected_names = {f"Genesis.{name}" for name in names}
    if set(actual) != expected_names or any(not axioms <= allow for axioms in actual.values()):
        raise SystemExit(f"Axiom audit mismatch for {module}: {actual}")
print(f"PASS: {count} baseline and {sum(map(len, proof_modules.values()))} new declarations with standard axioms.")

