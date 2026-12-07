#!/usr/bin/env bash
set -euo pipefail
root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
cd "$root/lean"
command -v lake >/dev/null || { echo "Lake unavailable; run scripts/setup-cloud.sh first." >&2; exit 1; }
audit_dir="$(mktemp -d)"
trap 'rm -rf -- "$audit_dir"' EXIT
for module in FiniteGrade TriangularCertificates Words FinitePenultimate FourLabel Omission OmissionProjection FullPasses AttainmentCarrier AttainmentTerminal ZeroRankBlocks ZeroRankMiddle ZeroRankLower ZeroRankAttainment ZeroRankMinimum ExactLogRigidity RationalTangent PenultimateRationalRank PolynomialWords PenultimateCoordinates OperatorCurvature PenultimateLayer DifferenceEarlyGrades DifferenceTests DifferenceLowerBound AbsoluteAttainment RankHierarchy TerminalGram AbsoluteUpper AbsoluteRows AbsoluteEarlyGrades AbsoluteSeveralColoops AbsoluteThreeLabels AbsoluteTwoColoops AbsoluteLowerBound AbsoluteGramMinimum PrescribedDifferences; do
  lake env lean "$module.lean" | tee "$audit_dir/$module.txt"
done
python3 "$root/scripts/check-axioms.py" "$audit_dir"

