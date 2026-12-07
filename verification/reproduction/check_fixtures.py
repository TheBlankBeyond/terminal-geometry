"""Exact attainment checks for terminal geometry. All operators use rational coordinates."""

import json
from itertools import combinations, permutations, product

from flint import fmpq, fmpq_mat as Matrix, fmpq_poly

from punctured_cube import cols, fixture, real


def apply_word(operators, probe, word):
    state = probe
    for letter in word:
        state = operators[letter] * state
    return state


def complex_structure(vector):
    dimension = vector.nrows() // 2
    return Matrix([[-vector[k + dimension, 0]] for k in range(dimension)]
                  + [[vector[k, 0]] for k in range(dimension)])


def field_rank(vectors, complex_field=False):
    if complex_field:
        return cols(vectors + [complex_structure(vector) for vector in vectors]).rank() // 2
    return cols(vectors).rank()


def dot(left, metric, right, complex_field=False):
    real_part = (left.transpose() * metric * right)[0, 0]
    imaginary_part = ((complex_structure(left).transpose() * metric * right)[0, 0]
                      if complex_field else fmpq(0))
    return real_part, imaginary_part


def observed_witness(operators, metric, probe, words, complex_field=False):
    left, right = words
    assert sorted(left) == sorted(right)
    values = [dot(probe, metric, apply_word(operators, probe, word), complex_field)
              for word in words]
    assert values[0] != values[1]
    return {
        "words": [[letter + 1 for letter in word] for word in words],
        "amplitudes_real_imag": [[str(part) for part in number] for number in values],
    }


def word_scan(operators, metric, probe, horizon, complex_field=False):
    """Read every word to the horizon, using exact balanced Gram matrix products."""
    m = len(operators)
    words = [[()]]
    vectors = [[probe]]
    for _ in range((horizon + 1) // 2):
        words.append([word + (j,) for word in words[-1] for j in range(m)])
        vectors.append([operator * vector for vector in vectors[-1] for operator in operators])
    first_full = None
    first_real = None
    proper_matches = 0
    count = 0
    for length in range(horizon + 1):
        left_length = length // 2
        right_length = length - left_length
        right = metric * cols(vectors[right_length])
        readings = cols(vectors[left_length]).transpose() * right
        if complex_field:
            imaginary = cols([complex_structure(v) for v in vectors[left_length]]).transpose() * right
        values = {}
        for i, left_word in enumerate(words[left_length]):
            for j, right_word in enumerate(words[right_length]):
                word = right_word + left_word[::-1]
                inventory = tuple(sorted(word))
                reading = (readings[i, j], imaginary[i, j] if complex_field else fmpq(0))
                before = values.setdefault(inventory, reading)
                count += 1
                if len(set(inventory)) < m:
                    assert before == reading
                    proper_matches += 1
                if before != reading and first_full is None:
                    first_full = length
                if before[0] != reading[0] and first_real is None:
                    first_real = length
    return {"words": count, "proper_words": proper_matches,
            "first_full_contrast": first_full, "first_real_part_contrast": first_real}


def face_ranks(operators, metric, probe):
    """Check cyclic spans, and pair commutators on every maximal proper alphabet."""
    ranks = []
    for omitted in range(len(operators)):
        labels = [j for j in range(len(operators)) if j != omitted]
        basis = [probe]
        for vector in basis:
            for j in labels:
                candidate = operators[j] * vector
                if field_rank(basis + [candidate]) > len(basis):
                    basis.append(candidate)
        for i, j in combinations(labels, 2):
            commutator = operators[i] * operators[j] - operators[j] * operators[i]
            assert all(commutator * vector == Matrix(metric.nrows(), 1) for vector in basis)
        ranks.append(len(basis))
    return ranks


def positive(name, sinks, dimension, *, zero_product=False, complex_field=False, scan=False):
    m = len(sinks)
    row = fixture(name, sinks, zero_product)
    operators, metric, core, measured_dimension = fixture(name, sinks, zero_product, True)
    assert measured_dimension == row["dimension"] == dimension
    assert all(metric[k, k] > 0 for k in range(metric.nrows()))
    probe = Matrix([[int(k < core)] for k in range(metric.nrows())])
    assert dot(probe, metric, probe, complex_field) == (1, 0)
    full_words = [tuple(j for j in range(m) if j != i) + (i,) for i in range(m)]
    terminals = [apply_word(operators, probe, word) for word in full_words]
    field = [dot(left, metric, right, complex_field) for left in terminals for right in terminals]
    assert [str(part[0]) for part in field] == sum(row["terminal_real"], [])
    assert [str(part[1]) for part in field] == sum(row["terminal_imag"], [])
    row["field"] = "complex" if complex_field else "real"
    row["sink_coordinates_real_imag"] = sinks
    differences = [vector - terminals[-1] for vector in terminals[:-1]]
    assert field_rank(differences, complex_field) == row["rank"]
    row["based_difference_gram"] = [
        [[str(part) for part in dot(left, metric, right, complex_field)] for right in differences]
        for left in differences
    ]
    row["z"] = sum(all(field[i * m + j] == field[i * m + i] for j in range(m)) for i in range(m))
    assert dimension == 2 ** m - 2 ** row["z"] + row["rank"]
    row["coloops"] = []
    for removed in range(m):
        remaining = [terminal for index, terminal in enumerate(terminals) if index != removed]
        if field_rank([vector - remaining[-1] for vector in remaining], complex_field) < row["rank"]:
            row["coloops"].append(removed + 1)

    i, j = next((i, j) for i, j in permutations(range(m), 2) if field[i * m + i] != field[i * m + j])
    row["first_contrast_from_balanced_split"] = 2 * m
    row["witness"] = observed_witness(
        operators, metric, probe, [full_words[i] + full_words[i][::-1], full_words[j] + full_words[i][::-1]],
        complex_field,
    )
    if scan:
        row["direct_scan"] = word_scan(operators, metric, probe, 2 * m, complex_field)
        assert row["direct_scan"]["first_full_contrast"] == 2 * m
    return row


def char(point, mask):
    return (-1) ** ((point & mask).bit_count() % 2)


def compressed_zero(label, weights, expected_contrast, exceptional):
    """Compress coordinate multiplication in the proper-character basis."""
    m = 3
    size = 2 ** m
    full = size - 1
    assert sum(weights) == 1
    moments = [sum(p * char(x, mask) for x, p in enumerate(weights)) for mask in range(size)]
    metric = Matrix([[moments[a ^ b] for b in range(full)] for a in range(full)])
    for k in range(1, full + 1):
        leading_minor = Matrix([[metric[i, j] for j in range(k)] for i in range(k)])
        assert leading_minor.det() > 0
    terminal = metric.solve(Matrix([[moments[a ^ full]] for a in range(full)]))
    probe = Matrix([[int(k == 0)] for k in range(full)])
    operators = []
    spectra = []
    x = fmpq_poly([0, 1])
    for i in range(m):
        operator = Matrix(full, full)
        for k in range(full):
            toggled = k ^ (1 << i)
            if toggled == full:
                for j in range(full):
                    operator[j, k] = terminal[j, 0]
            else:
                operator[toggled, k] = 1
        assert operator.transpose() * metric == metric * operator
        spectrum = operator.charpoly()
        assert spectrum == (x - 1) ** 3 * (x + 1) ** 3 * (x - exceptional)
        spectra.append(str(spectrum))
        operators.append(operator)
    assert all(apply_word(operators, probe, word) == terminal for word in permutations(range(m)))
    proper_words = [tuple(i for i in range(m) if mask >> i & 1) for mask in range(full)]
    assert field_rank([apply_word(operators, probe, word) for word in proper_words]) == full
    grouped = tuple(i for label in range(m) for i in (label, label))
    ordered = tuple(range(m))
    witness = observed_witness(operators, metric, probe, [grouped, ordered + ordered[::-1]])
    contrast = fmpq(witness["amplitudes_real_imag"][0][0]) - fmpq(witness["amplitudes_real_imag"][1][0])
    assert contrast == expected_contrast == size * size / sum(1 / weight for weight in weights)
    direct = word_scan(operators, metric, probe, 2 * m)
    assert direct["first_full_contrast"] == 2 * m
    return {"name": label, "m": m, "dimension": full, "rank": 0, "contrast": str(contrast),
            "weights": list(map(str, weights)), "exceptional_eigenvalue": str(exceptional),
            "characteristic_polynomials": spectra, "proper_cyclic_ranks": face_ranks(operators, metric, probe),
            "direct_scan": direct, "witness": witness}


def uniform_zero(m):
    """The orthonormal proper characters form a cube with its full corner removed."""
    full = 2 ** m - 1

    def follow(word):
        state = 0
        for label in word:
            state ^= 1 << label
            if state == full:
                return None
        return state

    reach = {follow(tuple(i for i in range(m) if mask >> i & 1)) for mask in range(full)}
    assert reach == set(range(full))
    assert all(follow(word) is None for word in permutations(range(m)))
    grouped = tuple(i for label in range(m) for i in (label, label))
    full_word = tuple(range(m))
    assert follow(grouped) == 0 and follow(full_word + full_word[::-1]) is None
    return {"m": m, "dimension": full, "rank": 0, "first_contrast_from_walk": 2 * m,
            "witness": {"words": [[i + 1 for i in w] for w in (grouped, full_word + full_word[::-1])],
                        "amplitudes_real_imag": [["1", "0"], ["0", "0"]]}}


def field_boundaries():
    """Integer matrices for a real three-step contrast and the Pauli two-step contrast."""
    identity2 = Matrix([[1, 0], [0, 1]])
    flip = Matrix([[0, 1], [1, 0]])
    projection = Matrix([[0, 0], [0, 1]])
    real_probe = Matrix([[1], [0]])
    real_operators = [flip, projection]
    assert all(operator == operator.transpose() for operator in real_operators)
    assert field_rank([real_probe, flip * real_probe]) == 2
    real_scan = word_scan(real_operators, identity2, real_probe, 3)
    assert real_scan["first_full_contrast"] == 3
    real_witness = observed_witness(real_operators, identity2, real_probe, [(0, 1, 0), (0, 0, 1)])

    identity4 = Matrix([[int(i == j) for j in range(4)] for i in range(4)])
    # X, Y in the coordinate order (Re e1, Re e2, Im e1, Im e2).
    pauli = [Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]),
             Matrix([[0, 0, 0, 1], [0, 0, -1, 0], [0, -1, 0, 0], [1, 0, 0, 0]])]
    complex_probe = Matrix([[1], [0], [0], [0]])
    assert all(operator == operator.transpose() for operator in pauli)
    assert field_rank([complex_probe, pauli[0] * complex_probe], True) == 2
    pauli_scan = word_scan(pauli, identity4, complex_probe, 4, True)
    assert pauli_scan["first_full_contrast"] == 2 and pauli_scan["first_real_part_contrast"] == 4
    pauli_witness = observed_witness(pauli, identity4, complex_probe, [(0, 1), (1, 0)], True)
    return {"real_m2": {"scan": real_scan, "witness": real_witness},
            "complex_m2": {"scan": pauli_scan, "witness": pauli_witness}}


def main():
    tetrahedron = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0)]
    rank_three = positive("four labels, rank three", real(tetrahedron), 17, scan=True)
    untranslated = positive("untranslated line", real([(0,)] * 3 + [(1,)] * 2), 25)
    translated = positive("translated line", real([(1,)] * 3 + [(2,)] * 2), 32)
    assert untranslated["based_difference_gram"] == translated["based_difference_gram"]
    assert untranslated["terminal_real"] != translated["terminal_real"]
    balanced = positive("three equal-terminal pairs", real([(0, 0)] * 2 + [(1, 0)] * 2 + [(0, 1)] * 2), 62)
    assert balanced["profile"] == [1, 7, 22, 42, 56, 60, 62]
    simplex = []
    for paired in range(3):
        coordinates = [[(0, 0)] * (4 - paired) for _ in range(5)]
        for j in range(4):
            axis = j // 2 if j < 2 * paired else j - paired
            coordinates[j + 1][axis] = (0, 1) if j < 2 * paired and j % 2 else (1, 0)
        simplex.append(positive(f"five points, {paired} complex coordinate pairings", coordinates,
                                34 - paired, complex_field=bool(paired)))
    assert all(row["squared_distances"] == simplex[0]["squared_distances"] for row in simplex)
    assert [row["rank"] for row in simplex] == [4, 3, 2]
    triangle = positive("complex triangle", [[(0, 0)], [(3, 0)], [(1, 2)]], 7, complex_field=True, scan=True)
    assert triangle["rank"] == 1 and any(v != "0" for v in sum(triangle["terminal_imag"], []))
    real_triangle = positive("real triangle", real([(0, 0), (3, 0), (1, 2)]), 8, scan=True)
    assert real_triangle["squared_distances"] == triangle["squared_distances"]
    anchored = real([(0, 0), (0, 0), (1, 0), (0, 1)])
    moved = real([(1, 1), (1, 1), (2, 1), (1, 2)])
    coloops = [positive("two coloops, anchored", anchored, 14, scan=True),
               positive("two coloops, translated", moved, 17, scan=True),
               positive("two coloops, zero common component", moved, 17, zero_product=True, scan=True)]
    assert all(row["coloops"] == [3, 4] for row in coloops)
    uniform = compressed_zero("uniform compression", [fmpq(1, 8)] * 8, fmpq(1), fmpq(0))
    signed = compressed_zero("signed compression", [fmpq(-1, 97)] + [fmpq(14, 97)] * 7,
                             fmpq(-128, 97), fmpq(-15, 7))
    print(json.dumps({
        "positive_rank": [rank_three, untranslated, translated, balanced, *simplex, real_triangle, triangle],
        "two_coloops": coloops, "rank_zero_compressions": [uniform, signed],
        "rank_zero_toggles": [uniform_zero(m) for m in range(3, 8)], "field_boundaries": field_boundaries(),
    }, indent=2))


if __name__ == "__main__":
    main()
