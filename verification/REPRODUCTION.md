# Reproducing the exact examples

Use CPython 3.13 and `python-flint==0.9.0`. The scripts use no random seeds and need no data files or internet access at runtime. Run from the manuscript package directory.

```sh
python -B reproduction/check_fixtures.py > reproduced-results.json
python -c "import json; from pathlib import Path; read=lambda name: json.loads(Path(name).read_text(encoding='utf-8')); assert read('reproduced-results.json') == read('reproduction/expected-results.json'); print('Exact results match')"
```

The JSON records the ranks, normalized terminal Grams, inventories and explicit amplitudes. Word labels are one-based and listed in chronological order, so the first label acts on the probe first. Complex amplitudes are stored as pairs of rational strings for the real and imaginary parts.

| Example | Reachable dimension | Two equal-inventory words | Exact amplitudes |
| --- | ---: | --- | --- |
| Four labels, terminal rank three | 17 | `23411432`, `13421432` | 2, 1 |
| Five labels, sinks `(0,0,0,1,1)` | 25 | `1235445321`, `2345145321` | 2, 1 |
| Five labels, sinks `(1,1,1,2,2)` | 32 | `2345115432`, `1235415432` | 2, 3 |
| Six labels, three pairs of equal terminals | 62 | `124563365421`, `234561365421` | 2, 1 |
| Five points with the same squared distances | 34 real, 33 and 32 complex | `1345225431`, `2345125431` | 2, 1 for each |
| Three points with the same squared distances | 8 real, 7 complex | `132231`, `231231` | 10, 1 for each |
| Three labels, uniform compression | 7 | `112233`, `123321` | 1, 0 |
| Three labels, signed compression | 7 | `112233`, `123321` | 1, 225/97 |
| Real two-label contrast | 2 | `121`, `112` | 1, 0 |
| Complex two-label contrast | 2 | `12`, `21` | `−i`, `i` |

The 25- and 32-dimensional tuples have identical based difference Grams and different absolute Grams. The 62-dimensional tuple has cumulative reachable ranks `1, 7, 22, 42, 56, 60, 62`. The additional two-coloop controls have dimensions 14, 17 and 17, with common squared norms 1, 1 and 0 respectively. In the signed example, the form is positive definite on the seven-dimensional proper-character space, and each operator has exceptional eigenvalue `−15/7`. The signed example has balanced contrast `−128/97`. The Pauli tuple first contrasts at two for full complex amplitudes and four for real parts.

## Operator coordinates

For the positive-rank fixtures, the first block consists of the retained sign points and the second consists of the ancillary coordinates. A sign point is retained if any coordinate with a nonzero sink has sign `−1`. The metric assigns weight `1/n` to each of the `n` retained points and unit weight to the ancillary coordinates. The probe has value one at each retained point and zero in the ancillary block. Generator `i` multiplies by the sign `x_i` on the first block. It also sends a point with `x_i = −1` into the sink `y_i` with coefficient `2^(1−m)` times the product of the other signs. The reverse block is its metric adjoint and the ancillary diagonal is zero. For the zero common-component fixture, the multiplier on the first block is `1 + x_i`. The JSON includes all sink coordinates.

## Scope of the checks

The script checks metric self-adjointness and exact rank and applies the reported contrast words directly to the probe. On the four-label rank-three example and on each two-coloop example it compares every scalar word through length eight, including all proper inventories. It also scans through length six on the two three-label compressions and both triangles. In the larger positive-rank fixtures it verifies the proper-character action and all terminal vectors using the finite transition identities, then obtains inventory agreement below `2m` by balanced splitting. The missing-corner checks realize dimensions 7, 15, 31, 63 and 127 by toggling an explicit orthonormal basis. A walk reaches the deleted corner only after visiting all labels, and a walk visiting it and returning to the empty corner has length at least `2m`. This proves the corresponding proper-word and early-reading agreement. The computations establish attainment on these inputs. The lower bounds are analytic.
