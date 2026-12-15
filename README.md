# Exact periods and preperiods for the subtraction games {a, a+p, 2p−a}

## Checking the proofs

This source package uses Lean 4.36.0 and its bundled libraries. There are no external packages, cached oleans or proof stubs. In this directory, run `bash verify.sh`. The script expects the toolchain under the standard elan toolchain directory. Alternatively set LEAN_BIN to the absolute path of the bin directory of an installed Lean 4.36.0. The script checks the version, builds WS2Full, prints the dependencies of twelve declarations and writes audit.txt.

For a second pass through the Lean kernel after building, use the same toolchain. With LEAN_BIN set as above, the following replays each local module against its imports.

```sh
export PATH="$LEAN_BIN:$PATH"
export LEAN_PATH="$PWD/.lake/build/lib/lean"
export LEAN_NUM_THREADS=3
"$LEAN_BIN/leanchecker" -v WS2Full
```

The replay uses the Lean kernel. It is an additional check with the same implementation.

## Reading the statement

The entry point is `WS2Full/Paper.lean`. It defines the proposition `WS2Full.Paper.PaperResults` and proves it as `WS2Full.Paper.ws2_paper`. The main statements are explicit propositions so that the audit does not rely on names alone. The theorem has no hypotheses. Hypotheses on games, sequences and words are inside the individual propositions.

| Manuscript | Lean statement or proof | Interpretation |
|---|---|---|
| Theorem 1.1 | Main11, Distance11 | The least preperiod minimizes over all eventual periods. Distance11 includes existence and minimality among all integer even multiples, and both bounds on h. |
| Corollary 1.2 | Choice12, ws2_choice | Both filtered gcd identities, positive least onset, the period iff and uniqueness for each fixed even p. Choice.lean also proves the example family. |
| Theorem 2.2 | Capture22 | A list represents the finite moves. Mp and Mm are upper bounds on the two classes. Pick the maxima, with zero for an absent class. |
| Corollary 2.4 | Parity24 | The exceptional set is Danger in Hand/ParityBase.lean. The bundled claims include the seed, guard, parity, marker and both onset conclusions. |
| Theorem 4.1 | Coordinates41, Recurrence41, Prefix41 | k is κ, neg selects the minus sign. The coordinate witness covers all 0 < d < a. Both the cell recurrence and the prefix equality are included. |
| Corollary 5.3 | Zero53 | Losing positions and both pure cases. |
| Corollary 5.4 | SlicesAll, ws2_edge_limit | Both signs, all a ≥ 2. The limit paths use a = n+2. |
| Corollary 5.5 | Limits55, ws2_limits, Estimate | Sharp strict bound, optimality, every possible limit and the exact criterion along each path. |
| Corollary 5.6 | WardCaseIIStatement | Ward's gcd identity for the non-additive members of this family. |

## Limits

PaperDefs.lean defines onset by the two pure cases and the formula uN otherwise. Asymptotic.lean proves it is the least preperiod of the actual mex sequence. The value ratio is computed in Rat. A real limit is given by any rational Cauchy representative L. Near x L says that their termwise difference tends to zero, with all strictly positive rational tolerances. It identifies equivalent representatives. This is the Cauchy presentation of real limits, without a rationality restriction on L.

Bounds.lean proves the integer estimate |25dN − 8c²| ≤ 500dc for every positive d. The comparison value is zero at d=0 and 8/(25d) otherwise. Limits.lean shows that each positive value is isolated and supplies the Cauchy argument. Spectrum.lean proves the two-way characterization for arbitrary paths with c tending to infinity. The boolean flag in Attained selects either the unrestricted family or the coprime, positive-onset subfamily. The latter restriction holds at every index. Examples.lean supplies witnesses with arbitrarily large c. Slices.lean proves optimality for every smaller rational bound and arbitrary lower cutoff on c.

## Scope

The bundle covers the mathematical conclusions labeled Theorem and Corollary. Formal arguments can differ from the printed proofs. It does not certify all intermediate claims separately. In particular the unrestricted residual interval calculation, the converse in Proposition 3.4 and the direct overlap calculation in Proposition 5.7 remain outside this bundle. Older source comments refer to historical numbering and statement files. Those files are not imported. The mapping above uses IJGT v0.14.


## Palomar statement and solution

Run `lake build WS2Full Solution Challenge` with Lean 4.36.0. The independent
[Challenge](Challenge.lean) has intentional statement stubs. The proved
[Solution](Solution.lean) and WS2Full development are independent of it.
[Comparator configuration](comparator.json) selects eight declarations for
the main classification, the distance identity, the period choice, losing
positions, the distance-one slices, the preperiod limits and Ward's identity.
