# On the dependence of cancellative sparse domination of Haar shifts on the complexity, with linear weighted bounds and quantitative extrapolation

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/sparse_a2_extrapolation_and_haar_complexity.pdf` by Dmitry Serikov.

## Setting

The points are the words of length `n` over an alphabet with `b` letters, with the counting measure, and the cubes of
level `k` are the sets of words with a given beginning of length `k`. For `b = 2^d` these are the dyadic subcubes of a
cube in `ℝ^d` up to a finite generation. A Haar shift of complexity `(t, s)` is given by two arbitrary Haar systems
and coefficients `α`. The constants in the upper bounds are independent of `n`.

## Haar shifts

J. M. Conde Alonso, E. Lorist and G. Rey (arXiv:2603.08446) dominated the maximal truncations of a Haar shift by a sparse
sum of percentiles of cancellative maximal functions, and asked whether the exponential dependence of the constant on
`(t, s)` can be improved. The answer depends on the normalisation. In all cases the percentile parameter is
`r = 1/(4 b^(t+1))`.

* **Contractive shifts** (`contractive_domination`). If the shift has norm at most one on `L²`, the constant is
  `√8 + √(8 b^(s+1) (s+1))`, independent of `t`.
* **Normalised coefficients** (`cancellative_domination`). If `|α| ≤ √(|S||T|)/|R|`, the constant is
  `√8 + √(8b(s+1))`.
* **Necessity.** In the first case a constant at least `2^(s/2)/(s+2)` is needed, for arbitrary families of cubes on
  the binary tree of depth `s+1` (`normalisation_necessary`); in the second a constant at least `(3/16) η √r √s`, for `η`-sparse
  families on the binary tree of depth `2s` (`sqrt_necessary`); and always `r < b^(-t)`, by an example on the `b`-adic tree of depth
  `max(s,t)+1` (`percentile_necessary`). For deeper trees and `ℝ^d` a remark of the paper gives, for `η`-sparse families, the lower
  bound `2^(ds/2)/(s + 1/η + (1/d) log₂(1/r))` in the first case; this version is not formalised. The upper and lower bounds in the first case differ by a polynomial factor in `s`.
* **Domination by averages** (`size_domination`, `linear_domination`), with a constant linear in `s + t + 1`. This dependence was known (for the weak type `(1,1)` bound even with `t` alone: Hytönen; Hytönen–Pérez–Treil–Volberg).

J. Li (arXiv:2611.33783) proved a sparse form bound for dyadic shifts by mean oscillations, with a constant linear in the complexity.
This is a different bound: it is not pointwise, and its coefficients are not comparable with percentiles. The paper compares the
two, and also the related work of A. K. Lerner (arXiv:2605.25919) and F. Di Plinio (arXiv:2610.09771).

## Weighted estimates

These results are known; explicit constants and complete proofs are given.

* `dmax_Lp`, `dmax_weighted`: the weighted maximal operator on `L^p(σ)` with constant `p/(p-1)`, and Buckley's inequality.
* `sparse_A2`: `‖A_S f‖_{L²(w)} ≤ (4/η) [w]_{A₂} ‖f‖_{L²(w)}` for `η`-sparse families. The constant `4/η` is not claimed to be optimal.
* `rubio_spec`, `extrapolation`: the Rubio de Francia algorithm, and extrapolation from linear bounds on `L²(w)` to `L^p(w)`
  with the power `max 1 (1/(p-1))`.
* `sparse_Lp`, `shift_A2`, `shift_Lp`: the resulting bounds for sparse operators and Haar shifts.
* `sharp_example`, `exponent_optimal`: the power is optimal for every `1 < p < ∞`.

## Relation to earlier work

The linear `A₂` bound is due to Petermichl and Hytönen, with proofs through sparse operators by Lerner, Lacey and others; the quantitative
extrapolation theorem to Dragičević, Grafakos, Pereyra and Petermichl; the linear dependence of non-cancellative sparse
domination on the complexity to Conde-Alonso and Rey and to Culiuc, Di Plinio and Ou. Weighted bounds for dyadic shifts
linear in `[w]_{A₂}` are due to Lacey, Petermichl and Reguera (exponential in the complexity), Hytönen, Pérez, Treil and
Volberg (quadratic), and Treil (linear). References are given in the paper.
The public collection `google-deepmind/formal-papers` (tag `v4.36.0`) contains Lean proofs of related weighted bounds in `ℝ^d`
and doubling spaces, including `‖A_S h‖_{L²(w)} ≤ 8 M_s [w]_{A₂} ‖h‖_{L²(w)}` (`DyadicSparseA2`), the linear `A₂` bound assuming
weak type `(1,1)` (`SparseDominationA2`), and extrapolation (`Extrapolation`, `RubioDeFrancia`). No priority is claimed for
the weighted part of this repository.

## Scope

Every numbered theorem, proposition and lemma of the paper is formalised, on finite trees; no statement is assumed without proof.
The remarks of the paper, including the passage to `ℝ^d`, are not formalised.

The following are not treated:

* Haar shifts for balanced non-doubling measures. The question of the optimal dependence on the complexity asked by
  F. Gonçalves and E. Lorist (arXiv:2609.20531) concerns this case and is not answered here;
* mixed `A_p`–`A_∞` bounds;
* the optimal dependence of weighted bounds for Haar shifts on the complexity.

`contractive_domination` is stated for shifts with norm at most one on `L²`; by `shift_contraction` this covers normalised
coefficients. `extrapolation` takes a bound on `L²(w)` as input; `sparse_A2` supplies one. `stdHaar` and `maxShift` give
Haar systems and normalised shifts for every `b ≥ 2` and every complexity.

## Modules

| Module | Content |
|---|---|
| `Tree` | cubes, averages, the weak type estimate |
| `Sparse` | sparse families, the Carleson condition, the stopping recursion |
| `Haar` | Haar systems, Haar shifts, orthogonality, estimates for single scales |
| `Domination` | percentiles, sparse domination by percentiles and by averages |
| `Maximal` | weighted maximal operators, Buckley's inequality |
| `LinearA2` | the linear bound for sparse operators |
| `Extrapolation` | the Rubio de Francia algorithm, extrapolation |
| `Weighted` | weighted bounds for sparse operators and Haar shifts |
| `Sharpness` | the extremal example for the power |
| `LowerBounds` | the standard Haar system, necessity of the parameters |

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`python3 scripts/declaration_inventory.py` compares, by name, the declarations of the compiled environment (listed by
`scripts/EnvironmentInventory.lean`) with `AxiomAudit.lean` and with the names annotated in the paper.

`python3 scripts/verify_sparse_a2_haar_complexity.py` needs numpy. It tests the inequalities and the examples of the paper in
floating-point arithmetic and writes `scripts/sparse_a2_haar_complexity_verification.json`. It is not part of any proof.

## License

Apache-2.0.
