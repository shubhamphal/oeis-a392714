# Exact p-adic Valuation, Leading Residue, and Quotient-Polynomial Factorization for OEIS A392714

[![CI](../../actions/workflows/ci.yml/badge.svg)](../../actions/workflows/ci.yml)

**Authors:** Shubham Milind Phal and Gemini (Google DeepMind)

This repository contains a self-contained Lean 4 and Mathlib formalization
(`OeisA392714.lean`, 5,382 lines) and companion 20-page AMS LaTeX paper
(`paper/oeis_a392714.tex`, `paper/oeis_a392714.pdf`) proving the open `p`-adic
valuation conjecture on [OEIS A392714](https://oeis.org/A392714) (Kian Shah,
July 5, 2026; Kian C. Shah and Arthemy V. Kiselev, `arXiv:2605.11137` and
`arXiv:2610.08636`), together with the exact leading `p`-adic residue of
`a(p) / p^(p - 1)`, a multivariate quotient-polynomial factorization over the
symmetric group `S_{2n - 1}`, quotient-fiber localization on late-growing
permutations, and a self-contained smooth alternating differential-operator
characterization and balanced-interval factorization for all `n >= 1`.

## Mathematical summary

For each integer `n >= 1` and smooth functions `w_0, ..., w_{2n - 1}, f` on
`R`, the alternating sum of the `(2n)!` compositions of the weighted `n`-th
order differential operators `w_i D^n` (`D = d/dx`, with `w_{sigma(0)} D^n`
acting outermost) satisfies

```text
sum_{sigma in S_{2n}} sgn(sigma) (w_{sigma(0)} D^n o ... o w_{sigma(2n-1)} D^n)(f)
  = a(n) * Wr(w_0, ..., w_{2n-1}) * D^n f,
```

for a unique positive integer `a(n)` (`1, 2, 90, 586656, 1915103977500,
7886133184567796056800, ...`; originally studied algebraically by Askar
Dzhumadil'daev in 2014 and studied by Arthemy V. Kiselev and by Kian C. Shah
and Arthemy V. Kiselev). Writing `G(m) = prod_{k=0}^{m-1} k!` for the Barnes
superfactorial and `Phi_n` for the late-growing permutations in `S_{2n}`
(`sigma(0) = 0` and `E_k(sigma) = sum_{j=0}^{k-1} sigma(2n - 1 - j) - (k - 1)n >= n`
for `1 <= k <= 2n - 1`, counted by R. H. Hardin's OEIS A147681), monomial
evaluation gives `a(n) G(2n) = sum_{sigma in Phi_n} sgn(sigma) prod_{k=1}^{2n-1}
E_k(sigma)! / (E_k(sigma) - n)!`. Kian C. Shah and Arthemy V. Kiselev proved
`p^(p - 1) | a(p)` for every prime `p` and conjectured `v_p(a(p)) = p - 1`.

The main results formalized in `OeisA392714.lean` are:

1. **Exact `p`-adic valuation and leading residue (Theorem 1.2).** For every
   prime `p`, `p^(p - 1) | a(p)`, `not (p^p | a(p))`,
   `(a(p) / p^(p - 1)) * G(p)^2 == 1 (mod p)`, and `v_p(a(p)) = p - 1`.
2. **Master quotient-polynomial factorization (Theorem 1.3).** For every
   integer `n >= 1` and `S_k(tau) = sum_{j=1}^k tau(j)` over permutations `tau`
   of `{1, ..., 2n - 1}`,
   `sum_{tau in S_{2n-1}} sgn(tau) prod_{k=1}^{2n-2} X_k^(floor(S_k(tau)/n))
   = prod_{k=1}^{2n-2} (X_k^k - X_k^(k-1))`, proved by discrete Fourier floor
   filtering over complex `n`-th roots of unity, adjacent Vandermonde
   cancellation, multiplicative degree pinching, non-adjacent block-tiling
   classification, and partial-fraction telescoping.
3. **Quotient-fiber localization on `Phi_n` (Theorem 1.4).** Every non-unit
   excess-quotient fiber on `Phi_n` has signed sum `0`, the unit fiber has
   signed sum `(-1)^(n - 1)`,
   `sum_{sigma in Phi_n} sgn(sigma) prod_{k=1}^{2n-1} g_k(floor(E_k(sigma)/n))
   = (-1)^(n - 1) prod_{k=1}^{2n-1} g_k(1)` over any commutative ring `R`, and
   `sum_{sigma in Phi_n} sgn(sigma) prod_{k=1}^{2n-1} floor(E_k(sigma)/n)
   = (-1)^(n - 1)` (recovering at `g_k = 1` the signed parity difference
   `|Phi_n^+| - |Phi_n^-| = (-1)^(n - 1)` proved by Kian C. Shah and Arthemy V.
   Kiselev in `arXiv:2610.35779`).
4. **Smooth operator identity, positive-root factorization, and unit congruence
   for `D(p)` (Theorem 1.5).** For all `n >= 1`, `a(n)` is the unique positive
   integer satisfying the universal smooth Wronskian identity, obeys the
   exponential Vandermonde identity, and factors as
   `a(n) G(2n) = (n!)^(2n - 1) D(n)` where `D(n) >= 1` is the uniform degree-`n`
   coefficient of `prod_{0 <= i <= j < 2n-1} (u_i + ... + u_j)`, with
   `D(p) == 1 (mod p)` for every prime `p`, and certified initial values
   `a(1) = 1`, `a(2) = 2`, `a(3) = 90`, `D(1) = 1`, `D(2) = 3`, `D(3) = 400`.

## Formalization inventory

`OeisA392714.lean` uses 6 pairwise independent Mathlib imports
(`Mathlib.Algebra.MvPolynomial.Funext`,
`Mathlib.Analysis.SpecialFunctions.ExpDeriv`,
`Mathlib.LinearAlgebra.Vandermonde`,
`Mathlib.NumberTheory.Padics.PadicVal.Basic`,
`Mathlib.NumberTheory.Wilson`, and
`Mathlib.RingTheory.RootsOfUnity.Complex`) and contains 15 tactic-free public
definitions, 20 exported theorems, and 68 private helper declarations in the
namespace `OeisA392714`, with zero `sorry`, zero `decide` or `native_decide`,
zero heartbeat overrides, and only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`.

### Public definitions

| Declaration | Source | Description |
| :--- | :--- | :--- |
| `weightedDerivComp` | [`OeisA392714.lean#L55`](OeisA392714.lean#L55) | Iterated composition of weighted `n`-th order differential operators |
| `alternatingDiffOp` | [`OeisA392714.lean#L61`](OeisA392714.lean#L61) | Alternating sum over `S_{2n}` of `2n`-fold operator compositions |
| `wronskian` | [`OeisA392714.lean#L67`](OeisA392714.lean#L67) | Wronskian determinant `det (D^i w_j(x))_{0 <= i, j < 2n}` |
| `IsWronskianConst` | [`OeisA392714.lean#L73`](OeisA392714.lean#L73) | Defining smooth Wronskian-constant predicate with `0 < m` |
| `superfactorial` | [`OeisA392714.lean#L82`](OeisA392714.lean#L82) | Barnes superfactorial `G(m) = prod_{k=0}^{m-1} k!` |
| `revStepSum` | [`OeisA392714.lean#L86`](OeisA392714.lean#L86) | Reverse partial sum `R_k(sigma)` on `S_{2n}` |
| `lateExcess` | [`OeisA392714.lean#L91`](OeisA392714.lean#L91) | Late-growing excess `E_k(sigma) = R_k(sigma) - (k - 1) * n` |
| `lateGrowingPerms` | [`OeisA392714.lean#L96`](OeisA392714.lean#L96) | Finite set `Phi_n` of late-growing permutations in `S_{2n}` |
| `lateGrowingRawSum` | [`OeisA392714.lean#L103`](OeisA392714.lean#L103) | Signed falling-factorial sum `L(n)` over `Phi_n` |
| `oeisA392714` | [`OeisA392714.lean#L110`](OeisA392714.lean#L110) | Sequence `a(n) = L(n).toNat / G(2n)` |
| `balancedIntervalChoices` | [`OeisA392714.lean#L116`](OeisA392714.lean#L116) | Balanced interval selections on `{0, ..., 2n - 1}` |
| `reducedWronskianConst` | [`OeisA392714.lean#L128`](OeisA392714.lean#L128) | Reduced positive integer `D(n) = (balancedIntervalChoices n).card` |
| `positiveRootProd` | [`OeisA392714.lean#L133`](OeisA392714.lean#L133) | Type-`A` positive-root polynomial `prod_{0 <= i <= j < m} (X_i + ... + X_j)` |
| `permPrefixSum` | [`OeisA392714.lean#L140`](OeisA392714.lean#L140) | Shifted prefix sum `S_k(tau)` on `S_m` |
| `quotientPoly` | [`OeisA392714.lean#L145`](OeisA392714.lean#L145) | Multivariate prefix-sum quotient polynomial `Q_n` |

### Exported theorems

| Declaration | Source | Paper reference |
| :--- | :--- | :--- |
| `reducedWronskianConst_pos_and_coeff` | [`OeisA392714.lean#L1989`](OeisA392714.lean#L1989) | Theorem 1.5(iii), Lemma 3.2 (`D(n) > 0` and positive-root coefficient) |
| `alternatingDiffOp_eq_wronskian` | [`OeisA392714.lean#L1999`](OeisA392714.lean#L1999) | Theorem 1.5(i) (universal smooth Wronskian identity) |
| `oeisA392714_mul_superfactorial_eq_lateGrowingRawSum` | [`OeisA392714.lean#L2027`](OeisA392714.lean#L2027) | Theorem 1.5(i) (`a(n) * G(2n) = L(n)`) |
| `oeisA392714_mul_superfactorial_eq_factorial_pow_mul_reduced` | [`OeisA392714.lean#L2034`](OeisA392714.lean#L2034) | Theorem 1.5(iii), Proposition 3.1 (`a(n) * G(2n) = (n!)^(2n-1) * D(n)`) |
| `oeisA392714_pos` | [`OeisA392714.lean#L2043`](OeisA392714.lean#L2043) | Theorem 1.5(i), (iii) (`0 < a(n)` for `n >= 1`) |
| `isWronskianConst_iff` | [`OeisA392714.lean#L2051`](OeisA392714.lean#L2051) | Theorem 1.5(i) (`IsWronskianConst n m <-> m = a(n)`) |
| `existsUnique_isWronskianConst` | [`OeisA392714.lean#L2066`](OeisA392714.lean#L2066) | Theorem 1.5(i) (unique existence of the positive Wronskian constant) |
| `exponential_vandermonde_identity` | [`OeisA392714.lean#L2073`](OeisA392714.lean#L2073) | Theorem 1.5(ii) (exponential-weight Vandermonde identity) |
| `factorial_pow_le_padicValNat_mul_superfactorial` | [`OeisA392714.lean#L2083`](OeisA392714.lean#L2083) | Theorem 1.5(iii) (`(2n - 1) v_q(n!) <= v_q(a(n)) + v_q(G(2n))`) |
| `oeisA392714_one_and_two` | [`OeisA392714.lean#L2098`](OeisA392714.lean#L2098) | Theorem 1.5(v) (`a(1) = 1`, `a(2) = 2`, `D(1) = 1`, `D(2) = 3`) |
| `quotientPoly_eq_prod` | [`OeisA392714.lean#L3758`](OeisA392714.lean#L3758) | Theorem 1.3 (master quotient-polynomial factorization over `S_{2n-1}`) |
| `signedSum_perm_quotient_fiber` | [`OeisA392714.lean#L4146`](OeisA392714.lean#L4146) | Theorem 1.3 (signed prefix-quotient fiber formula on `S_{2n-1}`) |
| `signedSum_lateGrowing_quotient_fiber` | [`OeisA392714.lean#L4446`](OeisA392714.lean#L4446) | Theorem 1.4(i) (excess-quotient fiber localization on `Phi_n`) |
| `signedSum_lateGrowing_prod_quotient` | [`OeisA392714.lean#L4592`](OeisA392714.lean#L4592) | Theorem 1.4(ii) (universal multiplicative excess-quotient identity) |
| `lateGrowing_even_sub_odd` | [`OeisA392714.lean#L4662`](OeisA392714.lean#L4662) | Equation (1.16) (signed parity difference, after `arXiv:2610.35779`) |
| `lateGrowing_signed_floor_prod` | [`OeisA392714.lean#L4695`](OeisA392714.lean#L4695) | Theorem 1.4(iii) (universal signed floor-product identity on `Phi_n`) |
| `oeisA392714_prime_dvd_and_leading_modEq` | [`OeisA392714.lean#L4979`](OeisA392714.lean#L4979) | Theorem 1.2(i) (`p^(p-1) \| a(p)` and `(a(p)/p^(p-1)) G(p)^2 == 1 (mod p)`) |
| `padicValNat_oeisA392714_prime` | [`OeisA392714.lean#L5054`](OeisA392714.lean#L5054) | Theorem 1.2(ii) (`v_p(a(p)) = p - 1` for every prime `p`) |
| `reducedWronskianConst_modEq_one` | [`OeisA392714.lean#L5066`](OeisA392714.lean#L5066) | Theorem 1.5(iv) (`D(p) == 1 (mod p)` for every prime `p`) |
| `oeisA392714_three` | [`OeisA392714.lean#L5138`](OeisA392714.lean#L5138) | Theorem 1.5(v) (`a(3) = 90` and `D(3) = 400`) |

## Repository layout

- `OeisA392714.lean`: Complete Lean 4 formalization and proofs.
- `Challenge.lean`, `Solution.lean`, `comparator.json`: Challenge-solution
  interface for independent kernel verification with `comparator`.
- `paper/oeis_a392714.tex`, `paper/oeis_a392714.pdf`: Companion AMS LaTeX paper
  and compiled 20-page PDF.
- `formalization.yaml`: Structured metadata (schema `v0.4`) and theorem-level
  alignment.
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/`:
  Pinned Lean `v4.35.0-rc2` and Mathlib build and documentation configuration.
- `scripts/`, `test/`, `.github/`: Source hygiene, `formalization.yaml`
  validation, comparator wrapper, and CI workflows.

## Building and verification

With [`elan`](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py OeisA392714.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
./scripts/verify-comparator.sh
```

## License

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
