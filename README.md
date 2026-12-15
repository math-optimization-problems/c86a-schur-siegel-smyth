# Certified Lower and Upper Bounds for the Schur–Siegel–Smyth Trace Constant (`C_86a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalizations proving unconditional two-sided bounds for [`teorth/optimizationproblems` constant `86a`](https://teorth.github.io/optimizationproblems/constants/86a.html):

$$\frac{901112341}{500000000} = 1.802224682 \le C_{86a} \le \frac{1805479825440}{1000000000000} = 1.80547982544.$$

Both packages use pure standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero `native_decide` in `Solution.lean` and all of its dependencies (`Challenge.lean` carries a placeholder `sorry` for Comparator).

## Packages

- [`lower-bound-lean/`](lower-bound-lean/) — Proves `Trace86.c86a_schur_siegel_smyth_lower_bound`: for every $\varepsilon > 0$, `(TPTraceLe (901112341 / 500000000 - ε)).Finite` via an $8{,}679$-segment piecewise-linear measure, $17$ auxiliary polynomials, and 100-bit 1D-FMM energy & panel verification. Improves `[Tom2026]` (`901111277/500000000`) by $+2.128 \times 10^{-6}$.
- [`upper-bound-lean/`](upper-bound-lean/) — Proves `Trace86.c86a_schur_siegel_smyth_upper_bound`: `(TPTraceLe (1805479825440 / 1000000000000)).Infinite` via a full unconditional formalization of Smith's theorem (arXiv:2111.12660) paired with a $3,557$-segment piecewise-linear measure, $28$ Rabin-certified irreducible integer polynomials, and 100-bit integer 1D-FMM real (`U1`, $256$ panels across $24$ shards) and complex-root (`U2`) kernel verifiers. Improves `[Pat2026d]` ($1.805483736340^*$).

## Repository Layout

- [`lower-bound-lean/`](lower-bound-lean/) — Lower bound Lean 4.36.0 package.
- [`upper-bound-lean/`](upper-bound-lean/) — Upper bound Lean 4.36.0 package.
- [`LICENSE`](LICENSE) — Apache License, Version 2.0 (`Apache-2.0`).
- [`NOTICE`](NOTICE) — Apache-2.0 attribution and modification notice for upstream modules derived from Tomar (v4).

## Building

```bash
# Lower bound
cd lower-bound-lean && lake exe cache get && lake build

# Upper bound
cd ../upper-bound-lean && lake exe cache get && lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`). See [`NOTICE`](NOTICE) for upstream attributions.
