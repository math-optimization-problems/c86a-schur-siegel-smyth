# Lower and Upper Bounds for the Schur–Siegel–Smyth Trace Constant (`C_86a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalizations of lower and upper bounds for [`teorth/optimizationproblems` constant `86a`](https://teorth.github.io/optimizationproblems/constants/86a.html):

$$\frac{901112341}{500000000} = 1.802224682 \le C_{86a} \le \frac{1805479825440}{1000000000000} = 1.80547982544.$$

The proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without `native_decide`. Each package's `Challenge.lean` contains a single intentional Comparator `sorry` placeholder and is not imported by `Solution.lean`.

## Packages

- [`lower-bound-lean/`](lower-bound-lean/) — Proves `Trace86.c86a_schur_siegel_smyth_lower_bound`: for every $\varepsilon > 0$, `(TPTraceLe (901112341 / 500000000 - ε)).Finite`, using an auxiliary-function potential-theory reduction and a 1D Fast Multipole kernel certificate. This bound lies below the starred candidate `[Son2026g]` (gap $1.63 \times 10^{-8}$) and exceeds all unstarred lower bounds listed in the `86a` catalog table as accessed on 2026-12-15 (see table in [`lower-bound-lean/README.md`](lower-bound-lean/README.md)).
- [`upper-bound-lean/`](upper-bound-lean/) — Proves `Trace86.c86a_schur_siegel_smyth_upper_bound`: `(TPTraceLe (1805479825440 / 1000000000000)).Infinite`, using a formalized bounded-density specialization of Alexander Smith's existence method ([arXiv:2111.12660](https://arxiv.org/abs/2111.12660)) paired with a 1D-FMM real and complex-root kernel certificate (compared with `[Pat2026d]` $\approx 1.805483736340$, independently reproduced on the catalog upper-bound table).

## Building

The two subdirectories are independent Lake projects and must be built separately:

```bash
# Lower bound (builds Solution, Challenge, and AxiomAudit)
cd lower-bound-lean && lake exe cache get && lake build

# Upper bound
cd ../upper-bound-lean && lake exe cache get && lake build && lake build AxiomAudit
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Portions copyright Tejasvi Singh Tomar (Apache-2.0). Project code is licensed under [Apache-2.0](LICENSE); the rational mesh and 14 principal auxiliary polynomials in `lower-bound-lean/` are derived from David Niedbala Giraudin's CC BY 4.0 certificate (see [`NOTICE`](NOTICE) for attribution and modifications).
