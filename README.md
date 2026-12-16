# Lower and Upper Bounds for the Schur–Siegel–Smyth Trace Constant (`C_86a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalizations of lower and upper bounds for [`teorth/optimizationproblems` constant `86a`](https://teorth.github.io/optimizationproblems/constants/86a.html):

$$\frac{901112341}{500000000} = 1.802224682 \le C_{86a} \le \frac{1805479825440}{1000000000000} = 1.80547982544.$$

The unreviewed candidate lower bound $1.8022246983^*$ (`[Son2026g]`) listed on the `86a` catalog table as of 2026-12-15 is larger.

## Packages

- [`lower-bound-lean/`](lower-bound-lean/) — Proves `Trace86.c86a_schur_siegel_smyth_lower_bound` via an auxiliary-function potential-theory reduction and a 1D Fast Multipole kernel certificate (see [`lower-bound-lean/README.md`](lower-bound-lean/README.md)).
- [`upper-bound-lean/`](upper-bound-lean/) — Proves `Trace86.c86a_schur_siegel_smyth_upper_bound` via a formalized bounded-density specialization of Alexander Smith's existence method ([arXiv:2111.12660](https://arxiv.org/abs/2111.12660)) paired with a 1D-FMM real and complex-root kernel certificate (see [`upper-bound-lean/README.md`](upper-bound-lean/README.md)).

## Building

The two subdirectories are independent Lake projects and must be built separately:

```bash
cd lower-bound-lean && lake exe cache get && lake build
cd ../upper-bound-lean && lake exe cache get && lake build
```

Prepared with AI assistance (see [`lower-bound-lean/formalization.yaml`](lower-bound-lean/formalization.yaml) and [`upper-bound-lean/formalization.yaml`](upper-bound-lean/formalization.yaml)).

---

## License

Copyright (c) 2026 G. Du. Portions copyright Tejasvi Singh Tomar (Apache-2.0). Project code is licensed under [Apache-2.0](LICENSE); the rational mesh and 14 principal auxiliary polynomials in `lower-bound-lean/` are reproduced unchanged (converted to Lean literals) from David Niedbala Giraudin's CC BY 4.0 certificate (see [`NOTICE`](NOTICE) for attribution and modifications).
