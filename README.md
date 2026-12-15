# Lower and Upper Bounds for the Schur–Siegel–Smyth Trace Constant (`C_86a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalizations of lower and upper bounds for [`teorth/optimizationproblems` constant `86a`](https://teorth.github.io/optimizationproblems/constants/86a.html):

$$\frac{901112341}{500000000} = 1.802224682 \le C_{86a} \le \frac{1805479825440}{1000000000000} = 1.80547982544.$$

The proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without `native_decide`. Each package's `Challenge.lean` contains a single intentional Comparator `sorry` placeholder and is not imported by `Solution.lean`.

## Packages

- [`lower-bound-lean/`](lower-bound-lean/) — Proves `Trace86.c86a_schur_siegel_smyth_lower_bound`: for every $\varepsilon > 0$, `(TPTraceLe (901112341 / 500000000 - ε)).Finite`, using an auxiliary-function potential-theory reduction and a 1D Fast Multipole kernel certificate (compared with Feng's unreviewed `1.802224680654*` and Tomar's v4 Lean bound `901111277/500000000`; see [`lower-bound-lean/README.md`](lower-bound-lean/README.md)).
- [`upper-bound-lean/`](upper-bound-lean/) — Proves `Trace86.c86a_schur_siegel_smyth_upper_bound`: `(TPTraceLe (1805479825440 / 1000000000000)).Infinite`, formalizing Alexander Smith's existence theorem ([arXiv:2111.12660](https://arxiv.org/abs/2111.12660)) paired with a 1D-FMM real and complex-root kernel certificate (compared with `[Pat2026d]` $\approx 1.805483736340$, independently reproduced on the catalog upper-bound table).

## Building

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

Copyright (c) 2026 G. Du. Portions copyright Tejasvi Singh Tomar (Apache-2.0). Rational mesh nodes in `lower-bound-lean/` derived from David Niedbala Giraudin (CC BY 4.0). Licensed under [Apache-2.0](LICENSE); see [`NOTICE`](NOTICE).
