# Schur–Siegel–Smyth Trace Constant Upper Bound (`C_86a <= 1805479825440 / 1000000000000`)

A 3,557-segment piecewise-linear probability density on $[245760/16777216, 96468992/16777216]$ (transfinite diameter $> 1$) paired with 28 irreducible integer polynomials $Q_1, \dots, Q_{28} \in \mathbb{Z}[X]$ (degrees 1 through 20), a 100-bit integer 1D Fast Multipole (M2M/M2L/L2L) kernel verifier for both real-line (`U1`) and complex-root (`U2`) logarithmic potentials, and a complete unconditional formalization of Smith's theorem on the existence of totally positive algebraic integers (arXiv:2111.12660) proves `Trace86.c86a_schur_siegel_smyth_upper_bound` in Lean 4.36.0 (`Mathlib v4.36.0`):

```lean
theorem Trace86.c86a_schur_siegel_smyth_upper_bound :
    (TPTraceLe ((1805479825440 : ℝ) / 1000000000000)).Infinite
```

This unconditionally establishes
$$C_{86a} \le \frac{1805479825440}{1000000000000} = 1.80547982544,$$
improving on `[Pat2026d]` ($260197628230434684107589673124053 / 144115188075815087401774532788224 \approx 1.805483736340$) by $3.910900e-06$. `Solution.lean` and all of its dependencies contain zero `sorry` and zero `native_decide`; `Challenge.lean` retains a placeholder `sorry` for Comparator.

## Provenance & Prior Benchmarks

- **Mathematical framework**: Formalizes Alexander Smith's unconditional existence theorem for totally positive algebraic integers with prescribed limiting root distribution (*"The distribution of totally positive algebraic integers"*, arXiv:2111.12660, 2021): minimum principle for logarithmic potentials (Proposition 5.15), transference/Minkowski lattice-point polynomial existence (Section 3, Theorem 3.1, Corollary 3.3), and pruned Chebyshev real-root rounding with Eisenstein irreducibility at $p = 2$ (Section 4, Proposition 4.1).
- **Adapted analytic bridge (Apache-2.0)**: Selected piecewise-linear measure and closed-form potential modules (`AuxCommon/Basic.lean`, `Resultant.lean`, `Trace86/Statement.lean`, `Measure.lean`, `ClosedForm.lean`) are adapted from Tejasvi Singh Tomar's Apache-2.0 formalization *"Upper and lower bounds for the Schur–Siegel–Smyth trace problem" (v4)* ([`tejasvi/schur-siegel-smyth-trace-bounds-v4`](https://github.com/tejasvi/schur-siegel-smyth-trace-bounds-v4), [doi:10.5281/zenodo.23563971](https://doi.org/10.5281/zenodo.23563971)), ported to Lean 4.36.0 `module` syntax and `Mathlib v4.36.0`.
- **Prior benchmarks**: Classical and recent upper bounds on `teorth/optimizationproblems` constant `86a` include Smyth (1984), Serre / Aguirre–Bilbao–Peral (2006), Smith (2021, $1.8984$), and `[Pat2026d]` ($1.805483736340^*$). This formalization is `unreviewed`.

## Module Architecture

1. **Challenge, Solution & Audit Entry Points**:
   - `Challenge.lean` — Standalone statement of `AuxCommon.toC`, `AuxCommon.IsMinpolyZ`, `Trace86.AllRootsPos`, `Trace86.traceP`, `Trace86.TPTraceLe`, and `Trace86.c86a_schur_siegel_smyth_upper_bound` (with Comparator placeholder `sorry`).
   - `Solution.lean` — Assembles `Trace86.arithmetic_of_minPrinciple`, `Trace86.BoundedDensityProb.smith_upper_bound_of_boundedDensity`, `Trace86.Cert.cert_u1_on_ab`, `Trace86.Cert.certQ_u2_nonneg`, `Trace86.Cert.certQ_irreducible`, and `Trace86.Cert.cert_mean_lt_upperBound` without importing `Challenge.lean`.
   - `AxiomAudit.lean` & `comparator.json` — Comparator configuration and `#print axioms Trace86.c86a_schur_siegel_smyth_upper_bound`.

2. **Unconditional Smith Theory (`Trace86/`)**:
   - `RabinIrred.lean` — Verified Rabin irreducibility test modulo a prime $p$ (`irreducible_of_checkRabinCert`).
   - `MinPrinciple.lean` — Complex minimum principle for subharmonic logarithmic potentials and Smith Proposition 5.15 (`arithmetic_of_minPrinciple`).
   - `Transference.lean`, `ApproxPoly.lean`, `MinkowskiMahler.lean` — Half-Hölder continuity of $U^\mu$, Markov-based root division, quantile approximating polynomials, Banaszczyk/Minkowski lattice-point transference, and Smith Theorem 3.1 / Corollary 3.3.
   - `SmithRealRounding.lean` — Rescaled & pruned Chebyshev polynomials, greedy even-coefficient adjustment, complementary polynomials, Eisenstein $p=2$ irreducibility, IVT root pinning, and `BoundedDensityProb.smith_upper_bound_of_boundedDensity`.

3. **100-Bit Integer 1D-FMM Real (`U1`) & Complex (`U2`) Certificate Verifier + Soundness**:
   - `AuxCore/LogDiv.lean`, `AuxCore/LogTab512.lean`, `AuxCommon/LogDivSound.lean`, `Trace86/Fmm*.lean` — Arbitrary-precision 100-bit outward-rounded integer interval arithmetic and M2M/M2L/L2L potential engine.
   - `Trace86/FmmUpperPanelCore.lean` & `Trace86/FmmUpperPanel.lean` — Zero-Mathlib computable `U1` top-down L2L panel verifier (`verifyUpperPanelTreeFast`, `followUpperPanelPath`) and full real-analysis soundness proofs.
   - `Trace86/ComplexPotCore.lean` & `Trace86/ComplexPotCert.lean` — Zero-Mathlib computable complex-root disk isolation (Rouché/Newton-Kantorovich) and complex FMM logarithmic potential evaluator (`checkPolyU2`) with full soundness proof (`checkPolyU2_sound`).

4. **Sharded Kernel Certificates & Assembly (`Trace86/Cert/`)**:
   - `Data00..03.lean`, `Data.lean`, `DataCheckCore.lean`, `DataCheck.lean` — 3,558 knots, exact dyadic heights/slopes, total mass $= 1$, span $> 4$, and exact rational mean bound $\int x\,d\mu < 1805479825440/1000000000000$.
   - `TreeData00..03.lean`, `Tree.lean`, `TreeCheck00..07.lean`, `TreeValid.lean` — 3,556 internal normalized-moment FMM nodes and 8 parallel `decide +kernel` M2M verification shards.
   - `U2Roots.lean`, `Polys.lean`, `U2Check00..07.lean`, `U2Assembly.lean` — 28 auxiliary polynomials, Rabin irreducibility witnesses, 100-bit complex root enclosures, and 8 parallel `U2` potential positivity shards (`∫ log |Q_j| dμ >= 0`).
   - `PanelTopData.lean`, `PanelTop00..03.lean`, `PanelTop.lean`, `Panel00..23.lean`, `PanelAssembly.lean` — Shared prefix trie and 24 workload-balanced split-memoized `U1` panel shards (256 contiguous dyadic panels tiling $[245760/16777216, 96468992/16777216]$) proving $U^\mu(x) - \sum w_j \log |Q_j(x)| \ge 0$.

## Scope & Verification Boundaries

- The theorem `Trace86.c86a_schur_siegel_smyth_upper_bound` proves `(TPTraceLe (1805479825440 / 1000000000000)).Infinite`, where `TPTraceLe B` is the set of totally positive algebraic integers $\alpha \in \mathbb{C}$ whose minimal polynomial $P \in \mathbb{Z}[X]$ satisfies $\operatorname{tr}(\alpha) \le B \deg(\alpha)$.
- Offline convex optimization and deterministic tree/shard generators synthesized the certificate tables under `Trace86/Cert/*.lean` outside the trusted base; every knot/height/slope enclosure, M2M tree check, Rabin irreducibility witness, complex root isolation disk, `U2` potential bound, and `U1` panel inequality is verified inside the Lean 4.36.0 kernel via `decide +kernel`.

## Building

```bash
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This work is licensed under the [Apache License, Version 2.0](../LICENSE) (`Apache-2.0`). See [`../NOTICE`](../NOTICE) for upstream attributions.
