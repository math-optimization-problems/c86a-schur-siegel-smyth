# Schur–Siegel–Smyth Trace Constant Lower Bound (`C_86a >= 901112341 / 500000000`)

We prove `Trace86.c86a_schur_siegel_smyth_lower_bound` in Lean 4.36.0 (`Mathlib v4.36.0`) for [`teorth/optimizationproblems` constant `86a`](https://teorth.github.io/optimizationproblems/constants/86a.html), establishing $C_{86a} \ge 901112341 / 500000000 = 1.802224682$:

```lean
theorem Trace86.c86a_schur_siegel_smyth_lower_bound (ε : ℝ) (hε : 0 < ε) :
    (TPTraceLe ((901112341 : ℝ) / 500000000 - ε)).Finite
```

The certificate uses an 8,679-segment piecewise-linear reference measure on 8,680 rational nodes, 17 auxiliary integer polynomials (14 principal polynomials plus 3 trailing polynomials `Q_14`–`Q_16` with exact weights $w_{14} = 10^{-10}$ and $w_{15} = w_{16} = 10^{-16}$), and scale-$2^{100}$ fixed-point 1D Fast Multipole (M2M/M2L/L2L) interval checks inside the Lean kernel.

The only `sorry` in `lower-bound-lean/` is the intentional Comparator placeholder in `Challenge.lean` (not imported by `Solution.lean`). No file uses `native_decide`.

## Provenance and Prior Bounds

- **Adapted analytic bridge (Apache-2.0)**: Selected potential-theory, energy-smoothing, resultant, Northcott, and piecewise-linear reduction modules are adapted from Tejasvi Singh Tomar's *"Upper and lower bounds for the Schur–Siegel–Smyth trace problem" (v4)* ([repository](https://github.com/tejasvi/schur-siegel-smyth-trace-bounds-v4), code [doi:10.5281/zenodo.23563971](https://doi.org/10.5281/zenodo.23563971), paper [doi:10.5281/zenodo.23563968](https://doi.org/10.5281/zenodo.23563968)); Tomar's numerical certificates are not reused (see [`../NOTICE`](../NOTICE) and per-file headers).
- **Mesh and certificate provenance**: The 8,680 rational mesh nodes (`Trace86/Cert/Data00..07.lean`) and the 14 monic polynomials with nonzero multipliers in Giraudin's Table 1 (`Q_0..Q_13`, `certPolys` in `Trace86/Cert/Data.lean`) are reproduced unchanged (converted to Lean literals) from David Niedbala Giraudin, *The Schur–Siegel–Smyth trace problem: the lower bound 1.8022246* ([Hexagon 2611.00275v1](https://hexagonmath.org/2611.00275v1), ancillary file `cert_SSS_1802224600.json`, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); see [`../NOTICE`](../NOTICE)). Among the three trailing polynomials (`Q_14..Q_16`), `Q_14 = 357x - 19` (`w_14 = 1000000 / 10^16 = 10^{-10}`) was selected by offline search, while `Q_15 = 5x^4 - 21x^3 + 27x^2 - 11x + 1` and `Q_16 = x^3 - 6x^2 + 8x - 1` carry minimal weights `w_15 = w_16 = 1 / 10^16 = 10^{-16}` (retained from the 17-polynomial offline pool so their roots remain explicitly accounted for in the finite exceptional set; `Q_15` also appears in FireflySentinel `[FS2026]` — companion certificate repository `c86-lower/certificate.json`, commit `f797b565f3e46ee0e3b5bb1efa4ed748c0c02081`, tracked as `[FS2026]` on `constants/86a.md` — and [Alexander LaVerdi `[LaV2026]`](https://github.com/alexanderlvdi/verified-results/tree/fbfaaf3b7cd3bfb419db6e7885b531a00d528b8b/27-smyth-trace-c86), while `Q_16` also appears in `[LaV2026]`). All 17 polynomial weights, measure parameters, and 11,203-leaf FMM/panel tables were recomputed offline on Giraudin's mesh for $901112341/500000000$ (see [`../NOTICE`](../NOTICE)). The numerical checker and soundness proofs are implemented in `Trace86/Fmm*.lean`.

Selected lower bounds on $C_{86a}$:

| Reference | Lower bound | This bound $-$ reference |
| :--- | :--- | :--- |
| Schur (1918), Siegel (1945), Smyth (1984), Wang–Wu–Wu (2021) | $1.6487 \to 1.793145$ | — |
| Orloski–Talebizadeh Sardari–Smith (`[OSS25]`) | $1.80203$ | $1.94682 \times 10^{-4}$ |
| Giraudin ([arXiv:2609.29298](https://arxiv.org/abs/2609.29298), 6,933 nodes) | $1.80220$ | $2.4682 \times 10^{-5}$ |
| Tomar v4 (Lean 4, [repo](https://github.com/tejasvi/schur-siegel-smyth-trace-bounds-v4)) | $901111277/500000000 = 1.802222554$ | $2.128 \times 10^{-6}$ |
| Giraudin ([Hexagon 2611.00275v1](https://hexagonmath.org/2611.00275v1), 8,680 nodes) | $1.8022246$ | $8.2 \times 10^{-8}$ |
| Kirschenman (`[K2026]`) | $225278083/125000000 = 1.802224664^*$ | $1.8 \times 10^{-8}$ |
| FireflySentinel (`[FS2026]`, companion cert repo `c86-lower/certificate.json`, commit `f797b565`; tracked on [86a catalog](https://teorth.github.io/optimizationproblems/constants/86a.html)) | $90111233353/50000000000 = 1.80222466706^*$ | $1.494 \times 10^{-8}$ |
| LaVerdi (`[LaV2026]`, [repo](https://github.com/alexanderlvdi/verified-results/tree/fbfaaf3b7cd3bfb419db6e7885b531a00d528b8b/27-smyth-trace-c86)) | $3604449361/2000000000 = 1.8022246805^*$ | $1.5 \times 10^{-9}$ |
| Feng (`[Feng2026c86]`, unreviewed) | $901112340327/500000000000 = 1.802224680654^*$ | $1.346 \times 10^{-9}$ |
| **This formalization (Lean 4, unreviewed)** | **$901112341/500000000 = 1.802224682$** | — |
| Sonny (`[Son2026g]`, 2026-12-15, [repo](https://github.com/SonnyChecksIn/sss-trace-lower-bound-86a/tree/8bf3ff26ccc386400abccd14dcfbfb8b107d6f87), unreviewed) | $18022246983/10000000000 = 1.8022246983^*$ | $-1.63 \times 10^{-8}$ |

Selected bounds compiled from the [`teorth/optimizationproblems` `86a` catalog](https://teorth.github.io/optimizationproblems/constants/86a.html) (accessed 2026-12-15) and linked primary sources; asterisks `*` mark limited independent verification under the catalog's convention. This bound lies below the starred candidate `[Son2026g]` (by $1.63 \times 10^{-8}$) and exceeds all unstarred lower bounds listed in the `86a` catalog table as accessed on 2026-12-15. It improves Tomar's v4 Lean bound by $2.128 \times 10^{-6}$.

## Proof Architecture (Selected Modules)

Let the auxiliary function be

$$F(x) = x + (e_{\mathrm{Lo}} - \mathrm{target}) - 2 s\, U_{\nu}(x) - \sum_{j=0}^{16} w_j \log |Q_j(x)|,$$

where $\mathrm{target} = 901112341/500000000$, $U_{\nu}(x) = \int \log|x - y|\,d\nu(y)$ (`logPot`, opposite sign convention to Saff–Totik), $e_{\mathrm{Lo}}$ (`eLoCert`) satisfies $e_{\mathrm{Lo}} \le s \cdot I(\nu)$ with $I(\nu) = \iint \log|x - y|\,d\nu(x)\,d\nu(y)$ (`logEnergy`), and the scale-$2^{100}$ integer interval `cBaseIv` encloses $2^{100} \cdot (e_{\mathrm{Lo}} - \mathrm{target})$. Auxiliary-polynomial roots form a finite exceptional set, handled by `Trace86.cor_trace` in `Trace86/Reduction.lean`.

1. **Entry Points**:
   - `Challenge.lean` — Target definitions (`AuxCommon.toC`, `AuxCommon.IsMinpolyZ`, `Trace86.AllRootsPos`, `Trace86.traceP`, `Trace86.TPTraceLe`) and theorem statement.
   - `Solution.lean` — Proves `Trace86.c86a_schur_siegel_smyth_lower_bound` by combining `Trace86.cor_trace`, `AuxCommon.energySmoothing`, `cert_energy_lower_bound`, `cert_aux_pos_on_0_8`, and `cert_aux_nonneg_on_ge_8`.
   - `AxiomAudit.lean` — Prints the axioms of `Trace86.c86a_schur_siegel_smyth_lower_bound` (`propext`, `Classical.choice`, `Quot.sound`).

2. **Analytic Potential-Theory Bridge (Adapted from Tomar v4)**:
   - `AuxCommon/ChallengeDefs.lean`, `AuxCommon/Basic.lean`, `Resultant.lean`, `Northcott.lean`, `Averaging.lean`, `EnergyProof.lean`, `AuxCommon/Energy/*.lean` — Circle-measure smoothing and a Gaussian-kernel proof of the logarithmic energy inequality (`AuxCommon.energySmoothing`), resultant bounds, and Northcott finiteness.
   - `Trace86/Statement.lean`, `Measure.lean`, `ClosedForm.lean`, `Reduction.lean` — Piecewise-linear density `pwLin`, reference measure `nuPw`, logarithmic potential/energy closed forms, and reduction `Trace86.cor_trace`.

3. **FMM Verification and Soundness**:
   - `AuxCore/LogDiv.lean`, `AuxCore/LogTab512.lean`, `AuxCommon/LogDivSound.lean` — Fixed-point logarithm intervals at scale $2^{100}$ (for positive ratios in $[2^{-128}, 2^{128})$), using a 64-entry table with four terms (`logDiv`) or a 512-entry table with two terms and explicit remainder bounds (`logDivBiased`).
   - `Trace86/FmmArith.lean`, `FmmArithSound.lean`, `FmmAnalytic.lean`, `FmmAnalytic2.lean`, `RightTail.lean` — Outward-rounded fixed-point interval arithmetic at scale $2^{100}$ (over unbounded Lean `Nat`/`Int`), Taylor remainder bounds for $\log|x - y|$, `Hd`, and `Hk`, interval evaluation of `Lk` (`ivLkWithLog`), and $[8, \infty)$ right-tail monotonicity.
   - Energy checkers: `Trace86/FmmPureNat.lean` (`evalSegPairNat`), `Trace86/FmmTreeWalkFast.lean` (`evalM2LEnergyFast`, `evalEnergyDiagFast_split`), `FmmStrictEnergy.lean`, `FmmStrictEnergyRec.lean`, `FmmEnergyStep3*.lean`, `FmmM2M1Nat*.lean`.
   - Panel checkers: `Trace86/FmmPoly1Int.lean` (`absorbPolysMasked1IntThr`), `FmmPanelDeg4.lean`, `FmmStrictPanel.lean` (`verifyPanelTreeChunked`), `FmmPanelStep2*.lean`, `Cert/KSChunks.lean`, verifying quartic lower envelopes for the auxiliary function $F(x)$ on dyadic panels.
   - Soundness proofs: `Trace86/FmmEnergySound*.lean`, `FmmPanelSound*.lean`, `FmmNatFastSound*.lean`, `FmmPureNatSound*.lean`, `FmmPoly1IntSound*.lean`, `FmmPanelDeg4Sound*.lean`, `FmmTreeWalkFastSound.lean` (`verifyPanelTreeFast_sound`). These modules prove the logarithmic-energy lower bound and strict positivity of $F(x)$ on $[0, 8]$ away from the zeros of the auxiliary polynomials $Q_j$.

4. **Certificate Data and Assembly (`Trace86/Cert/`)**:
   - `Data00.lean`–`Data07.lean`, `Data.lean`, `DataCheckCore.lean`, `DataCheck.lean` — Generated tables for 8,680 knots, 8,678 interior hat masses, 8,680 nodal heights (including the two zero endpoints), and 8,679 segment slopes, with exact rational mass/constant checks (`certDataValid`, `cert_total_mass`, `cBaseIv_sound`).
   - `TreeData00.lean`–`TreeData07.lean`, `Tree.lean` (`panelTreeCert_ok`), `TreeCheck00.lean`–`TreeCheck15.lean`, `TreeValid.lean` — 8,678 normalized-moment internal nodes and 16 M2M check shards (`certTreeValid`).
   - `Energy00.lean`–`Energy15.lean`, `EnergyAssembly.lean` — 84 symmetric blocks across 16 shards (28 depth-3 cross blocks and 56 refined diagonal sub-blocks), certifying `eLoCert ≤ sCert * logEnergy nuCert`.
   - `Panel00.lean`–`Panel63.lean`, `PanelTop.lean`, `Polys.lean`, `PanelAssembly.lean`, `RightTailProof.lean` — 64 panel shards tiling $[0, 8]$ (11,203 dyadic leaf panels across 22,405 tree nodes), auxiliary polynomial definitions, and the $[8, \infty)$ right-tail proof (`cert_aux_nonneg_on_ge_8`), which combines shifted-polynomial coefficient checks for $Q_j(8 + t)$ and $\mathrm{lc}(Q_j)(8 + t)^d - Q_j(8 + t)$, a bound on the combined logarithmic coefficient making the lower envelope nondecreasing on $[8, \infty)$, and nonnegativity of that envelope at $x = 8$.

## Scope and Verification Boundaries

- The catalog lower-limit definition $\liminf_{\alpha \in \mathcal{A}} \operatorname{tr}(\alpha)/\deg(\alpha) \ge c$ is equivalent to $\forall \varepsilon > 0,\ \#\{\alpha \in \mathcal{A} : \operatorname{tr}(\alpha)/\deg(\alpha) \le c - \varepsilon\} < \infty$ (strict and nonstrict inequalities are interchangeable via $\varepsilon / 2$); this equivalence to the $\liminf$ formulation lies outside Lean.
- Offline optimization and certificate-generation scripts are not included in this repository. Lean checks the supplied certificate primarily via `decide +kernel` (along with `decide`, `norm_num`, and `rfl`).

## Building

```bash
lake exe cache get
lake build
```

`lake build` builds `Solution`, `Challenge` (emitting a `sorry` warning for its Comparator placeholder), and `AxiomAudit` (`defaultTargets` in `lakefile.toml`). `comparator.json` configures external Comparator checking (a separate step not executed by `lake build`).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Portions copyright Tejasvi Singh Tomar (Apache-2.0). Project code is licensed under [Apache-2.0](../LICENSE); the rational mesh nodes and 14 principal polynomials are reproduced unchanged (converted to Lean literals) from David Niedbala Giraudin's CC BY 4.0 certificate (see [`../NOTICE`](../NOTICE)).
