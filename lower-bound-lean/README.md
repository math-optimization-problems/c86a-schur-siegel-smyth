# Schur–Siegel–Smyth Trace Constant Lower Bound (`C_86a >= 901112341 / 500000000`)

The main theorem in Lean 4.36.0 (`Mathlib v4.36.0`) for [`teorth/optimizationproblems` constant `86a`](https://teorth.github.io/optimizationproblems/constants/86a.html), proving $C_{86a} \ge 901112341 / 500000000 = 1.802224682$, is:

```lean
theorem Trace86.c86a_schur_siegel_smyth_lower_bound (ε : ℝ) (hε : 0 < ε) :
    (TPTraceLe ((901112341 : ℝ) / 500000000 - ε)).Finite
```

The certificate uses an 8,679-segment piecewise-linear reference measure on 8,680 rational nodes, 17 auxiliary integer polynomials (`Q_0`–`Q_16`), and scale-$2^{100}$ fixed-point 1D Fast Multipole (M2M/M2L/L2L) interval checks inside the Lean kernel.

The only `sorry` in `lower-bound-lean/` is the Comparator placeholder in `Challenge.lean` (not imported by `Solution.lean`). No file uses `native_decide`.

## Provenance and Prior Bounds

- **Adapted analytic bridge (Apache-2.0)**: Selected potential-theory, energy-smoothing, resultant, Northcott, and piecewise-linear reduction modules are adapted from Tejasvi Singh Tomar's v4 Lean development (see [`../NOTICE`](../NOTICE) and per-file headers; Tomar's numerical certificates are not reused).
- **Mesh and 14 principal polynomials (CC BY 4.0)**: The 8,680 rational mesh nodes (`Trace86/Cert/Data00..07.lean`) and the 14 monic polynomials `Q_0`–`Q_13` (`certPolys` in `Trace86/Cert/Data.lean`) are reproduced unchanged (converted to Lean literals) from David Niedbala Giraudin ([hexagonmath.org preprint 2611.00275v1](https://hexagonmath.org/2611.00275v1), `cert_SSS_1802224600.json`, CC BY 4.0; see [`../NOTICE`](../NOTICE)).
- **Three trailing polynomials (`Q_14`–`Q_16`) and offline recomputation**:
  - `Q_14 = 357x - 19` ($w_{14} = 10^{-10}$), selected by offline search;
  - `Q_15 = 5x^4 - 21x^3 + 27x^2 - 11x + 1` ($w_{15} = 10^{-16}$, also present in `[FS2026]` and `[LaV2026]`) and `Q_16 = x^3 - 6x^2 + 8x - 1` ($w_{16} = 10^{-16}$, also present in `[LaV2026]`), retained from the 17-polynomial offline pool with minimal weight $10^{-16}$ (their contribution is negligible).
  - All 17 polynomial weights, measure parameters, and 11,203-leaf FMM/panel tables were recomputed offline on Giraudin's mesh for $901112341/500000000$. The numerical checker and soundness proofs live in `Trace86/Fmm*.lean`.

Selected lower bounds on $C_{86a}$:

| Reference | Lower bound | This bound $-$ reference |
| :--- | :--- | :--- |
| Schur (1918), Siegel (1945), Smyth (1984), Wang–Wu–Wu (2021) | $1.6487 \to 1.793145$ | — |
| Orloski–Talebizadeh Sardari–Smith (`[OSS25]`) | $1.80203$ | $1.94682 \times 10^{-4}$ |
| Giraudin ([arXiv:2609.29298](https://arxiv.org/abs/2609.29298), 6,933 nodes) | $1.80220$ | $2.4682 \times 10^{-5}$ |
| Tomar v4 (Lean 4) | $901111277/500000000 = 1.802222554$ | $2.128 \times 10^{-6}$ |
| Giraudin ([hexagonmath.org preprint 2611.00275v1](https://hexagonmath.org/2611.00275v1), 8,680 nodes) | $1.8022246$ | $8.2 \times 10^{-8}$ |
| Kirschenman (`[K2026]`) | $225278083/125000000 = 1.802224664^*$ | $1.8 \times 10^{-8}$ |
| FireflySentinel (`[FS2026]`) | $90111233353/50000000000 = 1.80222466706^*$ | $1.494 \times 10^{-8}$ |
| LaVerdi (`[LaV2026]`) | $3604449361/2000000000 = 1.8022246805^*$ | $1.5 \times 10^{-9}$ |
| Feng (`[Feng2026c86]`, unreviewed) | $901112340327/500000000000 = 1.802224680654^*$ | $1.346 \times 10^{-9}$ |
| **This formalization (Lean 4, unreviewed)** | **$901112341/500000000 = 1.802224682$** | — |
| Sonny (`[Son2026g]`, unreviewed) | $18022246983/10000000000 = 1.8022246983^*$ | $-1.63 \times 10^{-8}$ |

Compiled from the [`teorth/optimizationproblems` `86a` catalog](https://teorth.github.io/optimizationproblems/constants/86a.html) (accessed 2026-12-15) and linked primary sources; asterisks `*` mark limited independent verification under the catalog's convention. This bound lies below the starred candidate `[Son2026g]` and exceeds all unstarred lower bounds in the catalog as of 2026-12-15.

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

## References

- **Schur (1918)**: I. Schur, *Über die Verteilung der Wurzeln bei gewissen algebraischen Gleichungen mit ganzzahligen Koeffizienten*, Math. Z. 1 (1918), 377–402.
- **Siegel (1945)**: C. L. Siegel, *The trace of totally positive and real algebraic integers*, Ann. of Math. (2) 46 (1945), 302–312.
- **Smyth (1984)**: C. J. Smyth, *The mean values of totally real algebraic integers*, Math. Comp. 42 (1984), no. 166, 663–681.
- **Wang–Wu–Wu (2021)**: J. Wang, J. Wu, and Q. Wu, *A note on the Schur–Siegel–Smyth trace problem*, J. Number Theory 226 (2021), 241–250 (arXiv:2102.09100).
- **`[OSS25]`**: B. J. Orloski, N. Talebizadeh Sardari, and A. Smith, *New lower bounds for the Schur–Siegel–Smyth trace problem*, Math. Comp. 94 (2025), no. 354, 2005–2040 ([doi:10.1090/mcom/4004](https://doi.org/10.1090/mcom/4004), [arXiv:2401.03252](https://arxiv.org/abs/2401.03252)).
- **Giraudin (2026a)**: D. N. Giraudin, *A new lower bound for the Schur–Siegel–Smyth trace problem*, [arXiv:2609.29298](https://arxiv.org/abs/2609.29298).
- **Tomar v4**: T. S. Tomar, *Upper and lower bounds for the Schur–Siegel–Smyth trace problem (v4)*, [repository](https://github.com/tejasvi/schur-siegel-smyth-trace-bounds), code [doi:10.5281/zenodo.23563971](https://doi.org/10.5281/zenodo.23563971), paper [doi:10.5281/zenodo.23563968](https://doi.org/10.5281/zenodo.23563968).
- **Giraudin (2026b)**: D. N. Giraudin, *The Schur–Siegel–Smyth trace problem: the lower bound 1.8022246*, [hexagonmath.org preprint 2611.00275v1](https://hexagonmath.org/2611.00275v1) (ancillary `cert_SSS_1802224600.json`, CC BY 4.0).
- **`[K2026]`**: W. Kirschenman, *Certified lower bound for the Schur–Siegel–Smyth trace constant*, [`willk30/optimization-certificates`](https://github.com/willk30/optimization-certificates/tree/ef957ba2ac41b4e8bc748e711f7b478d972b0166/c86-lower).
- **`[FS2026]`**: FireflySentinel, *Lower bound $C_{86a} \ge 90111233353/50000000000$*, [`FireflySentinel/optimization-constants-llm-experiment`](https://github.com/FireflySentinel/optimization-constants-llm-experiment/tree/f797b565f3e46ee0e3b5bb1efa4ed748c0c02081).
- **`[LaV2026]`**: A. LaVerdi, *Lower bound $C_{86} \ge 3604449361/2000000000$*, [`alexanderlvdi/verified-results`](https://github.com/alexanderlvdi/verified-results/tree/fbfaaf3b7cd3bfb419db6e7885b531a00d528b8b/27-smyth-trace-c86).
- **`[Feng2026c86]`**: K. Feng, *Certificate for $C_{86a} \ge 1.802224680654$*, [`kelvinfkr/tao-86a-certificate-20261207`](https://github.com/kelvinfkr/tao-86a-certificate-20261207/tree/016f54933c3ee694380adf0c291afcfa49944a28/final).
- **`[Son2026g]`**: Sonny, *Certificate for $C_{86a} \ge 1.8022246983$*, [`SonnyChecksIn/sss-trace-lower-bound-86a`](https://github.com/SonnyChecksIn/sss-trace-lower-bound-86a/tree/8bf3ff26ccc386400abccd14dcfbfb8b107d6f87).

Prepared with AI assistance (see `formalization.yaml`).

---

## License

Copyright (c) 2026 G. Du. Portions copyright Tejasvi Singh Tomar (Apache-2.0). Project code is licensed under [Apache-2.0](../LICENSE); the rational mesh nodes and 14 principal polynomials are reproduced unchanged (converted to Lean literals) from David Niedbala Giraudin's CC BY 4.0 certificate (see [`../NOTICE`](../NOTICE)).
