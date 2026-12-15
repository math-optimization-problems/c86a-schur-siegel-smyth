# Schur–Siegel–Smyth Trace Constant Lower Bound (`C_86a >= 901112341 / 500000000`)

An 8,679-segment piecewise-linear reference measure paired with 17 integer polynomials, a 100-bit integer 1D Fast Multipole (M2M/M2L) logarithmic energy verifier, and 64-shard top-down L2L positivity checks over $[0, 8]$ proves `Trace86.c86a_schur_siegel_smyth_lower_bound` in Lean 4.36.0 (`Mathlib v4.36.0`), improving on Tomar's (2026) Lean 4 bound `901111277/500000000` by $+1064/500000000 = +2.128 \times 10^{-6}$:

```lean
theorem Trace86.c86a_schur_siegel_smyth_lower_bound (ε : ℝ) (hε : 0 < ε) :
    (TPTraceLe ((901112341 : ℝ) / 500000000 - ε)).Finite
```

`Solution.lean` and all of its dependencies contain zero `sorry` and zero `native_decide`; `Challenge.lean` retains a placeholder `sorry` for Comparator.

## Provenance & Prior Benchmarks

- **Adapted analytic bridge (Apache-2.0)**: `AuxCommon/{Basic,Resultant,Northcott,Averaging,EnergyProof}.lean`, `AuxCommon/Energy/*.lean`, and `Trace86/{Statement,Measure,ClosedForm,Reduction}.lean` are adapted from Tejasvi Singh Tomar's Apache-2.0 formalization *"Upper and lower bounds for the Schur–Siegel–Smyth trace problem" (v4)* ([`tejasvi/schur-siegel-smyth-trace-bounds-v4`](https://github.com/tejasvi/schur-siegel-smyth-trace-bounds-v4), [doi:10.5281/zenodo.23563971](https://doi.org/10.5281/zenodo.23563971), paper [doi:10.5281/zenodo.23563968](https://doi.org/10.5281/zenodo.23563968)), ported to Lean 4.36.0 `module` syntax and `Mathlib v4.36.0`.
- **Prior benchmarks**: Classical trace bounds progress through Schur (1918), Siegel (1945), Smyth (1984), Smith (2018), Wang–Wu–Wu (2021), and Tomar (`[Tom2026]`, $C_{86a} \ge 901111277/500000000 = 1.802222554$). Entries marked `*` on `constants/86a.md` indicate limited independent verification under the catalog convention; this formalization is likewise `unreviewed`.

## Module Architecture

1. **Challenge, Solution & Audit Entry Points**:
   - `Challenge.lean` — Standalone statement of `AuxCommon.toC`, `AuxCommon.IsMinpolyZ`, `Trace86.AllRootsPos`, `Trace86.traceP`, `Trace86.TPTraceLe`, and `Trace86.c86a_schur_siegel_smyth_lower_bound` (with Comparator placeholder `sorry`).
   - `Solution.lean` — Proof assembling `AuxCommon.energySmoothing`, `Trace86.cor_trace`, `Trace86.Cert.cert_energy_lower_bound`, `Trace86.Cert.cert_aux_pos_on_0_8`, and `Trace86.Cert.cert_aux_nonneg_on_ge_8` without importing `Challenge.lean`.
   - `AxiomAudit.lean` & `comparator.json` — Contains the Comparator configuration and `#print axioms Trace86.c86a_schur_siegel_smyth_lower_bound`.

2. **Analytic Potential-Theory Bridge (Adapted from Tomar v4)**:
   - `AuxCommon/Basic.lean`, `Resultant.lean`, `Northcott.lean`, `Averaging.lean`, `EnergyProof.lean`, `Energy/{Kernel,Gauss,PosDef,Circle,Nu}.lean` — Resultant lower bound, Northcott finiteness, Jensen circle averaging, and Gaussian-kernel energy smoothing (`AuxCommon.energySmoothing`).
   - `Trace86/Statement.lean`, `Measure.lean`, `ClosedForm.lean`, `Reduction.lean` — Piecewise-linear reference measure `nuPw`, compact support, disc bound, logarithmic potential/energy identities, and reduction `Trace86.cor_trace`.

3. **100-Bit Integer 1D-FMM & Top-Down L2L Verifier + Soundness**:
   - `AuxCore/LogDiv.lean`, `AuxCore/LogTab512.lean`, `AuxCommon/LogDivSound.lean` — Arbitrary-precision integer 100-bit interval logarithm (`S = 2^100`, 512-entry/64-entry precomputed tables + 4-term `atanh` series, with biased unsigned output `logDivBiased`).
   - `Trace86/FmmArith.lean`, `FmmArithSound.lean`, `FmmAnalytic.lean`, `FmmAnalytic2.lean`, `RightTail.lean` — Outward-rounded 100-bit integer interval arithmetic, analytic Taylor remainders for $\log|x - y|$, `Hd`, `Hk`, `Lk`, and $[8, \infty)$ right-tail monotonicity.
   - `Trace86/FmmCheck.lean`, `FmmTreeWalk.lean`, `FmmNatFast.lean`, `FmmPureNat.lean`, `FmmTreeWalkFast.lean`, `FmmPanelDeg4.lean`, `FmmStrictPanel.lean`, `FmmStrictPanelM2L.lean`, `FmmStrictEnergy.lean`, `FmmStrictEnergyRec.lean`, `FmmStrictStep3.lean`, `Cert/KSChunks.lean` — Mathlib-free computational verifiers for normalized leaf/internal M2M moments (`P_ORD = 14`), Kronecker-packed binomial M2L convolutions (`evalM2LEnergyFast`, `tryAddM2LToLocalFast`), biased unsigned accumulators for leaf-pair energy (`evalSegPairNat`), masked polynomial absorption (`absorbPolysMaskedFast`), and near-field fourth-order (quartic) panel verification (`verifyPanelTreeChunked`, connected to `verifyPanelTreeFast` by a proved equivalence and checking degree-4 near-field density and quartic lower bounds via `FmmPanelDeg4.lean` and `FmmStrictPanel.lean`), plus exact tree-splitting lemmas (`evalEnergyDiagFast_split`, `evalEnergyOffdiagFast_splitA`, `evalEnergyOffdiagFast_splitB`).
   - `Trace86/FmmEnergySound.lean`..`FmmEnergySound3.lean`, `FmmPanelSound.lean`..`FmmPanelSound6.lean`, `FmmNatFastSound.lean`..`FmmNatFastSound3.lean`, `FmmPureNatSound1.lean`..`FmmPureNatSound2.lean`, `FmmTreeWalkFastSound.lean` — Real-analysis soundness proofs connecting every computational verifier to exact Lebesgue integrals and `Real.log |evalR Q x|`.

4. **Sharded Kernel Certificates & Assembly (`Trace86/Cert/`)**:
   - `Data00..07.lean`, `Data.lean`, `DataCheck.lean` — Binary-dispatch tables for $8{,}680$ knots/masses/heights/slopes and exact rational checks (`certDataValid`, `cert_total_mass`, `cBaseIv_sound`).
   - `TreeData00..07.lean`, `Tree.lean`, `TreeCheck00..15.lean`, `TreeValid.lean` — $8{,}678$ normalized-moment internal nodes, on-the-fly leaves, 16 parallel M2M check shards, and global `certTreeValid`.
   - `Energy00..15.lean`, `EnergyAssembly.lean` — 16 balanced shards covering the mixed-depth partition of the full energy integral into 84 certified symmetric blocks: 28 cross-block interactions between the eight depth-3 intervals plus 56 refined diagonal sub-blocks obtained by splitting each of the eight depth-3 diagonal blocks into 7 pieces over finer depth-4/depth-5 nodes (with heavy diagonal terms split recursively via `evalEnergyDiagFast_split`), certifying `eLoCert ≤ sCert * logEnergy nuCert`.
   - `Panel00..63.lean`, `PanelTop.lean`, `Polys.lean`, `PanelAssembly.lean`, `RightTailProof.lean` — 64 balanced panel shards tiling $[0, 8]$ ($11{,}203$ dyadic leaf panels across $22{,}405$ tree nodes), exact polynomial definitions and shift bounds, and $[8, \infty)$ shifted-coefficient right-tail certification.

## Scope & Verification Boundaries

- The theorem `Trace86.c86a_schur_siegel_smyth_lower_bound` formalizes the finiteness formulation `(TPTraceLe (901112341 / 500000000 - ε)).Finite` for every $\varepsilon > 0$, where `TPTraceLe B` is the set of totally positive algebraic integers $\alpha \in \mathbb{C}$ witnessed by an irreducible integer polynomial $P \in \mathbb{Z}[X]$ (`AuxCommon.IsMinpolyZ α P`, `Trace86.AllRootsPos P`) satisfying $\operatorname{trace}(P) \le B \cdot \deg(P)$. The equivalent polynomial-set finiteness formulation follows immediately by mapping each $\alpha$ to its unique monic minimal polynomial in $\mathbb{Z}[X]$, and the separate $\liminf$ formulation over all totally positive algebraic integers is outside the compared theorem statement.
- Offline numerical optimization and deterministic tree/shard generation scripts synthesized the certificate tables under `Trace86/Cert/*.lean` outside the trusted base; every numerical enclosure, M2M consistency check, FMM energy bound, L2L quartic panel positivity tree (`verifyPanelTreeChunked`), and shifted-polynomial right-tail inequality is checked inside the Lean 4.36.0 kernel via `decide +kernel` (and `decide` for the right-tail coefficient check).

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
