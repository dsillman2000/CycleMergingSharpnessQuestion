# CycleMergingSharpnessQuestion

A self-contained Lean 4 + mathlib formalization of a fixed-threshold spatial-exponent lower bound for Question 2.4 of

> Nordine Anis Moumeni, *Quantitative merging for time inhomogeneous Markov chains in non-decreasing environments via functional inequalities*,
> Electron. J. Probab. **31** (2026), paper 6, DOI `10.1214/25-EJP1456`.

The accompanying technical note is in `paper/main.pdf` (source `paper/main.tex`).

This project is maintained by David Sillman with AI assistance (Anomaly OpenCode, Google Antigravity).

## Summary

- **Main theorem:** `question_2_4_sharp_asymptotic` in `CycleMergingSharpness/P25_EJP1456/LowerBound.lean`; the all-$N \ge 2$ corollary is `question_2_4_sharp : Question_2_4_sharp`, and the paper-faithful normalization statement is `question_2_4_sharp_paper_normalization`, both in the same file.
- **Scope & normalization:** We keep the paper's nearest-neighbor edge floor $c_t(x,y) \ge c_0 = 1$ and repair the $t = 1$ normalization by setting $\varphi(t) = \sup_x \pi_t(x) = 2t^\alpha$ for $t \ge 1$; this paper-faithful form is machine-checked as `question_2_4_sharp_paper_normalization` via the scaling $c \mapsto 2c$. Equivalently, in the internal coordinates of the main asymptotic theorem, all conductances are rescaled by $1/2$: $c_t(x,y) \ge 1/2$ with $\varphi(t) = t^\alpha$; the lazy kernels $K_t$ and $T_{\mathrm{mer}}$ are invariant under this rescaling. At the fixed merging threshold $\eta = 1/4$, for every $\alpha \in (0, 1)$, with $b_0(\alpha) = ((1-\alpha)/(32\cdot 96))^{1/(1-\alpha)}$ and $N_0(\alpha) = \max\{192, \lceil(192/(1-\alpha))^{1/\alpha}\rceil + 1\}$, the double-barbell conductance family on $\mathbb{Z}/N\mathbb{Z}$ satisfies $T_{\mathrm{mer}}(1/4) \ge b_0(\alpha)\,N^{2/(1-\alpha)}$ for all $N \ge N_0(\alpha)$. The all-$N \ge 2$ form uses the smaller constant $b(\alpha) = \min\{b_0(\alpha), N_0(\alpha)^{-2/(1-\alpha)}\}$. Since Theorem 1.8 with Example 2.3 gives $T_{\mathrm{mer}}(\eta) \le A(\alpha)\,[N^2((\alpha+1)\log N + \log(1/\eta))]^{1/(1-\alpha)}$, the lower bound attains the polynomial exponent but leaves open the $(\log N)^{1/(1-\alpha)}$ factor and the $\eta \to 0$ dependence; $b_0(\alpha)$ is not sharp.
- **No `sorry`** and no non-standard axioms: `#print axioms` reports `[propext, Classical.choice, Quot.sound]` for `question_2_4_sharp_asymptotic`, `question_2_4_sharp`, and `question_2_4_sharp_paper_normalization`.

## Build

```sh
lake exe cache get
lake build
```

The toolchain is pinned in `lean-toolchain` (Lean 4.36.0) and mathlib in `lake-manifest.json`.

The technical note rebuilds with `make paper` (two LuaLaTeX passes; `wade.cls`, `lualatex-math.sty`, and the Source Serif 4 / Roboto Mono fonts are in `paper/`).

## Layout

- `CycleMergingSharpness/Lib/` — reusable finite-graph, analysis, and time-inhomogeneous Markov chain modules strictly needed for the lower bound (`AbelSummation`, `PowerSum`, `WeightedOccupation`, `TimeInhomogeneous`, `TotalVariation`, `Cycle`, and `DoubleBarbell*`).
- `CycleMergingSharpness/P25_EJP1456/` — `Conjectures.lean` (statements of `Question_2_4_sharp` and supporting definitions) and `LowerBound.lean` (proofs of `question_2_4_sharp_asymptotic`, `question_2_4_sharp`, and `question_2_4_sharp_paper_normalization`).
- `paper/` — pure LaTeX technical note (`main.tex` → `main.pdf`).
- `scripts/double_barbell_dp.py` — standalone deterministic hand-transcribed Python check (stdlib only, not extracted from Lean) evolving `K_1 ... K_t` on `doubleBarbell N alpha` from starts `0` and `⌊N/2⌋` to compute the pair merging time `T_mer(0,⌊N/2⌋,1/4)`. It includes self-checks on normalization, TV monotonicity, the conductance floor, and the mass identity; it is a consistency/regression check, not a proof.

## Numerical check

```sh
python3 scripts/double_barbell_dp.py --alpha 0.5 --sizes 48 64 80 96
```

At `alpha = 0.5` over the sizes `N = 48, 64, 80, 96`, this gives pair merging times `T_mer(0, floor(N/2), 1/4) = 9121, 28559, 69738, 145071` (a lower bound on the paper's max-over-pairs `T_mer(1/4)`), with `T_pair(0, floor(N/2)) / N^4` flat within `1%` (`0.001702`–`0.001718`, spread `0.93%`) and OLS log-log slope `3.9912` against the lower-bound exponent `4.00`. This is consistency evidence for the exponent trend on the same double-barbell family only: `N = 48..96` is far below `N_0(1/2) = 147457`, and the observed prefactor (~`1.7e-3`) is about `6.5e4` times the formal `b_0(1/2) ≈ 2.65e-8`. The flat prefactor argues against a large logarithmic correction on this family and range, but it is not a determination of the asymptotic rate or of the formal constants; the CI check is a regression guard around the observed slope/spread window, not a hypothesis test.

## License

- Lean sources: Apache License 2.0 (`LICENSE`), matching mathlib so that either side can reuse the other.
- Technical note (`paper/`): CC BY 4.0 (`paper/LICENSE`).
- Bundled LaTeX packages and fonts keep their own licenses; see `THIRD-PARTY.md`.

If you build on this, `CITATION.cff` gives the machine-readable citation, including the Moumeni paper it formalizes.
