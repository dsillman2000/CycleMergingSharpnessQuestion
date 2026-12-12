# CycleMergingSharpnessQuestion

A self-contained Lean 4 + mathlib formalization of a fixed-threshold spatial-exponent lower bound for Question 2.4 of

> Nordine Anis Moumeni, *Quantitative merging for time inhomogeneous Markov chains in non-decreasing environments via functional inequalities*,
> Electron. J. Probab. **31** (2026), paper 6, DOI `10.1214/25-EJP1456`.

The accompanying technical note is in `paper/main.pdf` (source `paper/main.tex`).

This project is maintained by David Sillman with AI assistance (Anomaly OpenCode, Google Antigravity).

## Summary

- **Main theorem:** `question_2_4_sharp : Question_2_4_sharp` in `CycleMergingSharpness/P25_EJP1456/LowerBound.lean`.
- **Scope & normalization:** Uses the rescaled nearest-neighbor edge floor $c_t(x,y) \ge 1/2$ with $\sup_x \pi_t(x) = t^\alpha$ for $t \ge 1$ (equivalently $c_t \ge 1$ with $\varphi(t) = 2t^\alpha$, leaving $K_t$ and $T_{\mathrm{mer}}$ invariant) and fixes the merging threshold $\eta = 1/4$. For every $\alpha \in (0, 1)$, it proves there exists $b(\alpha) > 0$ such that for all $N \ge 2$, the double-barbell conductance family on $\mathbb{Z}/N\mathbb{Z}$ satisfies $T_{\mathrm{mer}}(1/4) \ge b(\alpha)\,N^{2/(1-\alpha)}$. The $\eta \to 0$ dependence is not formalized.
- **No `sorry`** and no non-standard axioms.

## Build

```sh
lake exe cache get
lake build
```

The toolchain is pinned in `lean-toolchain` (Lean 4.36.0) and mathlib in `lake-manifest.json`.

The technical note rebuilds with `make paper` (two LuaLaTeX passes; `wade.cls`, `lualatex-math.sty`, and the Source Serif 4 / Roboto Mono fonts are in `paper/`).

## Layout

- `CycleMergingSharpness/Lib/` — reusable finite-graph, analysis, and time-inhomogeneous Markov chain modules strictly needed for the lower bound (`AbelSummation`, `PowerSum`, `WeightedOccupation`, `TimeInhomogeneous`, `TotalVariation`, `Cycle`, and `DoubleBarbell*`).
- `CycleMergingSharpness/P25_EJP1456/` — `Conjectures.lean` (statement of `Question_2_4_sharp`) and `LowerBound.lean` (proof of `question_2_4_sharp`).
- `paper/` — pure LaTeX technical note (`main.tex` → `main.pdf`).
- `scripts/double_barbell_dp.py` — standalone deterministic dynamic program (stdlib only) evolving `K_1 ... K_t` on `doubleBarbell N alpha` to check `T_mer(1/4)` scaling.

## Numerical check

```sh
python3 scripts/double_barbell_dp.py --alpha 0.5 --sizes 48 64 80 96
```

At `alpha = 0.5` (predicted exponent `2/(1 - alpha) = 4.00`), this gives `T_mer(1/4) = 9121, 28559, 69738, 145071`, with `T_mer(1/4) / N^4` flat within `1%` (`0.001702`–`0.001718`, spread `0.93%`) and OLS log-log slope `3.9912`.

## License

- Lean sources: Apache License 2.0 (`LICENSE`), matching mathlib so that either side can reuse the other.
- Technical note (`paper/`): CC BY 4.0 (`paper/LICENSE`).
- Bundled LaTeX packages and fonts keep their own licenses; see `THIRD-PARTY.md`.

If you build on this, `CITATION.cff` gives the machine-readable citation, including the Moumeni paper it formalizes.
