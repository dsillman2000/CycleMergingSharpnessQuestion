# Project Instructions

Lean 4.36 + mathlib formalization of a fixed-threshold lower bound on the spatial exponent
in Question 2.4 of Moumeni, *Quantitative merging for time inhomogeneous Markov chains in
non-decreasing environments via functional inequalities* (EJP 31 (2026), paper 6,
DOI `10.1214/25-EJP1456`). The write-up is the technical note in `paper/`
(`main.tex`, `main.pdf`); `README.md` states the main theorem, the normalization choices,
and the numerical check.

## Status and scope: a proved lower bound, not a resolution of the printed question

- The main asymptotic theorem is
  `question_2_4_sharp_asymptotic` in
  `CycleMergingSharpness/P25_EJP1456/LowerBound.lean`; the all-`N ≥ 2` corollary is
  `question_2_4_sharp : Question_2_4_sharp` in the same file, and the paper-faithful
  normalization is machine-checked as `question_2_4_sharp_paper_normalization` via the
  scaling `c ↦ 2c`. The proposition `Question_2_4_sharp` is defined in
  `CycleMergingSharpness/P25_EJP1456/Conjectures.lean`, which only *states* it.
- The result holds for the paper-faithful normalization we state: keep the paper's floor
  `c_t ≥ c_0 = 1` and repair the normalization to `φ(t) = 2t^α` for `t ≥ 1`; equivalently,
  in the Lean-internal coordinates one rescales all conductances by `1/2` and uses
  `c_t ≥ 1/2` with `sup_x π_t(x) = t^α`. It works at the fixed threshold `η = 1/4`, with
  explicit `N_0(α)` and `b_0(α)` in the asymptotic theorem and an all-`N ≥ 2` corollary
  with a smaller constant. It does not match the `(log N)^{1/(1-α)}` factor of Theorem 1.8,
  does not formalize the `η → 0` dependence of the printed display, and the constant
  `b(α)` is not sharp.
- The printed normalization `c_t ≥ c_0 = 1` together with `φ(t) = t^α` is inconsistent at
  `t = 1`: a cycle vertex has two incident edges, so `π_1(x) ≥ 2` while `1^α = 1`. The
  repair is to set `φ(t) = 2t^α` at the paper's floor (or equivalently rescale to
  `c_t ≥ 1/2` with `φ(t) = t^α`), not a convenience to be dropped or generalized away.
  Never present the result as settling the paper's literal normalization; say "for the
  paper's chain under the normalization repair".
- No `sorry` and no non-standard axioms anywhere; the build must stay that way. Do not add
  axioms to `Conjectures.lean` or anywhere else.
- Keep the status and scope wording consistent across `README.md`, the module comment in
  `Conjectures.lean`, and `paper/main.tex`.

## Commands

- `lake exe cache get && make build` → `lake build`; must stay `sorry`-free and free of
  non-standard axioms.
- `make paper` → two LuaLaTeX passes over `paper/main.tex`. `wade.cls`, `lualatex-math`,
  and the Source Serif 4 / Roboto Mono fonts are vendored in `paper/`; no TeX installation
  beyond LuaLaTeX is needed. `paper/main.pdf` is tracked: rebuild and commit it with any
  source change.
- `python3 scripts/double_barbell_dp.py --alpha 0.5 --sizes 48 64 80 96` → deterministic
  pair-merging-time check (not Lean-extracted; self-checks included). Expected
  `T_mer(0, floor(N/2), 1/4) = 9121, 28559, 69738, 145071`, OLS log-log slope `3.9912`,
  prefactor spread `0.93%`. The script is stdlib-only and deterministic; keep both
  properties (CI runs it with plain `python3`).
- CI runs `lean-action` plus that Python regression guard, asserting slope in `(3.95, 4.05)`
  and prefactor spread `< 2%`. Keep it green and keep the pinned action SHAs pinned.
- Verify any Lean change with `make build`; a note change additionally needs `make paper`;
  a `scripts/` change needs the sweep above. Re-check that README numbers still match the
  script's output.

## Lean conventions

- All new Lean files use the module system: `module`, `public import`, `public section`.
  Declarations imported by other modules need `@[expose]` so their bodies can be unfolded.
- If you add `#eval` to a module file, it needs `meta import` for each module whose IR the
  interpreter must execute; `supportInterpreter` in the lakefile does not fix `lake env lean`.
- `CycleMergingSharpness/Lib/**` is reusable and must not import
  `CycleMergingSharpness/P25_EJP1456/**` or mention the paper's statement symbols
  (`Question_2_4_sharp`, `question_2_4_sharp`) or its scope choices. The double-barbell
  family itself belongs in Lib (`Lib/FinGraph/DoubleBarbell*`) and is reused by the paper
  layer. Paper modules import Lib, never the reverse. New reusable files go under the
  matching `Lib/Analysis`, `Lib/FinGraph` or `Lib/Probability` subdirectory.
- Keep imports tight (`Mathlib.Data.Sym.Sym2`, not `import Mathlib`).
- The double-barbell development is split by aspect (`DoubleBarbell`, `DoubleBarbellPotential`,
  `DoubleBarbellOccupation`, `DoubleBarbellAntipode`, `DoubleBarbellQuad`,
  `DoubleBarbellSmallN`). Add a new file for a new aspect instead of growing a catch-all.
- In Lean **doc comments**, math is `$A_N$`, `$T_{\mathrm{mer}}(\eta)$` (dollar-delimited);
  in the LaTeX note it is ordinary math mode. Module doc comments should name the paper
  result and the declaration they support.
- `Conjectures.lean` states `Question_2_4_sharp`, its supporting definitions, and the basic
  facts that make `MergesBy` a genuine total-variation threshold. It contains no axioms or
  `sorry`s and is imported at the root. Never add axioms there.

## Keeping the note and README in sync with the Lean proofs

`paper/main.tex` is the human-facing record of what has actually been formalized. A proved
Lean theorem the note does not mention is invisible to readers, and a stale claim is worse
than no claim at all.

- Whenever a paper-level definition, theorem or lemma is added, strengthened, weakened or
  renamed, update `paper/main.tex` in the same change: statement, scope caveats, proof
  sketch, and the Lean declaration it cites.
- The note hardcodes GitHub line anchors as `\codelink{...\#LNN}` into
  `Conjectures.lean`, `LowerBound.lean` and `Lib/FinGraph/DoubleBarbell.lean`. When you
  edit one of those files above a linked declaration, update every affected `#L...`
  number, then run `make paper` and check the links in `paper/main.pdf`.
- Keep the note's scope language identical to `Conjectures.lean`: paper-faithful floor
  `c_t ≥ 1` with `φ(t) = 2t^α` (Lean-internal `c_t ≥ 1/2`, `φ(t) = t^α`), fixed
  `η = 1/4`, polynomial exponent only, explicit `N_0(α)`/`b_0(α)` with all-`N ≥ 2`
  corollary, `b(α)` not sharp, `(log N)^{1/(1-α)}` factor of Theorem 1.8 and printed
  `log(1/η)` dependence not formalized.
- Keep `README.md` consistent with the note and the script: the main theorem name, the
  normalization, the four `T_mer` values, the slope, and the spread.
- `scripts/double_barbell_dp.py` is a deterministic pair-merging-time consistency check of
  the same chain (hand-transcribed, with self-checks), not part of the proof. If its
  defaults, sizes or output format change, update README, the note, and the CI assertions
  together.
- Verify note changes with `make paper` and inspect `paper/main.pdf`; verify README changes
  by following every path, declaration name and number they mention.

## Delegating to other agents

### `browse` CLI (browser chat: Gemini, Academia Co-Scientist)

- Check `browse status` first; open one named tab and keep its id for every call.
  `navigate` → `snapshot` → `fill`/`click` → `snapshot`/`wait_for` → `eval` for clipboard.
- To attach a local file, copy it into the browse file root
  (`/private/var/folders/.../T/opencode`) and upload by path; direct repo paths are outside
  the root. Use inline base64 only if copying is impossible.
- `navigator.clipboard.readText()` may require explicit user permission; `pbpaste` from the
  shell may be empty even when browser clipboard works.
- In Gemini's model picker, "Deeper analysis" is Neon; "Code & complex work" is Carbon.
  Capture long answers from the clipboard, normalize CRLF, and save verbatim with a
  provenance header.
- Academia Co-Scientist literature reviews are provisional: verify exact theorem
  numbers/quotes against the source PDF before relying on them.

### `agy` CLI (Antigravity)

- Single-shot, read-only delegation:
  `agy --model gemini-4-neon-low --print --print-timeout=600s --prompt "$(cat /path/to/prompt.md)"`
- Allow edits (default model for delegation):
  `agy --model gemini-4-hydrogen-medium --dangerously-skip-permissions --print --prompt "$(cat /path/to/prompt.md)"`
- In headless print mode, tool calls are auto-denied without
  `--dangerously-skip-permissions`. `--mode plan` is read-only and can block commands;
  prefer omitting it when the agent must verify by running builds.
- Put the full task context in a prompt file: repo state, exact file paths, constraints,
  verification commands, and "do not edit" when asking for advice. Always re-run
  `make build`/`make paper`/the Python check yourself afterward.

## Licensing

- Lean sources are Apache License 2.0 (`LICENSE`), matching mathlib.
- The technical note under `paper/` is CC BY 4.0 (`paper/LICENSE`).
- Vendored LaTeX packages and fonts keep their own licenses; see `THIRD-PARTY.md`.

## GitHub issue / PR sign-off

Any GitHub issue or pull request body written by OpenCode must end with the following
sign-off, placed **under a horizontal rule**:

```
---

_Written by OpenCode._
```
