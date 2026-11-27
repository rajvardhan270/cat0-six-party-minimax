# Sharp Six-Party CAT(0) Sub-Additivity (`euclidean-tensors`)

This repository contains a Lean 4 formalization of the exact minimax constant $H^*(r) = 1 + \frac{\sqrt{r^2 + r + 1}}{1 + r}$ for the six-party $\mathrm{CAT}(0)$ wire-switching inequality of OpenAI (*Euclidean geometry in the asymptotic spectrum of tensors*, November 24, 2026, `https://github.com/openai/math`, Lemma 12.2). At $r = 1/3$, it lowers the constant from $31/16 = 1.9375$ to $(4+\sqrt{13})/4 \approx 1.901388$ (rational instantiations $135/71$ and $216300/113759$), reaches the global minimum $(2+\sqrt{3})/2 \approx 1.866025$ (rational $28/15$) at $r = 1$, and establishes equality via an explicit six-point configuration in $\mathbb{R}^2$. All metric geometry claims are unconditional in Lean (`[T1]`), while downstream tensor-network conversion statements are isolated behind an explicit rational-mass interface `EuclideanPriceAxioms` (`[T3]`).

## Quick-Start Verification

### Standard `lake build`
From `lean/` (Lean `4.33.0-rc2`, Mathlib rev `51e6992efd06126df61a496bebf8f49482a4e129`):

```sh
cd lean
lake exe cache get && lake build EuclideanTensors && lake env lean EuclideanTensors.lean
```

`lake env lean EuclideanTensors.lean` checks the axiom dependencies for every theorem (expected: strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero warnings).

### Optional Local-Dev Shortcut (`lean/build.ps1`)
In a local checkout that already has a prebuilt Mathlib cache under `../../graph-spectrum/lean/.lake/packages`, you can skip downloading Mathlib and build directly from PowerShell inside `lean/`:

```powershell
powershell -ExecutionPolicy Bypass -File .\build.ps1
```

This compiles `CATZeroSubadditivity.lean`, `EuclideanPriceBridge.lean`, and `EuclideanTensors.lean` into `.lake/build/lib/lean/` (reading Mathlib `.olean`s read-only via `LEAN_PATH` from `../../graph-spectrum/lean/.lake/packages`) and runs `#print axioms` on all 18 exported declarations.

## File Map

- **Lean 4 Formalization (`lean/`):**
  - [lean/EuclideanTensors/CATZeroSubadditivity.lean](lean/EuclideanTensors/CATZeroSubadditivity.lean) — `[T1]` `CATZeroSpace`, `realInnerCATZeroSpace`, `cat0_six_party_sharp`, rational specializations (`135/71`, `28/15`), matching $\mathbb{R}^2$ lower-bound witnesses (`euclidean_six_party_lower_bound`, `euclidean_fin2_lower_bound`), $k=4$ packability isolation, and Euclidean vs. metric Fermat–Torricelli bounds.
  - [lean/EuclideanTensors/EuclideanPriceBridge.lean](lean/EuclideanTensors/EuclideanPriceBridge.lean) — `[T3]` explicit `EuclideanPriceAxioms` interface and rational-mass `Theorem 12.1` conversion corollaries.
  - [lean/EuclideanTensors.lean](lean/EuclideanTensors.lean) — root imports and `#print axioms` audit suite.
  - [lean/build.ps1](lean/build.ps1), [lean/lakefile.toml](lean/lakefile.toml), [lean/lean-toolchain](lean/lean-toolchain) — build and toolchain configuration.
- **Publication & Referee Package (`release/`):**
  - [release/paper.tex](release/paper.tex) & [release/paper.md](release/paper.md) — short mathematical note covering setup, proof method, obstructions, `[T3]` corollary, and provenance.
  - [release/AUDIT_LOG.md](release/AUDIT_LOG.md) — line-by-line referee audit against OpenAI's preprint plus verbatim `BUILD_SUCCESS` and `#print axioms` output.
- **Background Experiments (`experiments/` & `lit/`):**
  - [lit/LIVE_PULSE.md](lit/LIVE_PULSE.md), [experiments/SELECTION_SCORECARD.md](experiments/SELECTION_SCORECARD.md), [RUN1_REPORT.md](RUN1_REPORT.md), and Python discovery scripts (`experiments/frontier_{a,b,c,d}_*.py`).
