# Adversarial Referee Audit Log (`euclidean-tensors`)

**Target commit / toolchain:** Lean `4.33.0-rc2` (`d8b18978322de05a8f3dba51ef03cf5461676c17`), Mathlib rev `51e6992efd06126df61a496bebf8f49482a4e129`  
**Reference manuscript:** OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint, November 24, 2026 (`https://github.com/openai/math`: Corollary 3.4, Theorem 4.3, Lemma 4.4, Theorem 12.1, Lemma 12.2, Sections 13.2–13.3).  
**Audited Lean files:**
- [lean/EuclideanTensors/CATZeroSubadditivity.lean](../lean/EuclideanTensors/CATZeroSubadditivity.lean) (`[T1]`)
- [lean/EuclideanTensors/EuclideanPriceBridge.lean](../lean/EuclideanTensors/EuclideanPriceBridge.lean) (`[T3]`)
- [lean/EuclideanTensors.lean](../lean/EuclideanTensors.lean)

---

## Line-by-Line Audit Table

| Item | Scope & Target Declarations | Audit Check Against Reference | Initial Finding | Action Taken | Final Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **1. Definition Fidelity** | `CATZeroSpace`, `CATZeroSpace.midpoint_sq_le`, `realInnerCATZeroSpace` (`CATZeroSubadditivity.lean` L44–100) | Check `(4.4)` and `(3.4)` in OpenAI (`Corollary 3.4`, `Lemma 4.4`). `seg_dist_sq_le` matches `(4.4)` verbatim for all `0 ≤ s ≤ 1`; `seg_convex_left` is the `a = c` specialization of `(3.4)`. `midpoint_sq_le` specializes `s = 1/2` to `(4.3)`. `realInnerCATZeroSpace` proves both directly for any `[InnerProductSpace ℝ E]` via `norm_add_sq_real` / `norm_sub_sq_real` with no shortcuts. | No hidden hypotheses; `extends MetricSpace X` applies after standard metric quotienting (`Section 2.2`) for pseudometrics. | Documented metric quotienting clearly. | **PASS** |
| **2. Verbatim Match to `Lemma 12.2`** | `supplyEnergy`, `HStar`, `cat0_six_party_of_param`, `cat0_six_party_sharp`, `cat0_six_party_rat_one_third`, `cat0_six_party_rat_one` (`L103–337`) | Compare against `Lemma 12.2`: `G₁ = {AC, AM, CM, DN}`, `G₂ = {BC, BN, CN, DM}`, demands `AB` (mass `r`), `CD` (mass `1`), paired supply weights summing to `1 + r` on each group, inequality `r * AB^2 + CD^2 ≤ H * ∑ q_e d_e^2`. | Exact algebraic match; unused hypothesis `_hc3` was sitting in `cat0_six_party_of_param`. | Removed unused `_hc3` parameter from `cat0_six_party_of_param` and updated call sites. | **FIXED & PASS** |
| **3. Critical Audit: Rational Masses & `r = 1` vs `r = 1/3` in `Thm 12.1` / `Sec 13`** | `SixPartyWeights`, `EuclideanPriceAxioms`, `t3_six_party_conversion_*` (`EuclideanPriceBridge.lean` L1–165) | `Theorem 12.1` explicitly assumes **positive rational masses** `p_e, q_e`. Moreover, `Sections 13.2–13.3` fix `r = 1/3` via fair `1/2` thick/thin endpoint coloring (`K/4` vs `Q = 3K/4`). | **Two overclaims detected:** (i) `SixPartyWeights` allowed arbitrary `0 ≤ qᵢ : ℝ`, and `t3_six_party_conversion_sharp` plugged irrational weights into `Thm 12.1`; (ii) `t3_six_party_conversion_rat_one` implied unmodified Section 13 compatibility at `r = 1`. | (i) Changed `SixPartyWeights` to `q₁ q₂ q₃ q₄ : ℚ` with `0 < qᵢ`, and `r : ℚ` with `0 < r`; replaced `t3_six_party_conversion_sharp` by rational family `t3_six_party_conversion_of_rat_param` + `t3_six_party_conversion_near_opt_one_third` (`216300 / 113759`). (ii) Renamed `t3_six_party_conversion_rat_one` to `t3_six_party_conversion_rat_one_standalone` and explicitly restricted its scope to standalone `Thm 12.1` (noting `Sec 13` locks `r = 1/3`). | **FIXED & PASS** |
| **4. Planar Witness Non-Vacuity** | `euclidean_six_party_lower_bound`, `euclidean_six_party_lower_bound_one`, `euclidean_fin2_lower_bound`, `euclidean_fin2_lower_bound_one` (`L361–676`) | Verify `1 < L`, `s^2 < L`, `2s < L`, `0 < s < 1`, distinctness/positivity of `supplyEnergy`, and existence of `(e₀, e₁)` in an actual type. | `euclidean_six_party_lower_bound_one` lacked explicit `0 < supplyEnergy 1 1 1 1`, and no concrete type instantiated `(e₀, e₁)` in Lean. | Added `0 < supplyEnergy 1 1 1 1 A B C D M N` to `euclidean_six_party_lower_bound_one` (`8 - 4√3 > 0`) and added `euclidean_fin2_lower_bound` + `euclidean_fin2_lower_bound_one` directly on `EuclideanSpace ℝ (Fin 2)`. | **FIXED & PASS** |
| **5. Fermat–Torricelli & `k = 4` Packability** | `cat0_four_party_unconstrained`, `four_party_packable_no_d_edges`, `euclidean_equilateral_fermat_torricelli`, `metric_equilateral_fermat_torricelli` (`L680–893`) | Verify exact separation assumptions on `Fin 4` and distinction between Euclidean (`≥ 1`, `≥ √3`) and arbitrary metric/CAT(0) (`≥ 3/4`, `≥ 3/2`). | Leading `_` on used hypotheses `_hAB.._hBD` in `four_party_packable_no_d_edges`; docstring needed sharper statement of how layout separation isolates `D`. | Cleaned parameter names (`hAB..hBD`) and updated docstring explicitly tying block separation in `Lem 13.2` to zero incident edges at `D`. | **FIXED & PASS** |
| **6. Clean Build & Axiom Audit** | `lean/build.ps1`, `CATZeroSubadditivity.lean`, `EuclideanPriceBridge.lean`, `EuclideanTensors.lean` | Must compile after final edits with 0 errors, 0 warnings, 0 `sorry`, and strictly `[propext, Classical.choice, Quot.sound]`. | Verified after final edit (`BUILD_SUCCESS`, exit code `0`). | None remaining. | **PASS** |

---

## Verbatim Final Build & `#print axioms` Output

Executed after the last edit (`task-2025`, exit code `0`):

```text
[1/3] Compiling EuclideanTensors/CATZeroSubadditivity.lean...
[2/3] Compiling EuclideanTensors/EuclideanPriceBridge.lean...
[3/3] Checking EuclideanTensors.lean & printing axioms...
'EuclideanTensors.realInnerCATZeroSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.cat0_six_party_of_param' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.cat0_six_party_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.cat0_six_party_rat_one_third' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.cat0_six_party_opt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.cat0_six_party_rat_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.euclidean_six_party_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.euclidean_six_party_lower_bound_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.euclidean_fin2_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.euclidean_fin2_lower_bound_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.cat0_four_party_unconstrained' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.four_party_packable_no_d_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.euclidean_equilateral_fermat_torricelli' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.metric_equilateral_fermat_torricelli' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.t3_six_party_conversion_of_rat_param' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.t3_six_party_conversion_rat_one_third' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.t3_six_party_conversion_near_opt_one_third' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanTensors.t3_six_party_conversion_rat_one_standalone' depends on axioms: [propext, Classical.choice, Quot.sound]
BUILD_SUCCESS
```
