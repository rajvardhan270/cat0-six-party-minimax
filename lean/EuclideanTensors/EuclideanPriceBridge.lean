import EuclideanTensors.CATZeroSubadditivity

/-!
# `[T3-Axiomatized-Interface]` Downstream Network Conversion Bridge

This module explicitly encapsulates OpenAI's unformalized Nov 24, 2026
`oai_379_euclidean_tensor.txt` theorems (`Thm 4.3` Hadamard spectral completion
and `Thm 12.1` fixed-motif wire-network conversion) inside an explicit Lean
structure `EuclideanPriceAxioms`, matching `Thm 12.1` (`L2733`) verbatim:

* `p_e` and `q_e` are **positive rational masses** (`r : ℚ`, `qᵢ : ℚ`, strictly positive).
* Consequently, rational plug-in constants (such as `135 / 71 < 31 / 16` or
  `216300 / 113759 ≈ 1.90138802` at `r = 1 / 3`) directly instantiate `Thm 12.1`
  AND OpenAI's Section 13 wire-network packing (`Lemma 13.2`, which fixes `r = 1 / 3`).
* The `r = 1` rational bound `28 / 15` is stated explicitly as a **standalone**
  `Theorem 12.1` fixed-motif conversion for equal rational demand masses `(1, 1)`,
  not as an unmodified Section 13 `r = 1/3` fair-bit packing instance.
-/

namespace EuclideanTensors

set_option linter.style.haveILetI false

noncomputable section

/-- Strictly positive rational supply masses normalized per group for OpenAI's 6-party motif
(`oai_379_euclidean_tensor.txt`, Eq. `(12.1)` & Lemma `12.2`, `L2733`: *"positive rational masses"*). -/
structure SixPartyWeights where
  q₁ : ℚ
  q₂ : ℚ
  q₃ : ℚ
  q₄ : ℚ
  hq₁ : 0 < q₁
  hq₂ : 0 < q₂
  hq₃ : 0 < q₃
  hq₄ : 0 < q₄

/-- `[T3-Axiomatized-Interface]` Encapsulation of the two unformalized theorems
from `oai_379_euclidean_tensor.txt`:
* `hadamard_cat0`: every spectral space embeds isometrically into a complete
  geodesic `CATZeroSpace` (`Thm 4.3` / `Cor 3.4`, after metric quotienting).
* `motif_conversion`: any `CAT(0)` energy inequality `(12.1)` with **positive rational
  masses** `(r, 1)` on `{AB, CD}` and `w.qᵢ` on `G₁ ∪ G₂` yields an ordinary-sum
  tensor conversion `W_D(b) = ∑_α (⊗_v L_{v,α}) W_S(c_α)` over any field `F` with
  energy constant `H'` for every `H' > H` (`Thm 12.1`, Eq. `(12.2)`). -/
structure EuclideanPriceAxioms where
  /-- Abstract Hadamard spectral-space type for 6-party wire pseudometrics (`Thm 4.3`). -/
  HadamardSpace : Type
  hadamard_cat0 : CATZeroSpace HadamardSpace
  /-- Conversion validity predicate (`Thm 12.1`, Eq. `(12.2)`): indexed by positive rational
  demand mass `r : ℚ` on `AB` (`1` on `CD`), rational supply weights `w`, and threshold `H' : ℝ`. -/
  SixPartyConversion : ℚ → SixPartyWeights → ℝ → Prop
  motif_conversion : ∀ {r : ℚ} (w : SixPartyWeights) {H H' : ℝ},
    0 < r → H < H' →
    (∀ A B C D M N : HadamardSpace,
      letI : MetricSpace HadamardSpace := hadamard_cat0.toMetricSpace
      (r : ℝ) * dist A B ^ 2 + dist C D ^ 2 ≤
        H * supplyEnergy (w.q₁ : ℝ) (w.q₂ : ℝ) (w.q₃ : ℝ) (w.q₄ : ℝ) A B C D M N) →
    SixPartyConversion r w H'

/-- `[T3]` General rational-parameter family feeding `Thm 12.1`:
for any rational `r > 0` and rational `s ∈ (0, 1)` with `1 - r s² > 0` and
`c₃ := 1 - α s (1 - s) > 0` (`α := 2r / (1 - r s²)`), yields valid rational
positive supply masses summing to `1 + r` and conversion rate `H' > (2 + α(1 - s + s²))/(1+r)`. -/
theorem t3_six_party_conversion_of_rat_param
    (ax : EuclideanPriceAxioms) {r s : ℚ} (hr : 0 < r) (hs0 : 0 < s) (hs1 : s < 1)
    (hden : 0 < 1 - r * s ^ 2)
    (hc3 : 0 < 1 - (2 * r / (1 - r * s ^ 2)) * s * (1 - s))
    {H' : ℝ}
    (hH' : (((2 * r / (1 - r * s ^ 2)) * (1 - s) +
             (2 * r / (1 - r * s ^ 2)) * s +
             (1 - (2 * r / (1 - r * s ^ 2)) * s * (1 - s)) + 1) / (1 + r) : ℚ) < H') :
    let α : ℚ := 2 * r / (1 - r * s ^ 2)
    let c₁ : ℚ := α * (1 - s)
    let c₂ : ℚ := α * s
    let c₃ : ℚ := 1 - α * s * (1 - s)
    let H : ℚ := (c₁ + c₂ + c₃ + 1) / (1 + r)
    have hα : 0 < α := div_pos (mul_pos (by norm_num) hr) hden
    have hH : 0 < H := by positivity
    let w : SixPartyWeights :=
      ⟨c₁ / H, c₂ / H, c₃ / H, 1 / H,
       div_pos (mul_pos hα (sub_pos.mpr hs1)) hH,
       div_pos (mul_pos hα hs0) hH,
       div_pos hc3 hH,
       div_pos one_pos hH⟩
    ax.SixPartyConversion r w H' := by
  intro α c₁ c₂ c₃ H hα hH w
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs0R : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0.le
  have hs1R : (s : ℝ) ≤ 1 := by exact_mod_cast hs1.le
  have hαR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have h_cs : (α : ℝ) * (1 - (r : ℝ) * (s : ℝ) ^ 2) = 2 * (r : ℝ) := by
    have hq : α * (1 - r * s ^ 2) = 2 * r := by
      dsimp only [α]
      exact div_mul_cancel₀ _ hden.ne'
    exact_mod_cast hq
  refine ax.motif_conversion w hr hH' ?_
  intro A B C D M N
  letI : MetricSpace ax.HadamardSpace := ax.hadamard_cat0.toMetricSpace
  have hcat := cat0_six_party_of_param ax.hadamard_cat0 A B C D M N hrR hs0R hs1R hαR h_cs
  have heq : ((H : ℚ) : ℝ) * supplyEnergy (w.q₁ : ℝ) (w.q₂ : ℝ) (w.q₃ : ℝ) (w.q₄ : ℝ) A B C D M N =
      supplyEnergy ((α : ℝ) * (1 - (s : ℝ))) ((α : ℝ) * (s : ℝ))
        (1 - (α : ℝ) * (s : ℝ) * (1 - (s : ℝ))) 1 A B C D M N := by
    have hne : H ≠ 0 := hH.ne'
    have h1 : (H : ℝ) * (w.q₁ : ℝ) = (α : ℝ) * (1 - (s : ℝ)) := by
      exact_mod_cast (mul_div_cancel₀ c₁ hne)
    have h2 : (H : ℝ) * (w.q₂ : ℝ) = (α : ℝ) * (s : ℝ) := by
      exact_mod_cast (mul_div_cancel₀ c₂ hne)
    have h3 : (H : ℝ) * (w.q₃ : ℝ) = 1 - (α : ℝ) * (s : ℝ) * (1 - (s : ℝ)) := by
      exact_mod_cast (mul_div_cancel₀ c₃ hne)
    have h4 : (H : ℝ) * (w.q₄ : ℝ) = 1 := by
      exact_mod_cast (mul_div_cancel₀ (1 : ℚ) hne)
    unfold supplyEnergy
    rw [← h3, ← h1, ← h2, ← h4]
    ring
  rw [heq]
  exact hcat

/-- `[T3]` Corollary plugging our tightened rational constant `135 / 71 < 31 / 16` into
OpenAI `Theorem 12.1` at `r = 1 / 3` (`s = 2 / 5`). Because `r = 1 / 3` matches OpenAI's
`1/2` thick-thin fair-coin packing (`Section 13`, `Lemma 13.2`), any `H' ∈ (135 / 71, 31 / 16]`
directly replaces `31 / 16` in the wire-network compression chain. -/
theorem t3_six_party_conversion_rat_one_third
    (ax : EuclideanPriceAxioms) {H' : ℝ} (hH' : (135 : ℝ) / 71 < H') :
    let w : SixPartyWeights := ⟨2 / 9, 4 / 27, 59 / 135, 71 / 135,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
    ax.SixPartyConversion (1 / 3) w H' := by
  intro w
  refine ax.motif_conversion w (by norm_num) hH' ?_
  intro A B C D M N
  have h := (cat0_six_party_rat_one_third ax.hadamard_cat0 A B C D M N).2.2
  dsimp only [w]
  push_cast
  exact h

/-- `[T3]` Near-optimal rational specialization at `r = 1 / 3` (`s = 79 / 200`):
positive rational weights give `H = 216300 / 113759 ≈ 1.90138802`, within `2.1e-7`
of `H*(1/3) = (4 + √13)/4`, compatible with Section 13 (`r = 1 / 3`). -/
theorem t3_six_party_conversion_near_opt_one_third
    (ax : EuclideanPriceAxioms) {H' : ℝ} (hH' : ((216300 : ℚ) / 113759 : ℝ) < H') :
    let w : SixPartyWeights := ⟨484 / 2163, 316 / 2163, 31547 / 72100, 113759 / 216300,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
    ax.SixPartyConversion (1 / 3) w H' := by
  intro w
  refine ax.motif_conversion w (by norm_num) hH' ?_
  intro A B C D M N
  letI : MetricSpace ax.HadamardSpace := ax.hadamard_cat0.toMetricSpace
  have hmain := cat0_six_party_of_param ax.hadamard_cat0 A B C D M N
    (r := (1 / 3 : ℝ)) (s := (79 / 200 : ℝ)) (α := (80000 / 113759 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : (216300 / 113759 : ℝ) *
      supplyEnergy (484 / 2163) (316 / 2163) (31547 / 72100) (113759 / 216300) A B C D M N =
      supplyEnergy ((80000 / 113759 : ℝ) * (1 - 79 / 200)) ((80000 / 113759 : ℝ) * (79 / 200))
        (1 - (80000 / 113759 : ℝ) * (79 / 200) * (1 - 79 / 200)) 1 A B C D M N := by
    unfold supplyEnergy
    ring
  dsimp only [w]
  push_cast
  rw [heq]
  exact hmain

/-- `[T3]` **Standalone `Theorem 12.1` Fixed-Motif Corollary at `r = 1` (`28 / 15`)**:
For the equal-weight demand pair `(1, 1)` (`r = 1`, `s = 1 / 4`), positive rational weights
`(6/7, 2/7, 9/28, 15/28)` give `Theorem 12.1` conversion energy rate `H' > 28 / 15`.
*(Scope note per Section 13 audit: OpenAI's unmodified Section 13 fair-coin packing
`Lemma 13.2` locks `r = 1 / 3`; applying `r = 1` downstream in Section 13 would require
an asymmetric packing thickness `t = 1 / √2` rather than `t = 1 / 2`.)* -/
theorem t3_six_party_conversion_rat_one_standalone
    (ax : EuclideanPriceAxioms) {H' : ℝ} (hH' : (28 : ℝ) / 15 < H') :
    let w : SixPartyWeights := ⟨6 / 7, 2 / 7, 9 / 28, 15 / 28,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
    ax.SixPartyConversion 1 w H' := by
  intro w
  refine ax.motif_conversion w (by norm_num) hH' ?_
  intro A B C D M N
  have h := (cat0_six_party_rat_one ax.hadamard_cat0 A B C D M N).2
  dsimp only [w]
  push_cast
  rw [one_mul]
  exact h

end

end EuclideanTensors
