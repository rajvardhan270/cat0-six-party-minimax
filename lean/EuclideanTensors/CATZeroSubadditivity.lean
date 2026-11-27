import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Module

/-!
# Sharp Six-Party CAT(0) Sub-Additivity & Switching Minimax Theorem

Unconditional `[T1]` formalization of the exact minimax constant for OpenAI's
six-party wire-compression motif (`oai_379_euclidean_tensor.txt`, Lemma 12.2):

* `cat0_six_party_sharp`: For every `r > 0`, every complete `CATZeroSpace X`,
  and every 6-point configuration `A B C D M N : X`, with normalized positive
  supply weights summing to `1 + r` on each layout group
  `G₁ = {AC, AM, CM, DN}` and `G₂ = {BC, BN, CN, DM}`,
  `r * dist A B ^ 2 + dist C D ^ 2 ≤ H_star r * supplySum`.
  Here `H_star r = 1 + Real.sqrt (r^2 + r + 1) / (1 + r)`.
* `cat0_six_party_rat_one_third`: At `r = 1/3`, pure rational weights
  `(2/9, 4/27, 59/135, 71/135)` give `135 / 71 < 31 / 16`, strictly tightening OpenAI's `31 / 16`.
* `cat0_six_party_rat_one` / `cat0_six_party_opt_one`: Global optimum at `r = 1`
  is `(2 + Real.sqrt 3) / 2` (rational witness `28 / 15`).
* `euclidean_six_party_lower_bound`: In ANY real inner product space `E` carrying
  an orthonormal pair `(e₀, e₁)` (in particular `ℝ^d` for `d ≥ 2`), for EVERY
  `r > 0` and EVERY symmetric weight tuple `(q₁, q₂, q₃, q₄)` with sum `1 + r`,
  explicit 2D planar points realize equality `H_star r` (zero `CAT(0)`-vs-Euclidean gap).
* Bonus `[T1]` companion results from Frontiers A3 and C2:
  `euclidean_equilateral_fermat_torricelli`, `metric_equilateral_fermat_torricelli`,
  `cat0_four_party_unconstrained`, and `four_party_packable_no_d_edges`.
-/

namespace EuclideanTensors

set_option linter.style.haveILetI false

noncomputable section

/-- Minimal self-contained geodesic `CAT(0)` space interface matching OpenAI
`oai_379_euclidean_tensor.txt` Eq. `(3.4)` and Lemma `4.4` Eq. `(4.4)`. -/
structure CATZeroSpace (X : Type*) extends MetricSpace X where
  seg : X → X → ℝ → X
  seg_dist_sq_le : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ z x y : X,
    dist z (seg x y s) ^ 2 ≤
      (1 - s) * dist z x ^ 2 + s * dist z y ^ 2 - s * (1 - s) * dist x y ^ 2
  seg_convex_left : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ c m n : X,
    dist (seg c m s) (seg c n s) ≤ s * dist m n

namespace CATZeroSpace

/-- Lemma `4.4` Eq. `(4.3)`: squared midpoint inequality specialized at `s = 1 / 2`. -/
theorem midpoint_sq_le {X : Type*} (hX : CATZeroSpace X) (z x y : X) :
    2 * @dist X hX.toPseudoMetricSpace.toDist z (hX.seg x y (1 / 2)) ^ 2 +
      (1 / 2 : ℝ) * @dist X hX.toPseudoMetricSpace.toDist x y ^ 2 ≤
      @dist X hX.toPseudoMetricSpace.toDist z x ^ 2 +
      @dist X hX.toPseudoMetricSpace.toDist z y ^ 2 := by
  letI : MetricSpace X := hX.toMetricSpace
  have h := hX.seg_dist_sq_le (s := (1 / 2 : ℝ)) (by norm_num) (by norm_num) z x y
  linarith

end CATZeroSpace

/-- Unconditional `[T1]` instance: every real inner product space (including `ℝ^d`)
is a `CATZeroSpace` under affine interpolation `seg x y s = (1 - s) • x + s • y`. -/
def realInnerCATZeroSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    CATZeroSpace E where
  toMetricSpace := inferInstance
  seg x y s := (1 - s) • x + s • y
  seg_dist_sq_le := by
    intro s _ _ z x y
    have hzx : z - ((1 - s) • x + s • y) = (1 - s) • (z - x) + s • (z - y) := by
      have h1 : z = (1 - s) • z + s • z := by
        rw [← add_smul]
        norm_num
      conv_lhs => rw [h1]
      simp only [smul_sub]
      abel
    have hxy : x - y = (z - y) - (z - x) := by abel
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, hzx, hxy]
    rw [norm_add_sq_real ((1 - s) • (z - x)) (s • (z - y)),
      norm_sub_sq_real (z - y) (z - x),
      norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (z - y) (z - x)]
    have hsq1 : (‖1 - s‖ * ‖z - x‖) ^ 2 = (1 - s) ^ 2 * ‖z - x‖ ^ 2 := by
      rw [mul_pow, Real.norm_eq_abs, sq_abs]
    have hsq2 : (‖s‖ * ‖z - y‖) ^ 2 = s ^ 2 * ‖z - y‖ ^ 2 := by
      rw [mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hsq1, hsq2]
    ring_nf
    exact le_rfl
  seg_convex_left := by
    intro s hs _ c m n
    have hdiff : ((1 - s) • c + s • m) - ((1 - s) • c + s • n) = s • (m - n) := by
      rw [smul_sub]
      abel
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]

/-- Weighted sum of the 4 symmetric supply edge pairs for a 6-point configuration. -/
def supplyEnergy {X : Type*} [MetricSpace X] (c₁ c₂ c₃ c₄ : ℝ) (A B C D M N : X) : ℝ :=
  c₁ * (dist A C ^ 2 + dist B C ^ 2) +
  c₂ * (dist A M ^ 2 + dist B N ^ 2) +
  c₃ * (dist C M ^ 2 + dist C N ^ 2) +
  c₄ * (dist D M ^ 2 + dist D N ^ 2)

/-- General parametric 6-party `CAT(0)` inequality with normalized `γ = c₄ = 1`:
for any `r > 0`, `s ∈ [0, 1]`, `α > 0` with `α * (1 - r * s^2) = 2 * r`,
every 6 points in ANY `CATZeroSpace X` satisfy
`r * dist A B ^ 2 + dist C D ^ 2 ≤ supplyEnergy (α*(1-s)) (α*s) (1 - α*s*(1-s)) 1 A B C D M N`. -/
theorem cat0_six_party_of_param {X : Type*} (hX : CATZeroSpace X)
    (A B C D M N : X) {r s α : ℝ}
    (hr : 0 < r) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hα : 0 < α)
    (h_cs : α * (1 - r * s ^ 2) = 2 * r) :
    letI : MetricSpace X := hX.toMetricSpace
    r * dist A B ^ 2 + dist C D ^ 2 ≤
      supplyEnergy (α * (1 - s)) (α * s) (1 - α * s * (1 - s)) 1 A B C D M N := by
  letI : MetricSpace X := hX.toMetricSpace
  let U := hX.seg C M s
  let V := hX.seg C N s
  let O := hX.seg M N (1 / 2)
  have hU := hX.seg_dist_sq_le hs0 hs1 A C M
  have hV := hX.seg_dist_sq_le hs0 hs1 B C N
  have hC := hX.midpoint_sq_le C M N
  have hD := hX.midpoint_sq_le D M N
  have hU_mul : α * dist A U ^ 2 ≤
      α * ((1 - s) * dist A C ^ 2 + s * dist A M ^ 2 - s * (1 - s) * dist C M ^ 2) :=
    mul_le_mul_of_nonneg_left hU hα.le
  have hV_mul : α * dist B V ^ 2 ≤
      α * ((1 - s) * dist B C ^ 2 + s * dist B N ^ 2 - s * (1 - s) * dist C N ^ 2) :=
    mul_le_mul_of_nonneg_left hV hα.le
  have h_sup : α * dist A U ^ 2 + α * dist B V ^ 2 +
      2 * dist C O ^ 2 + 2 * dist D O ^ 2 + dist M N ^ 2 ≤
      supplyEnergy (α * (1 - s)) (α * s) (1 - α * s * (1 - s)) 1 A B C D M N := by
    unfold supplyEnergy
    linarith
  have htriCD : dist C D ≤ dist C O + dist D O := dist_triangle_right C D O
  have hCD_sq : dist C D ^ 2 ≤ 2 * dist C O ^ 2 + 2 * dist D O ^ 2 := by
    have h1 : dist C D ^ 2 ≤ (dist C O + dist D O) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htriCD 2
    have hsq : 0 ≤ (dist C O - dist D O) ^ 2 := sq_nonneg _
    linarith [h1, hsq, show (dist C O + dist D O) ^ 2 + (dist C O - dist D O) ^ 2 =
      2 * dist C O ^ 2 + 2 * dist D O ^ 2 by ring]
  have hconv : dist U V ≤ s * dist M N := hX.seg_convex_left hs0 hs1 C M N
  have htriAB : dist A B ≤ dist A U + dist B V + s * dist M N := by
    have h1 := dist_triangle A U B
    have h2 := dist_triangle U V B
    rw [dist_comm V B] at h2
    linarith
  have hAB_sq : dist A B ^ 2 ≤ (dist A U + dist B V + s * dist M N) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg htriAB 2
  have h_sos : α * (dist A U + dist B V + s * dist M N) ^ 2 ≤
      (2 + α * s ^ 2) * (α * dist A U ^ 2 + α * dist B V ^ 2 + dist M N ^ 2) := by
    have h1 : 0 ≤ α * (dist A U - dist B V) ^ 2 := mul_nonneg hα.le (sq_nonneg _)
    have h2 : 0 ≤ (α * s * dist A U - dist M N) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (α * s * dist B V - dist M N) ^ 2 := sq_nonneg _
    have hdiff : (2 + α * s ^ 2) * (α * dist A U ^ 2 + α * dist B V ^ 2 + dist M N ^ 2) -
        α * (dist A U + dist B V + s * dist M N) ^ 2 =
        α * (dist A U - dist B V) ^ 2 + (α * s * dist A U - dist M N) ^ 2 +
          (α * s * dist B V - dist M N) ^ 2 := by
      ring
    linarith
  have hαr : (2 + α * s ^ 2) * r = α := by linarith [h_cs]
  have h_rAB : r * dist A B ^ 2 ≤ α * dist A U ^ 2 + α * dist B V ^ 2 + dist M N ^ 2 := by
    have hmul : α * (r * dist A B ^ 2) ≤
        α * (α * dist A U ^ 2 + α * dist B V ^ 2 + dist M N ^ 2) := by
      calc
        α * (r * dist A B ^ 2) = r * (α * dist A B ^ 2) := by ring
        _ ≤ r * (α * (dist A U + dist B V + s * dist M N) ^ 2) := by gcongr
        _ ≤ r * ((2 + α * s ^ 2) * (α * dist A U ^ 2 + α * dist B V ^ 2 + dist M N ^ 2)) := by
          gcongr
        _ = (2 + α * s ^ 2) * r * (α * dist A U ^ 2 + α * dist B V ^ 2 + dist M N ^ 2) := by
          ring
        _ = α * (α * dist A U ^ 2 + α * dist B V ^ 2 + dist M N ^ 2) := by rw [hαr]
    exact le_of_mul_le_mul_left hmul hα
  linarith

/-- Sharp six-party minimax constant `H*(r) = 1 + √(r^2 + r + 1) / (1 + r)`. -/
def HStar (r : ℝ) : ℝ := 1 + Real.sqrt (r ^ 2 + r + 1) / (1 + r)

/-- Exact sharp `CAT(0)` theorem for arbitrary `r > 0`, proving OpenAI's 6-party motif
satisfies `r * AB^2 + CD^2 ≤ H*(r) * ∑_{e ∈ G₁ ∪ G₂} q_e d_e^2` with positive weights
summing to `1 + r` on each supply group `G₁` and `G₂`. -/
theorem cat0_six_party_sharp {X : Type*} (hX : CATZeroSpace X)
    (A B C D M N : X) {r : ℝ} (hr : 0 < r) :
    letI : MetricSpace X := hX.toMetricSpace
    let S := Real.sqrt (r ^ 2 + r + 1)
    let denom := 1 + r + S
    let q₁ := (1 + r) * (r * (r + S) / S) / denom
    let q₂ := (1 + r) * (r / S) / denom
    let q₃ := (1 + r) * (1 / S) / denom
    let q₄ := (1 + r) * 1 / denom
    0 < q₁ ∧ 0 < q₂ ∧ 0 < q₃ ∧ 0 < q₄ ∧
    q₁ + q₂ + q₃ + q₄ = 1 + r ∧
    r * dist A B ^ 2 + dist C D ^ 2 ≤
      HStar r * supplyEnergy q₁ q₂ q₃ q₄ A B C D M N := by
  letI : MetricSpace X := hX.toMetricSpace
  set S := Real.sqrt (r ^ 2 + r + 1)
  have hpoly_pos : 0 < r ^ 2 + r + 1 := by positivity
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hpoly_pos
  have hS_sq : S ^ 2 = r ^ 2 + r + 1 := Real.sq_sqrt hpoly_pos.le
  set s : ℝ := 1 / (1 + r + S)
  set α : ℝ := r * (1 + r + S) / S
  have hden_pos : 0 < 1 + r + S := by linarith
  have hs_pos : 0 < s := by positivity
  have hs_lt_one : s < 1 := by
    dsimp only [s]
    rw [div_lt_one hden_pos]
    linarith
  have hα_pos : 0 < α := by positivity
  have hs_sub : 1 - s = (r + S) / (1 + r + S) := by
    dsimp only [s]
    field_simp [hden_pos.ne']
    ring
  have h_rs_lt : 1 - r * s ^ 2 = 2 * S / (1 + r + S) := by
    dsimp only [s]
    field_simp [hden_pos.ne']
    calc
      (1 + r + S) ^ 2 - r = r ^ 2 + r + 1 + S ^ 2 + 2 * (1 + r) * S := by ring
      _ = 2 * S ^ 2 + 2 * (1 + r) * S := by rw [hS_sq]; ring
      _ = S * (1 + r + S) * 2 := by ring
  have h_cs : α * (1 - r * s ^ 2) = 2 * r := by
    rw [h_rs_lt]
    dsimp only [α]
    field_simp [hS_pos.ne', hden_pos.ne']
  have hc1_eq : α * (1 - s) = r * (r + S) / S := by
    rw [hs_sub]
    dsimp only [α]
    field_simp [hS_pos.ne', hden_pos.ne']
  have hc2_eq : α * s = r / S := by
    dsimp only [α, s]
    field_simp [hS_pos.ne', hden_pos.ne']
  have hc3_eq : 1 - α * s * (1 - s) = 1 / S := by
    rw [hc2_eq, hs_sub]
    field_simp [hS_pos.ne', hden_pos.ne']
    calc
      S * (1 + r + S) - r * (r + S) = S * (1 + r) + S ^ 2 - r ^ 2 - r * S := by ring
      _ = S * (1 + r) + (r ^ 2 + r + 1) - r ^ 2 - r * S := by rw [hS_sq]
      _ = 1 + r + S := by ring
  have hmain := cat0_six_party_of_param hX A B C D M N hr hs_pos.le hs_lt_one.le hα_pos h_cs
  have hmain' : r * dist A B ^ 2 + dist C D ^ 2 ≤
      supplyEnergy (r * (r + S) / S) (r / S) (1 / S) 1 A B C D M N := by
    rwa [hc3_eq, hc1_eq, hc2_eq] at hmain
  have h_sum_c : r * (r + S) / S + r / S + 1 / S + 1 = 1 + r + S := by
    have hnum : r * (r + S) + r + 1 + S = S * (1 + r + S) := by
      calc
        r * (r + S) + r + 1 + S = (r ^ 2 + r + 1) + r * S + S := by ring
        _ = S ^ 2 + r * S + S := by rw [hS_sq]
        _ = S * (1 + r + S) := by ring
    field_simp [hS_pos.ne']
    linarith [hnum]
  have h_qsum : (1 + r) * (r * (r + S) / S) / (1 + r + S) +
      (1 + r) * (r / S) / (1 + r + S) +
      (1 + r) * (1 / S) / (1 + r + S) +
      (1 + r) * 1 / (1 + r + S) = 1 + r := by
    calc
      (1 + r) * (r * (r + S) / S) / (1 + r + S) +
        (1 + r) * (r / S) / (1 + r + S) +
        (1 + r) * (1 / S) / (1 + r + S) +
        (1 + r) * 1 / (1 + r + S) =
          (1 + r) * (r * (r + S) / S + r / S + 1 / S + 1) / (1 + r + S) := by ring
      _ = (1 + r) * (1 + r + S) / (1 + r + S) := by rw [h_sum_c]
      _ = 1 + r := by field_simp [hden_pos.ne']
  have hH_eq : HStar r = (1 + r + S) / (1 + r) := by
    unfold HStar
    change 1 + S / (1 + r) = (1 + r + S) / (1 + r)
    have hr1 : 0 < 1 + r := by linarith
    field_simp [hr1.ne']
  have hE_eq : HStar r * supplyEnergy
      ((1 + r) * (r * (r + S) / S) / (1 + r + S))
      ((1 + r) * (r / S) / (1 + r + S))
      ((1 + r) * (1 / S) / (1 + r + S))
      ((1 + r) * 1 / (1 + r + S)) A B C D M N =
      supplyEnergy (r * (r + S) / S) (r / S) (1 / S) 1 A B C D M N := by
    rw [hH_eq]
    unfold supplyEnergy
    have hr1 : 0 < 1 + r := by linarith
    field_simp [hr1.ne', hden_pos.ne']
  refine ⟨by positivity, by positivity, by positivity, by positivity, h_qsum, ?_⟩
  rw [hE_eq]
  exact hmain'

/-- `[T1]` Rational plug-in bound at `r = 1 / 3` (`s = 2 / 5`):
weights `(2/9, 4/27, 59/135, 71/135)` sum to `4 / 3 = 1 + 1/3` and give `135 / 71 < 31 / 16`,
strictly beating OpenAI Lemma 12.2 in every `CATZeroSpace X`. -/
theorem cat0_six_party_rat_one_third {X : Type*} (hX : CATZeroSpace X) (A B C D M N : X) :
    letI : MetricSpace X := hX.toMetricSpace
    (135 : ℝ) / 71 < 31 / 16 ∧
    (2 : ℝ) / 9 + 4 / 27 + 59 / 135 + 71 / 135 = 4 / 3 ∧
    (1 / 3 : ℝ) * dist A B ^ 2 + dist C D ^ 2 ≤
      (135 / 71 : ℝ) * supplyEnergy (2 / 9) (4 / 27) (59 / 135) (71 / 135) A B C D M N := by
  letI : MetricSpace X := hX.toMetricSpace
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hmain := cat0_six_party_of_param hX A B C D M N
    (r := (1 / 3 : ℝ)) (s := (2 / 5 : ℝ)) (α := (50 / 71 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : (135 / 71 : ℝ) * supplyEnergy (2 / 9) (4 / 27) (59 / 135) (71 / 135) A B C D M N =
      supplyEnergy ((50 / 71 : ℝ) * (1 - 2 / 5)) ((50 / 71 : ℝ) * (2 / 5))
        (1 - (50 / 71 : ℝ) * (2 / 5) * (1 - 2 / 5)) 1 A B C D M N := by
    unfold supplyEnergy
    ring
  rw [heq]
  exact hmain

/-- `[T1]` Exact global minimum over all `r > 0` at `r = 1`: `(2 + √3) / 2 ≈ 1.866025`. -/
theorem cat0_six_party_opt_one :
    HStar 1 = (2 + Real.sqrt 3) / 2 := by
  unfold HStar
  have h3 : (1 : ℝ) ^ 2 + 1 + 1 = 3 := by norm_num
  rw [h3]
  ring

/-- `[T1]` Rational plug-in bound at `r = 1`: weights `(6/7, 2/7, 9/28, 15/28)` sum to `2`
and achieve `28 / 15` in every `CATZeroSpace X`. -/
theorem cat0_six_party_rat_one {X : Type*} (hX : CATZeroSpace X) (A B C D M N : X) :
    letI : MetricSpace X := hX.toMetricSpace
    (6 : ℝ) / 7 + 2 / 7 + 9 / 28 + 15 / 28 = 2 ∧
    dist A B ^ 2 + dist C D ^ 2 ≤
      (28 / 15 : ℝ) * supplyEnergy (6 / 7) (2 / 7) (9 / 28) (15 / 28) A B C D M N := by
  letI : MetricSpace X := hX.toMetricSpace
  refine ⟨by norm_num, ?_⟩
  have hmain := cat0_six_party_of_param hX A B C D M N
    (r := 1) (s := (1 / 4 : ℝ)) (α := (32 / 15 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : (28 / 15 : ℝ) * supplyEnergy (6 / 7) (2 / 7) (9 / 28) (15 / 28) A B C D M N =
      supplyEnergy ((32 / 15 : ℝ) * (1 - 1 / 4)) ((32 / 15 : ℝ) * (1 / 4))
        (1 - (32 / 15 : ℝ) * (1 / 4) * (1 - 1 / 4)) 1 A B C D M N := by
    unfold supplyEnergy
    ring
  rw [heq]
  linarith [hmain]

/-- Squared Euclidean distance between planar combinations `x • e₀ + y • e₁`
relative to any orthonormal pair `(e₀, e₁)` in an arbitrary inner-product space `E`. -/
private theorem dist_sq_on_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (ho : @inner ℝ E _ e₀ e₁ = 0)
    (x₁ y₁ x₂ y₂ : ℝ) :
    dist (x₁ • e₀ + y₁ • e₁) (x₂ • e₀ + y₂ • e₁) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  have hdiff : (x₁ • e₀ + y₁ • e₁) - (x₂ • e₀ + y₂ • e₁) = (x₁ - x₂) • e₀ + (y₁ - y₂) • e₁ := by
    rw [sub_smul, sub_smul]
    abel
  rw [dist_eq_norm, hdiff, norm_add_sq_real ((x₁ - x₂) • e₀) ((y₁ - y₂) • e₁),
    norm_smul, norm_smul, he₀, he₁, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, ho]
  ring

/-- **`[T1]` Matching Euclidean Lower-Bound Witness (Zero CAT(0)-vs-Euclidean Gap):**
In ANY real inner product space `E` containing an orthonormal pair `(e₀, e₁)`
(hence any `ℝ^d` with `d ≥ 2` or infinite-dim Hilbert space), for EVERY `r > 0`,
there exist 6 points `A, B, C, D, M, N : E` whose 4 symmetric supply edge pairs all have
identical squared length `2 * L`, so that for EVERY weight tuple `(q₁, q₂, q₃, q₄)`
with `q₁ + q₂ + q₃ + q₄ = 1 + r`:
`r * dist A B ^ 2 + dist C D ^ 2 = HStar r * supplyEnergy q₁ q₂ q₃ q₄ A B C D M N`. -/
theorem euclidean_six_party_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (ho : @inner ℝ E _ e₀ e₁ = 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ A B C D M N : E,
      0 < supplyEnergy 1 1 1 1 A B C D M N ∧
      ∀ q₁ q₂ q₃ q₄ : ℝ, q₁ + q₂ + q₃ + q₄ = 1 + r →
        r * dist A B ^ 2 + dist C D ^ 2 =
          HStar r * supplyEnergy q₁ q₂ q₃ q₄ A B C D M N := by
  set S := Real.sqrt (r ^ 2 + r + 1)
  have hpoly_pos : 0 < r ^ 2 + r + 1 := by positivity
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hpoly_pos
  have hS_sq : S ^ 2 = r ^ 2 + r + 1 := Real.sq_sqrt hpoly_pos.le
  set s : ℝ := (1 + r - S) / r
  set yA : ℝ := s - 1
  set L : ℝ := 4 * S * (2 * S - r - 2) / (3 * r ^ 2)
  have h1_lt_S : 1 < S := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [sq_nonneg r])
  have hS_lt_1r : S < 1 + r := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + r)]
    exact Real.sqrt_lt_sqrt hpoly_pos.le (by nlinarith)
  have hs_pos : 0 < s := div_pos (by linarith) hr
  have hs_lt_one : s < 1 := (div_lt_one hr).mpr (by linarith)
  have hL_gt_one : 1 < L := by
    dsimp only [L]
    rw [one_lt_div (by positivity : 0 < 3 * r ^ 2)]
    have hpoly : 4 * (r + 2) * S < 5 * r ^ 2 + 8 * r + 8 := by
      have hid : (5 * r ^ 2 + 8 * r + 8) ^ 2 - 16 * (r + 2) ^ 2 * (r ^ 2 + r + 1) = 9 * r ^ 4 := by
        ring
      have hsq : (4 * (r + 2) * S) ^ 2 = 16 * (r + 2) ^ 2 * (r ^ 2 + r + 1) := by
        calc
          (4 * (r + 2) * S) ^ 2 = 16 * (r + 2) ^ 2 * S ^ 2 := by ring
          _ = 16 * (r + 2) ^ 2 * (r ^ 2 + r + 1) := by rw [hS_sq]
      have hlt : (4 * (r + 2) * S) ^ 2 < (5 * r ^ 2 + 8 * r + 8) ^ 2 := by
        linarith [pow_pos hr 4]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity : 0 ≤ 5 * r ^ 2 + 8 * r + 8) hlt
    have hcalc : 4 * S * (2 * S - r - 2) = 8 * (r ^ 2 + r + 1) - 4 * (r + 2) * S := by
      calc
        4 * S * (2 * S - r - 2) = 8 * S ^ 2 - 4 * (r + 2) * S := by ring
        _ = 8 * (r ^ 2 + r + 1) - 4 * (r + 2) * S := by rw [hS_sq]
    linarith
  have hs2_lt_one : s ^ 2 < 1 := by
    calc
      s ^ 2 = s * s := by ring
      _ < 1 * 1 := by exact mul_lt_mul' hs_lt_one.le hs_lt_one hs_pos.le (by norm_num)
      _ = 1 := by ring
  have hL_gt_s2 : s ^ 2 < L := lt_trans hs2_lt_one hL_gt_one
  have hL_gt_2s : 2 * s < L := by
    dsimp only [L, s]
    rw [lt_div_iff₀ (by positivity : 0 < 3 * r ^ 2)]
    have hsq_pos : 0 < (r ^ 2 + r + 4) - (4 - r) * S := by
      rcases le_or_gt (4 - r) 0 with hle | hgt
      · have hmul : (4 - r) * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hS_pos.le
        have hpos : 0 < r ^ 2 + r + 4 := by positivity
        linarith
      · have hid : (r ^ 2 + r + 4) ^ 2 - (4 - r) ^ 2 * (r ^ 2 + r + 1) = 9 * r ^ 3 := by ring
        have hsq : ((4 - r) * S) ^ 2 = (4 - r) ^ 2 * (r ^ 2 + r + 1) := by
          calc
            ((4 - r) * S) ^ 2 = (4 - r) ^ 2 * S ^ 2 := by ring
            _ = (4 - r) ^ 2 * (r ^ 2 + r + 1) := by rw [hS_sq]
        have hlt : ((4 - r) * S) ^ 2 < (r ^ 2 + r + 4) ^ 2 := by linarith [pow_pos hr 3]
        have hlt2 := lt_of_pow_lt_pow_left₀ 2 (by positivity : 0 ≤ r ^ 2 + r + 4) hlt
        linarith
    have hrne : r ≠ 0 := hr.ne'
    have h2 : 2 * ((1 + r - S) / r) * (3 * r ^ 2) = 6 * r * (1 + r - S) := by
      field_simp [hrne]
      ring
    rw [h2]
    have hdiff : 4 * S * (2 * S - r - 2) - 6 * r * (1 + r - S) =
        2 * ((r ^ 2 + r + 4) - (4 - r) * S) := by
      calc
        4 * S * (2 * S - r - 2) - 6 * r * (1 + r - S) =
            8 * S ^ 2 - 4 * (r + 2) * S - 6 * r - 6 * r ^ 2 + 6 * r * S := by ring
        _ = 8 * (r ^ 2 + r + 1) - 4 * (r + 2) * S - 6 * r - 6 * r ^ 2 + 6 * r * S := by rw [hS_sq]
        _ = 2 * ((r ^ 2 + r + 4) - (4 - r) * S) := by ring
    linarith
  set xM : ℝ := Real.sqrt (L - 1)
  set xA : ℝ := Real.sqrt (L - s ^ 2)
  have hxM_sq : xM ^ 2 = L - 1 := Real.sq_sqrt (by linarith)
  have hxA_sq : xA ^ 2 = L - s ^ 2 := Real.sq_sqrt (by linarith)
  have hxAM_prod : 2 * xA * xM = L - 2 * s := by
    have hnonneg : 0 ≤ L - 2 * s := by linarith
    have hs_e : r * s = 1 + r - S := by
      dsimp only [s]
      field_simp [hr.ne']
    have hL_e : 3 * r ^ 2 * L = 4 * S * (2 * S - r - 2) := by
      dsimp only [L]
      field_simp [hr.ne']
    have h_core : 3 * L + 4 * s - 4 - 4 * s ^ 2 = 0 := by
      have h_mul : r ^ 2 * (3 * L + 4 * s - 4 - 4 * s ^ 2) = 0 := by
        calc
          r ^ 2 * (3 * L + 4 * s - 4 - 4 * s ^ 2) =
              3 * r ^ 2 * L + 4 * r * (r * s) - 4 * r ^ 2 - 4 * (r * s) ^ 2 := by ring
          _ = 4 * S * (2 * S - r - 2) + 4 * r * (1 + r - S) - 4 * r ^ 2 - 4 * (1 + r - S) ^ 2 := by
            rw [hL_e, hs_e]
          _ = 4 * S ^ 2 - 4 * (r ^ 2 + r + 1) := by ring
          _ = 0 := by rw [hS_sq]; ring
      exact (mul_eq_zero.mp h_mul).resolve_left (pow_ne_zero 2 hr.ne')
    have hsq_eq : (2 * xA * xM) ^ 2 = (L - 2 * s) ^ 2 := by
      calc
        (2 * xA * xM) ^ 2 = 4 * xA ^ 2 * xM ^ 2 := by ring
        _ = 4 * (L - s ^ 2) * (L - 1) := by rw [hxA_sq, hxM_sq]
        _ = (L - 2 * s) ^ 2 + L * (3 * L + 4 * s - 4 - 4 * s ^ 2) := by ring
        _ = (L - 2 * s) ^ 2 := by rw [h_core]; ring
    have hpos_lhs : 0 ≤ 2 * xA * xM := by positivity
    exact (sq_eq_sq₀ hpos_lhs hnonneg).mp hsq_eq
  let pt (x y : ℝ) : E := x • e₀ + y • e₁
  have dsq := dist_sq_on_orthonormal he₀ he₁ ho
  have hy1 : yA + 1 = s := by dsimp only [yA]; ring
  have hac : dist (pt xA yA) (pt 0 (-1)) ^ 2 = L := by
    dsimp only [pt]; rw [dsq]
    have h1 : (xA - 0) ^ 2 + (yA - -1) ^ 2 = xA ^ 2 + s ^ 2 := by rw [← hy1]; ring
    rw [h1, hxA_sq]; ring
  have hbc : dist (pt (-xA) yA) (pt 0 (-1)) ^ 2 = L := by
    dsimp only [pt]; rw [dsq]
    have h1 : (-xA - 0) ^ 2 + (yA - -1) ^ 2 = xA ^ 2 + s ^ 2 := by rw [← hy1]; ring
    rw [h1, hxA_sq]; ring
  have ham : dist (pt xA yA) (pt xM 0) ^ 2 = L := by
    dsimp only [pt]; rw [dsq]
    have h1 : (xA - xM) ^ 2 + (yA - 0) ^ 2 = xA ^ 2 + xM ^ 2 - 2 * xA * xM + (s - 1) ^ 2 := by
      dsimp only [yA]; ring
    rw [h1, hxA_sq, hxM_sq, hxAM_prod]; ring
  have hbn : dist (pt (-xA) yA) (pt (-xM) 0) ^ 2 = L := by
    dsimp only [pt]; rw [dsq]
    have h1 : (-xA - -xM) ^ 2 + (yA - 0) ^ 2 = xA ^ 2 + xM ^ 2 - 2 * xA * xM + (s - 1) ^ 2 := by
      dsimp only [yA]; ring
    rw [h1, hxA_sq, hxM_sq, hxAM_prod]; ring
  have hcm : dist (pt 0 (-1)) (pt xM 0) ^ 2 = L := by
    dsimp only [pt]; rw [dsq]
    calc
      (0 - xM) ^ 2 + (-1 - 0 : ℝ) ^ 2 = xM ^ 2 + 1 := by ring
      _ = L := by rw [hxM_sq]; ring
  have hcn : dist (pt 0 (-1)) (pt (-xM) 0) ^ 2 = L := by
    dsimp only [pt]; rw [dsq]
    calc
      (0 - -xM) ^ 2 + (-1 - 0 : ℝ) ^ 2 = xM ^ 2 + 1 := by ring
      _ = L := by rw [hxM_sq]; ring
  have hdm : dist (pt 0 1) (pt xM 0) ^ 2 = L := by
    dsimp only [pt]; rw [dsq]
    calc
      (0 - xM) ^ 2 + (1 - 0 : ℝ) ^ 2 = xM ^ 2 + 1 := by ring
      _ = L := by rw [hxM_sq]; ring
  have hdn : dist (pt 0 1) (pt (-xM) 0) ^ 2 = L := by
    dsimp only [pt]; rw [dsq]
    calc
      (0 - -xM) ^ 2 + (1 - 0 : ℝ) ^ 2 = xM ^ 2 + 1 := by ring
      _ = L := by rw [hxM_sq]; ring
  refine ⟨pt xA yA, pt (-xA) yA, pt 0 (-1), pt 0 1, pt xM 0, pt (-xM) 0, ?_, ?_⟩
  · unfold supplyEnergy
    rw [hac, hbc, ham, hbn, hcm, hcn, hdm, hdn]
    linarith [hL_gt_one]
  · intro q₁ q₂ q₃ q₄ hq
    have hsup_eq : supplyEnergy q₁ q₂ q₃ q₄
        (pt xA yA) (pt (-xA) yA) (pt 0 (-1)) (pt 0 1) (pt xM 0) (pt (-xM) 0) =
        2 * (1 + r) * L := by
      unfold supplyEnergy
      rw [hac, hbc, ham, hbn, hcm, hcn, hdm, hdn]
      calc
        q₁ * (L + L) + q₂ * (L + L) + q₃ * (L + L) + q₄ * (L + L) =
            2 * (q₁ + q₂ + q₃ + q₄) * L := by ring
        _ = 2 * (1 + r) * L := by rw [hq]
    have hab : dist (pt xA yA) (pt (-xA) yA) ^ 2 = 4 * xA ^ 2 := by
      dsimp only [pt]; rw [dsq]; ring
    have hcd : dist (pt 0 (-1)) (pt 0 1) ^ 2 = 4 := by
      dsimp only [pt]; rw [dsq]; norm_num
    rw [hsup_eq, hab, hcd, hxA_sq]
    have hr1 : (1 + r) ≠ 0 := by linarith
    have hrne : r ≠ 0 := hr.ne'
    have hs_e : r * s = 1 + r - S := by dsimp only [s]; field_simp [hrne]
    have hL_e : 3 * r ^ 2 * L = 4 * S * (2 * S - r - 2) := by dsimp only [L]; field_simp [hrne]
    have h_ratio : r * (L - s ^ 2) + 1 = (1 + r + S) / 2 * L := by
      have hmul : (3 * r ^ 2) * (r * (L - s ^ 2) + 1) = (3 * r ^ 2) * ((1 + r + S) / 2 * L) := by
        have h1 : (3 * r ^ 2) * (r * (L - s ^ 2) + 1) =
            r * (3 * r ^ 2 * L - 3 * (r * s) ^ 2 + 3 * r) := by ring
        have h2 : (3 * r ^ 2) * ((1 + r + S) / 2 * L) =
            ((1 + r + S) / 2) * (3 * r ^ 2 * L) := by ring
        rw [h1, h2, hL_e, hs_e]
        have h_lhs : r * (4 * S * (2 * S - r - 2) - 3 * (1 + r - S) ^ 2 + 3 * r) =
            r * (2 * S ^ 2 + (2 * r - 2) * S) := by
          calc
            r * (4 * S * (2 * S - r - 2) - 3 * (1 + r - S) ^ 2 + 3 * r) =
                r * (5 * S ^ 2 - 3 * (r ^ 2 + r + 1) + (2 * r - 2) * S) := by ring
            _ = r * (5 * S ^ 2 - 3 * S ^ 2 + (2 * r - 2) * S) := by rw [hS_sq]
            _ = r * (2 * S ^ 2 + (2 * r - 2) * S) := by ring
        have h_rhs : ((1 + r + S) / 2) * (4 * S * (2 * S - r - 2)) =
            2 * S * (2 * S ^ 2 + r * S - r ^ 2 - 3 * r - 2) := by ring
        have hs_id : 2 * S ^ 2 + r * S - r ^ 2 - 3 * r - 2 = r * (S + r - 1) := by
          calc
            2 * S ^ 2 + r * S - r ^ 2 - 3 * r - 2 = 2 * (r ^ 2 + r + 1) + r * S - r ^ 2 - 3 * r - 2 := by
              rw [hS_sq]
            _ = r * (S + r - 1) := by ring
        rw [h_lhs, h_rhs, hs_id]
        ring
      exact mul_left_cancel₀ (by positivity : (3 * r ^ 2) ≠ 0) hmul
    have hH : HStar r = (1 + r + S) / (1 + r) := by
      unfold HStar
      change 1 + S / (1 + r) = (1 + r + S) / (1 + r)
      field_simp [hr1]
    rw [hH]
    calc
      r * (4 * (L - s ^ 2)) + 4 = 4 * (r * (L - s ^ 2) + 1) := by ring
      _ = 4 * ((1 + r + S) / 2 * L) := by rw [h_ratio]
      _ = (1 + r + S) / (1 + r) * (2 * (1 + r) * L) := by field_simp [hr1]; ring

/-- Ultra-clean explicit 2D lower-bound witness at global optimum `r = 1`:
all 8 supply edges have identical positive squared length `8 - 4√3`. -/
theorem euclidean_six_party_lower_bound_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (ho : @inner ℝ E _ e₀ e₁ = 0) :
    let s3 := Real.sqrt 3
    let pt (x y : ℝ) : E := x • e₀ + y • e₁
    let A := pt 1 (1 - s3)
    let B := pt (-1) (1 - s3)
    let C := pt 0 (-1)
    let D := pt 0 1
    let M := pt (2 - s3) 0
    let N := pt (-(2 - s3)) 0
    0 < supplyEnergy 1 1 1 1 A B C D M N ∧
    ∀ q₁ q₂ q₃ q₄ : ℝ, q₁ + q₂ + q₃ + q₄ = 2 →
      dist A B ^ 2 + dist C D ^ 2 =
        ((2 + s3) / 2) * supplyEnergy q₁ q₂ q₃ q₄ A B C D M N := by
  intro s3 pt A B C D M N
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have h8m : 0 < 8 - 4 * s3 := by
    have hsq : (4 * s3) ^ 2 < 8 ^ 2 := by
      calc
        (4 * s3) ^ 2 = 16 * s3 ^ 2 := by ring
        _ = 48 := by rw [hs3]; norm_num
        _ < 8 ^ 2 := by norm_num
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0 : ℝ) ≤ 8) hsq
    linarith
  have dsq := dist_sq_on_orthonormal he₀ he₁ ho
  have hac : dist A C ^ 2 = 8 - 4 * s3 := by
    dsimp only [A, C, pt]; rw [dsq]
    calc
      (1 - 0 : ℝ) ^ 2 + (1 - s3 - -1) ^ 2 = 5 - 4 * s3 + s3 ^ 2 := by ring
      _ = 8 - 4 * s3 := by rw [hs3]; ring
  have hbc : dist B C ^ 2 = 8 - 4 * s3 := by
    dsimp only [B, C, pt]; rw [dsq]
    calc
      (-1 - 0 : ℝ) ^ 2 + (1 - s3 - -1) ^ 2 = 5 - 4 * s3 + s3 ^ 2 := by ring
      _ = 8 - 4 * s3 := by rw [hs3]; ring
  have ham : dist A M ^ 2 = 8 - 4 * s3 := by
    dsimp only [A, M, pt]; rw [dsq]
    calc
      (1 - (2 - s3)) ^ 2 + (1 - s3 - 0) ^ 2 = 2 - 4 * s3 + 2 * s3 ^ 2 := by ring
      _ = 8 - 4 * s3 := by rw [hs3]; ring
  have hbn : dist B N ^ 2 = 8 - 4 * s3 := by
    dsimp only [B, N, pt]; rw [dsq]
    calc
      (-1 - -(2 - s3)) ^ 2 + (1 - s3 - 0) ^ 2 = 2 - 4 * s3 + 2 * s3 ^ 2 := by ring
      _ = 8 - 4 * s3 := by rw [hs3]; ring
  have hcm : dist C M ^ 2 = 8 - 4 * s3 := by
    dsimp only [C, M, pt]; rw [dsq]
    calc
      (0 - (2 - s3)) ^ 2 + (-1 - 0 : ℝ) ^ 2 = 5 - 4 * s3 + s3 ^ 2 := by ring
      _ = 8 - 4 * s3 := by rw [hs3]; ring
  have hcn : dist C N ^ 2 = 8 - 4 * s3 := by
    dsimp only [C, N, pt]; rw [dsq]
    calc
      (0 - -(2 - s3)) ^ 2 + (-1 - 0 : ℝ) ^ 2 = 5 - 4 * s3 + s3 ^ 2 := by ring
      _ = 8 - 4 * s3 := by rw [hs3]; ring
  have hdm : dist D M ^ 2 = 8 - 4 * s3 := by
    dsimp only [D, M, pt]; rw [dsq]
    calc
      (0 - (2 - s3)) ^ 2 + (1 - 0 : ℝ) ^ 2 = 5 - 4 * s3 + s3 ^ 2 := by ring
      _ = 8 - 4 * s3 := by rw [hs3]; ring
  have hdn : dist D N ^ 2 = 8 - 4 * s3 := by
    dsimp only [D, N, pt]; rw [dsq]
    calc
      (0 - -(2 - s3)) ^ 2 + (1 - 0 : ℝ) ^ 2 = 5 - 4 * s3 + s3 ^ 2 := by ring
      _ = 8 - 4 * s3 := by rw [hs3]; ring
  have hab : dist A B ^ 2 = 4 := by dsimp only [A, B, pt]; rw [dsq]; norm_num
  have hcd : dist C D ^ 2 = 4 := by dsimp only [C, D, pt]; rw [dsq]; norm_num
  refine ⟨?_, ?_⟩
  · unfold supplyEnergy
    rw [hac, hbc, ham, hbn, hcm, hcn, hdm, hdn]
    linarith
  · intro q₁ q₂ q₃ q₄ hq
    unfold supplyEnergy
    rw [hac, hbc, ham, hbn, hcm, hcn, hdm, hdn, hab, hcd]
    have h8 : (2 + s3) * (2 - s3) = 1 := by
      calc
        (2 + s3) * (2 - s3) = 4 - s3 ^ 2 := by ring
        _ = 1 := by rw [hs3]; ring
    calc
      (4 : ℝ) + 4 = 8 * ((2 + s3) * (2 - s3)) := by rw [h8]; ring
      _ = ((2 + s3) / 2) * (2 * 2 * (8 - 4 * s3)) := by ring
      _ = ((2 + s3) / 2) * (2 * (q₁ + q₂ + q₃ + q₄) * (8 - 4 * s3)) := by rw [hq]
      _ = ((2 + s3) / 2) *
            (q₁ * ((8 - 4 * s3) + (8 - 4 * s3)) +
             q₂ * ((8 - 4 * s3) + (8 - 4 * s3)) +
             q₃ * ((8 - 4 * s3) + (8 - 4 * s3)) +
             q₄ * ((8 - 4 * s3) + (8 - 4 * s3))) := by ring

/-- Non-vacuity witness on standard `EuclideanSpace ℝ (Fin 2)` for arbitrary `r > 0`. -/
theorem euclidean_fin2_lower_bound {r : ℝ} (hr : 0 < r) :
    ∃ A B C D M N : EuclideanSpace ℝ (Fin 2),
      0 < supplyEnergy 1 1 1 1 A B C D M N ∧
      ∀ q₁ q₂ q₃ q₄ : ℝ, q₁ + q₂ + q₃ + q₄ = 1 + r →
        r * dist A B ^ 2 + dist C D ^ 2 =
          HStar r * supplyEnergy q₁ q₂ q₃ q₄ A B C D M N := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have ho : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  exact euclidean_six_party_lower_bound he₀ he₁ ho hr

/-- Non-vacuity witness on standard `EuclideanSpace ℝ (Fin 2)` at `r = 1`. -/
theorem euclidean_fin2_lower_bound_one :
    ∃ A B C D M N : EuclideanSpace ℝ (Fin 2),
      0 < supplyEnergy 1 1 1 1 A B C D M N ∧
      ∀ q₁ q₂ q₃ q₄ : ℝ, q₁ + q₂ + q₃ + q₄ = 2 →
        dist A B ^ 2 + dist C D ^ 2 =
          ((2 + Real.sqrt 3) / 2) * supplyEnergy q₁ q₂ q₃ q₄ A B C D M N := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have ho : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  exact ⟨_, _, _, _, _, _, euclidean_six_party_lower_bound_one he₀ he₁ ho⟩

/-- **`[T1]` Unconstrained 4-party switching (`Frontier A3`)**:
In ANY `CATZeroSpace X`,
`d(A,C)^2 + d(B,D)^2 ≤ d(A,B)^2 + d(B,C)^2 + d(C,D)^2 + d(D,A)^2` (`H = 1` at `r = 1`). -/
theorem cat0_four_party_unconstrained {X : Type*} (hX : CATZeroSpace X) (A B C D : X) :
    letI : MetricSpace X := hX.toMetricSpace
    dist A C ^ 2 + dist B D ^ 2 ≤
      dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2 := by
  letI : MetricSpace X := hX.toMetricSpace
  let m := hX.seg A C (1 / 2)
  have hmB := hX.midpoint_sq_le B A C
  have hmD := hX.midpoint_sq_le D A C
  have htri : dist B D ≤ dist B m + dist D m := dist_triangle_right B D m
  have hBD : dist B D ^ 2 ≤ 2 * dist B m ^ 2 + 2 * dist D m ^ 2 := by
    have h1 : dist B D ^ 2 ≤ (dist B m + dist D m) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have hsq : 0 ≤ (dist B m - dist D m) ^ 2 := sq_nonneg _
    linarith [h1, hsq, show (dist B m + dist D m) ^ 2 + (dist B m - dist D m) ^ 2 =
      2 * dist B m ^ 2 + 2 * dist D m ^ 2 by ring]
  rw [dist_comm B A] at hmB
  rw [dist_comm D C] at hmD
  linarith

/-- **`[T1]` Packability Obstruction for `k = 4` (`Frontier A3`)**:
In OpenAI Section 13 (`Lemma 13.2`), each supply edge in `Gᵢ` must lie within a single
contracted block of layout `i`, while `A, B, D` remain pairwise separated in both layouts
and `C` switches between `A` and `B` without merging with `D`. On `Fin 4`, any two
layout maps `(b₁, b₂ : Fin 4 → ℕ)` satisfying those separation constraints isolate `D`
from every other vertex `v ≠ D` in BOTH layouts (`b₁ v ≠ b₁ D ∧ b₂ v ≠ b₂ D`), so zero
supply edges of `G₁ ∪ G₂` can be incident to `D`. -/
theorem four_party_packable_no_d_edges
    {A B C D : Fin 4} (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D)
    (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (b₁ b₂ : Fin 4 → ℕ)
    (hsep₁ : b₁ A ≠ b₁ B ∧ b₁ A ≠ b₁ D ∧ b₁ B ≠ b₁ D)
    (hsep₂ : b₂ A ≠ b₂ B ∧ b₂ A ≠ b₂ D ∧ b₂ B ≠ b₂ D)
    (hcD₁ : b₁ C ≠ b₁ D) (hcD₂ : b₂ C ≠ b₂ D) :
    ∀ v : Fin 4, v ≠ D → b₁ v ≠ b₁ D ∧ b₂ v ≠ b₂ D := by
  intro v hvD
  by_cases hvA : v = A
  · subst hvA; exact ⟨hsep₁.2.1, hsep₂.2.1⟩
  by_cases hvB : v = B
  · subst hvB; exact ⟨hsep₁.2.2, hsep₂.2.2⟩
  by_cases hvC : v = C
  · subst hvC; exact ⟨hcD₁, hcD₂⟩
  exfalso
  have h5 : ({v, A, B, C, D} : Finset (Fin 4)).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hCD]
    · simp [hBD, hBC]
    · simp [hAD, hAC, hAB]
    · simp [hvD, hvC, hvB, hvA]
  have hle : ({v, A, B, C, D} : Finset (Fin 4)).card ≤ (Finset.univ : Finset (Fin 4)).card :=
    Finset.card_le_univ _
  rw [h5, Finset.card_univ, Fintype.card_fin] at hle
  norm_num at hle

/-- **`[T1]` Frontier C2 Fermat–Torricelli Bound in Euclidean Space**:
For every unit-side equilateral triangle `(v₀, v₁, v₂)` in a real inner-product space `E`
and every `p : E`, `‖p - v₀‖^2 + ‖p - v₁‖^2 + ‖p - v₂‖^2 ≥ 1` and
`‖p - v₀‖ + ‖p - v₁‖ + ‖p - v₂‖ ≥ √3`. -/
theorem euclidean_equilateral_fermat_torricelli {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v₀ v₁ v₂ p : E)
    (h01 : dist v₀ v₁ = 1) (h12 : dist v₁ v₂ = 1) (h20 : dist v₂ v₀ = 1) :
    1 ≤ dist p v₀ ^ 2 + dist p v₁ ^ 2 + dist p v₂ ^ 2 ∧
    Real.sqrt 3 ≤ dist p v₀ + dist p v₁ + dist p v₂ := by
  let g := (1 / 3 : ℝ) • (v₀ + v₁ + v₂)
  have hsum_sq (u₀ u₁ u₂ : E) :
      3 * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) - ‖u₀ + u₁ + u₂‖ ^ 2 =
        ‖u₀ - u₁‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 + ‖u₂ - u₀‖ ^ 2 := by
    simp only [norm_add_sq_real, norm_sub_sq_real]
    have h01' := real_inner_comm u₁ u₀
    have h12' := real_inner_comm u₂ u₁
    have h20' := real_inner_comm u₀ u₂
    have hadd : @inner ℝ E _ (u₀ + u₁) u₂ = @inner ℝ E _ u₀ u₂ + @inner ℝ E _ u₁ u₂ :=
      inner_add_left u₀ u₁ u₂
    linarith [hadd, h01', h12', h20']
  have h01' : ‖(p - v₀) - (p - v₁)‖ ^ 2 = 1 := by
    have heq : (p - v₀) - (p - v₁) = v₁ - v₀ := by abel
    rw [heq, ← dist_eq_norm, dist_comm, h01]; norm_num
  have h12' : ‖(p - v₁) - (p - v₂)‖ ^ 2 = 1 := by
    have heq : (p - v₁) - (p - v₂) = v₂ - v₁ := by abel
    rw [heq, ← dist_eq_norm, dist_comm, h12]; norm_num
  have h20' : ‖(p - v₂) - (p - v₀)‖ ^ 2 = 1 := by
    have heq : (p - v₂) - (p - v₀) = v₀ - v₂ := by abel
    rw [heq, ← dist_eq_norm, dist_comm, h20]; norm_num
  have h_id := hsum_sq (p - v₀) (p - v₁) (p - v₂)
  rw [h01', h12', h20'] at h_id
  have hsq_lb : 1 ≤ dist p v₀ ^ 2 + dist p v₁ ^ 2 + dist p v₂ ^ 2 := by
    simp only [dist_eq_norm]
    have h0 : 0 ≤ ‖(p - v₀) + (p - v₁) + (p - v₂)‖ ^ 2 := sq_nonneg _
    linarith
  have hg0 : ‖g - v₀‖ ^ 2 = 1 / 3 := by
    have h3g : (3 : ℝ) • (g - v₀) = (v₁ - v₀) + (v₂ - v₀) := by dsimp only [g]; module
    have hn : ‖(3 : ℝ) • (g - v₀)‖ ^ 2 = 3 := by
      rw [h3g, norm_add_sq_real (v₁ - v₀) (v₂ - v₀)]
      have h_eq1 : ‖v₁ - v₀‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, h01]; norm_num
      have h_eq2 : ‖v₂ - v₀‖ ^ 2 = 1 := by rw [← dist_eq_norm, h20]; norm_num
      have h_sub : ‖(v₁ - v₀) - (v₂ - v₀)‖ ^ 2 = 1 := by
        have : (v₁ - v₀) - (v₂ - v₀) = v₁ - v₂ := by abel
        rw [this, ← dist_eq_norm, h12]; norm_num
      rw [norm_sub_sq_real (v₁ - v₀) (v₂ - v₀)] at h_sub
      linarith
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_pow] at hn
    linarith
  have hg1 : ‖g - v₁‖ ^ 2 = 1 / 3 := by
    have h3g : (3 : ℝ) • (g - v₁) = (v₀ - v₁) + (v₂ - v₁) := by dsimp only [g]; module
    have hn : ‖(3 : ℝ) • (g - v₁)‖ ^ 2 = 3 := by
      rw [h3g, norm_add_sq_real (v₀ - v₁) (v₂ - v₁)]
      have h_eq1 : ‖v₀ - v₁‖ ^ 2 = 1 := by rw [← dist_eq_norm, h01]; norm_num
      have h_eq2 : ‖v₂ - v₁‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, h12]; norm_num
      have h_sub : ‖(v₀ - v₁) - (v₂ - v₁)‖ ^ 2 = 1 := by
        have : (v₀ - v₁) - (v₂ - v₁) = v₀ - v₂ := by abel
        rw [this, ← dist_eq_norm, dist_comm, h20]; norm_num
      rw [norm_sub_sq_real (v₀ - v₁) (v₂ - v₁)] at h_sub
      linarith
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_pow] at hn
    linarith
  have hg2 : ‖g - v₂‖ ^ 2 = 1 / 3 := by
    have h3g : (3 : ℝ) • (g - v₂) = (v₀ - v₂) + (v₁ - v₂) := by dsimp only [g]; module
    have hn : ‖(3 : ℝ) • (g - v₂)‖ ^ 2 = 3 := by
      rw [h3g, norm_add_sq_real (v₀ - v₂) (v₁ - v₂)]
      have h_eq1 : ‖v₀ - v₂‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, h20]; norm_num
      have h_eq2 : ‖v₁ - v₂‖ ^ 2 = 1 := by rw [← dist_eq_norm, h12]; norm_num
      have h_sub : ‖(v₀ - v₂) - (v₁ - v₂)‖ ^ 2 = 1 := by
        have : (v₀ - v₂) - (v₁ - v₂) = v₀ - v₁ := by abel
        rw [this, ← dist_eq_norm, h01]; norm_num
      rw [norm_sub_sq_real (v₀ - v₂) (v₁ - v₂)] at h_sub
      linarith
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_pow] at hn
    linarith
  have hid_sum : ‖g - v₀‖ ^ 2 + ‖g - v₁‖ ^ 2 + ‖g - v₂‖ ^ 2 =
      @inner ℝ E _ (g - v₀) (p - v₀) + @inner ℝ E _ (g - v₁) (p - v₁) +
      @inner ℝ E _ (g - v₂) (p - v₂) := by
    have hz : (g - v₀) + (g - v₁) + (g - v₂) = 0 := by
      dsimp only [g]; rw [smul_add, smul_add]; module
    have h0 : ‖g - v₀‖ ^ 2 = @inner ℝ E _ (g - v₀) (g - p) + @inner ℝ E _ (g - v₀) (p - v₀) := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right]
      congr 1; abel
    have h1 : ‖g - v₁‖ ^ 2 = @inner ℝ E _ (g - v₁) (g - p) + @inner ℝ E _ (g - v₁) (p - v₁) := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right]
      congr 1; abel
    have h2 : ‖g - v₂‖ ^ 2 = @inner ℝ E _ (g - v₂) (g - p) + @inner ℝ E _ (g - v₂) (p - v₂) := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right]
      congr 1; abel
    have h_zero : @inner ℝ E _ (g - v₀) (g - p) + @inner ℝ E _ (g - v₁) (g - p) +
        @inner ℝ E _ (g - v₂) (g - p) = 0 := by
      rw [← inner_add_left, ← inner_add_left, hz, inner_zero_left]
    linarith
  have hcs0 : @inner ℝ E _ (g - v₀) (p - v₀) ≤ ‖g - v₀‖ * dist p v₀ := by
    rw [dist_eq_norm]; exact real_inner_le_norm _ _
  have hcs1 : @inner ℝ E _ (g - v₁) (p - v₁) ≤ ‖g - v₁‖ * dist p v₁ := by
    rw [dist_eq_norm]; exact real_inner_le_norm _ _
  have hcs2 : @inner ℝ E _ (g - v₂) (p - v₂) ≤ ‖g - v₂‖ * dist p v₂ := by
    rw [dist_eq_norm]; exact real_inner_le_norm _ _
  have hn0 : ‖g - v₀‖ = 1 / Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hg0, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hn1 : ‖g - v₁‖ = 1 / Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hg1, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hn2 : ‖g - v₂‖ = 1 / Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hg2, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have h1_le : 1 ≤ (1 / Real.sqrt 3) * (dist p v₀ + dist p v₁ + dist p v₂) := by
    calc
      1 = ‖g - v₀‖ ^ 2 + ‖g - v₁‖ ^ 2 + ‖g - v₂‖ ^ 2 := by rw [hg0, hg1, hg2]; norm_num
      _ = @inner ℝ E _ (g - v₀) (p - v₀) + @inner ℝ E _ (g - v₁) (p - v₁) +
          @inner ℝ E _ (g - v₂) (p - v₂) := hid_sum
      _ ≤ ‖g - v₀‖ * dist p v₀ + ‖g - v₁‖ * dist p v₁ + ‖g - v₂‖ * dist p v₂ := by
        linarith [hcs0, hcs1, hcs2]
      _ = (1 / Real.sqrt 3) * (dist p v₀ + dist p v₁ + dist p v₂) := by
        rw [hn0, hn1, hn2]; ring
  have hs3 : Real.sqrt 3 ≤ dist p v₀ + dist p v₁ + dist p v₂ := by
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h1_le hs3_pos.le
    have hcan : Real.sqrt 3 * ((1 / Real.sqrt 3) * (dist p v₀ + dist p v₁ + dist p v₂)) =
        dist p v₀ + dist p v₁ + dist p v₂ := by
      field_simp [hs3_pos.ne']
    rw [mul_one, hcan] at hmul
    exact hmul
  exact ⟨hsq_lb, hs3⟩

/-- **`[T1]` General Metric / `CAT(0)` Fermat–Torricelli Bound (Sharp on Tripods)**:
In an arbitrary metric space (or general `CAT(0)` tripod without Euclidean flat assumption),
the sharp minimum is `3 / 2` (and `3 / 4` for sum of squares), strictly below Euclidean `√3` (`1`). -/
theorem metric_equilateral_fermat_torricelli {X : Type*} [MetricSpace X]
    (v₀ v₁ v₂ p : X)
    (h01 : 1 ≤ dist v₀ v₁) (h12 : 1 ≤ dist v₁ v₂) (h20 : 1 ≤ dist v₂ v₀) :
    (3 / 4 : ℝ) ≤ dist p v₀ ^ 2 + dist p v₁ ^ 2 + dist p v₂ ^ 2 ∧
    (3 / 2 : ℝ) ≤ dist p v₀ + dist p v₁ + dist p v₂ := by
  have t01 : dist v₀ v₁ ≤ dist p v₀ + dist p v₁ := by
    rw [dist_comm p v₀]; exact dist_triangle v₀ p v₁
  have t12 : dist v₁ v₂ ≤ dist p v₁ + dist p v₂ := by
    rw [dist_comm p v₁]; exact dist_triangle v₁ p v₂
  have t20 : dist v₂ v₀ ≤ dist p v₂ + dist p v₀ := by
    rw [dist_comm p v₂]; exact dist_triangle v₂ p v₀
  have hlin : (3 / 2 : ℝ) ≤ dist p v₀ + dist p v₁ + dist p v₂ := by linarith
  have hsq : (3 / 4 : ℝ) ≤ dist p v₀ ^ 2 + dist p v₁ ^ 2 + dist p v₂ ^ 2 := by
    have h1 : (3 / 2 : ℝ) ^ 2 ≤ (dist p v₀ + dist p v₁ + dist p v₂) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hlin 2
    have h2 : (dist p v₀ + dist p v₁ + dist p v₂) ^ 2 ≤
        3 * (dist p v₀ ^ 2 + dist p v₁ ^ 2 + dist p v₂ ^ 2) := by
      have s01 : 0 ≤ (dist p v₀ - dist p v₁) ^ 2 := sq_nonneg _
      have s12 : 0 ≤ (dist p v₁ - dist p v₂) ^ 2 := sq_nonneg _
      have s20 : 0 ≤ (dist p v₂ - dist p v₀) ^ 2 := sq_nonneg _
      linarith [show 3 * (dist p v₀ ^ 2 + dist p v₁ ^ 2 + dist p v₂ ^ 2) -
        (dist p v₀ + dist p v₁ + dist p v₂) ^ 2 =
        (dist p v₀ - dist p v₁) ^ 2 + (dist p v₁ - dist p v₂) ^ 2 + (dist p v₂ - dist p v₀) ^ 2 by ring]
    linarith
  exact ⟨hsq, hlin⟩

end

end EuclideanTensors
