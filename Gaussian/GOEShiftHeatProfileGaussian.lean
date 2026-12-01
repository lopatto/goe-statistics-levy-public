module

public import Gaussian.GOEShiftHeatProfileMean
public import Gaussian.GOEShiftHeatProfileLogRates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual raw GOE primitive has Gaussian characteristic approximation and logarithmic variance. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace LevyProbe

/-- The raw heat statistic retains its logarithmic variance and uniform
characteristic approximation when the time and radius change by bounded
positive factors. The time and radius may depend on the input dimension. -/
theorem eventually_goe_rawHeatProfile_gaussian_log_bounds_of_bounded_clock
    {q α a b r₀ r₁ δ : ℝ} (hq : 0 < q) (hq' : q < 1/128) (hα : 0 < α)
    (hSlack : α < 1-64*q) (ha : 0 < a) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hδ : 0 < δ)
    {density : ℝ≥0} (hρ : 0 < density) (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop,
      a*(n:ℝ)^(64*q-1) ≤ (time n:ℝ) ∧ (time n:ℝ) ≤ b*(n:ℝ)^(64*q-1) ∧
      time n ≤ cutoff n ∧ r₀*(n:ℝ)^(64*q+α-1) ≤ r n ∧ r n ≤ r₁*(n:ℝ)^(64*q+α-1)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let f := goeShiftHeatProfileTest (time n) density (cutoff n) (r n)
      let g := goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)
      let μ := goe n
      let m := ∫ w, shiftSpectralStatistic f w ∂μ
      let v := goeShiftGaussianVariance f
      c*Real.log (n : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ C*Real.log (n : ℝ) ∧
      |m| ≤ C*(n : ℝ)^δ ∧ ∀ s : ℝ, |s| ≤ (n : ℝ)^q →
        ‖charFun (μ.map (shiftSpectralStatistic g)) s - charFun (gaussianReal m v) s‖ ≤
          C*(n : ℝ)^(-3*q) := by
  have hPower := eventually_goeShiftHeatProfile_power_bounds_of_bounded_clock ha hr₀ time cutoff r hScale
  have hGeometry := eventually_goeShiftHeatProfile_geometry_of_power_bounds hα hSlack hρ time cutoff r hPower
  obtain ⟨c,Cv,hc,hCv,hV⟩ := eventually_goeShiftHeatProfileVariance_log_bounds_of_power_bounds
    hα hSlack ha hr₁ hρ time cutoff r hPower
  obtain ⟨Cm,hCm,hM⟩ := eventually_abs_integral_goe_heatProfile_le_power_of_time_lower
    ha hδ hρ time cutoff r hGeometry
  obtain ⟨Ce,hCe,hE⟩ := eventually_norm_charFun_goe_rawHeatProfile_sub_gaussianReal_le_power_of_time_lower
    ha hq hq' hρ time cutoff r hGeometry
  let C := Cv+Cm+Ce
  refine ⟨c,C,hc,by unfold C; positivity,?_⟩
  filter_upwards [hV,hM,hE,eventually_ge_atTop (1:ℕ)] with n hV hM hE hn
  intro f g μ m v
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hLg := Real.log_nonneg hN
  have hN₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  refine ⟨hV.1,hV.2.trans (mul_le_mul_of_nonneg_right ?_ hLg),
    hM.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN₀ _)),?_⟩
  · unfold C
    linarith only [hCm,hCe]
  · unfold C
    linarith only [hCv,hCe]
  · intro s hs
    refine (hE s hs).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN₀ _))
    unfold C
    linarith only [hCv,hCm]

/-- At the LSY polynomial cutoff scales, the Gaussian comparison for the
uncompactified GOE heat shift has logarithmic variance and a mean bounded
by any positive power of the dimension. -/
theorem eventually_goe_rawHeatProfile_gaussian_log_bounds
    {q α κ δ : ℝ} (hq : 0 < q) (hq' : q < 1/128) (hα : 0 < α)
    (hSlack : α < 1-64*q) (hκ : 0 < κ) (hδ : 0 < δ) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, (time n : ℝ) = (n : ℝ)^(64*q-1) ∧
      time n ≤ cutoff n ∧ r n = κ*(n : ℝ)^(64*q+α-1)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let f := goeShiftHeatProfileTest (time n) density (cutoff n) (r n)
      let g := goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)
      let μ := goe n
      let m := ∫ w, shiftSpectralStatistic f w ∂μ
      let v := goeShiftGaussianVariance f
      c*Real.log (n : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ C*Real.log (n : ℝ) ∧
      |m| ≤ C*(n : ℝ)^δ ∧ ∀ s : ℝ, |s| ≤ (n : ℝ)^q →
        ‖charFun (μ.map (shiftSpectralStatistic g)) s - charFun (gaussianReal m v) s‖ ≤
          C*(n : ℝ)^(-3*q) := by
  have hBounds : ∀ᶠ n : ℕ in atTop,
      1*(n:ℝ)^(64*q-1) ≤ (time n:ℝ) ∧ (time n:ℝ) ≤ 1*(n:ℝ)^(64*q-1) ∧
      time n ≤ cutoff n ∧ κ*(n:ℝ)^(64*q+α-1) ≤ r n ∧ r n ≤ κ*(n:ℝ)^(64*q+α-1) := by
    filter_upwards [hScale] with n hs
    obtain ⟨ht,htc,hr⟩ := hs
    simp [ht,htc,hr]
  exact eventually_goe_rawHeatProfile_gaussian_log_bounds_of_bounded_clock hq hq' hα hSlack
    (show (0:ℝ)<1 by norm_num) hκ hκ hδ hρ time cutoff r hBounds

end LevyProbe
