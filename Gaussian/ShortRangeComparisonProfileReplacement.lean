module

public import Gaussian.ShortRangeComparisonProfileCollapse
public import Gaussian.TruncatedCauchyPositiveTimeVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform replacement of the shifted comparison profile by the actual continuum point source. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the observed shifted smoothing
differs from the physical cutoff point source by the logarithmic
initial-width error, the observation rigidity, and the smoothing-clock
shift. The constants are uniform on the specified positive time window. -/
theorem abs_shortRangeKernelCauchyComparisonPaths_profile_replacement_le
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right radius : ℕ)
    {scale amplitude : ℝ} (hScale : 0 ≤ scale) (hAmp : 0 < amplitude) (hNormalize : scale * amplitude = 1)
    (source : Fin n) (origin : ℝ) {mesh width C floor cap : ℝ} (hMesh : 0 < mesh)
    (hWidth : 0 < width) (hC : 0 ≤ C) (hFloor : 0 < floor)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (hWidthFloor : width ≤ Real.pi * (density : ℝ) * floor)
    (hCap : (density : ℝ) * cap ≤ (cutoff : ℝ))
    {s₀ s₁ t rigidity : ℝ} (h₀ : 0 < s₀) (h₀₁ : s₀ ≤ s₁) (hs₁ : s₁ ∈ Icc start last) (ht : s₁ ≤ t)
    (hTimeFloor : floor ≤ t - s₁ + s₀) (hTimeCap : t ≤ cap) (ω : Ω) (i : Fin n)
    (hRigid : |position t ω i - flatParticleGrid origin mesh i| ≤ rigidity) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right radius scale amplitude source
      origin mesh density cutoff s₀ s₁
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right radius scale (path ω))
    let γFloor := Real.pi * (density : ℝ) * floor
    let γCap := Real.pi * (density : ℝ) * cap
    let BF := 3 * Real.exp (2 * (Real.pi + 1)) * (Real.pi⁻¹ * γFloor⁻¹)
    let spaceConstant := 6 * Real.exp (2 * (Real.pi + 1)) / (Real.pi * γFloor^2)
    let timeConstant := ((density : ℝ) / Real.pi) *
      (36 * Real.exp (2 * (Real.pi + 1)) + (8 * Real.pi + 2) * Real.exp 2) / γFloor^2
    let ζ := mesh * truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff
      (flatParticleGrid origin mesh i - flatParticleGrid origin mesh source)
    (∀ j, U start s₁ j source ≤ C * mesh *
      (width / (width^2 + (mesh * ((j.val : ℝ) - (source.val : ℝ)))^2))) →
    |scale * p.value t ω i - ζ| ≤
      mesh * (16 * BF * C * (width / γFloor) * (2 + Real.log (γCap / width)) +
        spaceConstant * rigidity + timeConstant * (s₁ - s₀)) := by
  intro p U γFloor γCap BF spaceConstant timeConstant ζ hProfile
  let age := t - s₁ + s₀
  let γ := Real.pi * (density : ℝ) * age
  let u := 2 * age * (density : ℝ) / (cutoff : ℝ)
  let B := 3 * Real.exp (u * (Real.pi + 1)) * (Real.pi⁻¹ * γ⁻¹)
  let z := position t ω i - flatParticleGrid origin mesh source
  let z₀ := flatParticleGrid origin mesh i - flatParticleGrid origin mesh source
  let P := mesh * truncatedCauchyLebesgueDensity (Real.toNNReal age) density cutoff z
  have hDensity₀ : 0 < (density : ℝ) := hDensity
  have hCutoff₀ : 0 < (cutoff : ℝ) := hCutoff
  have hAgeTime : age ≤ t := by dsimp only [age]; linarith only [h₀₁]
  have hTimeL : floor ≤ t := hTimeFloor.trans hAgeTime
  have hClock : (density : ℝ) * max age t ≤ (cutoff : ℝ) := by
    rw [max_eq_right hAgeTime]
    exact (mul_le_mul_of_nonneg_left hTimeCap hDensity₀.le).trans hCap
  have hγF : 0 < γFloor := by unfold γFloor; positivity
  have hγLo : γFloor ≤ γ := mul_le_mul_of_nonneg_left hTimeFloor (by positivity)
  have hγHi : γ ≤ γCap := mul_le_mul_of_nonneg_left (hAgeTime.trans hTimeCap) (by positivity)
  have hγPos := hγF.trans_le hγLo
  have hU : u ≤ 2 := by
    apply (div_le_iff₀ hCutoff₀).mpr
    have h := (mul_le_mul_of_nonneg_left (hAgeTime.trans hTimeCap) hDensity₀.le).trans hCap
    nlinarith only [h]
  have hE : Real.exp (u * (Real.pi + 1)) ≤ Real.exp (2 * (Real.pi + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hU (by positivity))
  have hBF : B ≤ BF := by
    unfold B BF
    apply mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num)) _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hγPos hγF).mpr hγLo) (by positivity)
  have hWidthNow : width ≤ γ := hWidthFloor.trans hγLo
  have hLog : Real.log (γ / width) ≤ Real.log (γCap / width) :=
    Real.log_le_log (div_pos hγPos hWidth) (div_le_div_of_nonneg_right hγHi hWidth.le)
  have hLog₀ : 0 ≤ Real.log (γ / width) := Real.log_nonneg ((le_div_iff₀ hWidth).mpr (by simpa only [one_mul] using hWidthNow))
  have hCollapsed : |scale * p.value t ω i - P| ≤
      mesh * (16 * BF * C * (width / γFloor) * (2 + Real.log (γCap / width))) := by
    have h := abs_shortRangeKernelCauchyComparisonPaths_scaled_value_sub_pointSource_le path position r left right radius
      hScale hAmp hNormalize source origin hMesh hWidth hC hDensity hCutoff h₀ hs₁ ht hWidthNow ω i hProfile
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hMesh.le)
    change 16 * B * C * (width / γ) * (2 + Real.log (γ / width)) ≤ _
    have hLog' : 2 + Real.log (γ / width) ≤ 2 + Real.log (γCap / width) := by linarith only [hLog]
    apply mul_le_mul _ hLog' (by linarith only [hLog₀]) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBF (by norm_num)) hC)
      (div_le_div_of_nonneg_left hWidth.le hγF hγLo) (by positivity) (by positivity)
  have hShift : |P - ζ| ≤ mesh * (spaceConstant * rigidity + timeConstant * (s₁ - s₀)) := by
    have h := abs_sub_truncatedCauchyLebesgueDensity_le_space_time hDensity hCutoff hFloor hTimeFloor hTimeL hClock z z₀
    have hZ : |z - z₀| ≤ rigidity := by
      rw [show z - z₀ = position t ω i - flatParticleGrid origin mesh i by unfold z z₀; ring]
      exact hRigid
    have hT : |age - t| = s₁ - s₀ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hAgeTime)]
      unfold age; ring
    unfold P ζ
    rw [← mul_sub,abs_mul,abs_of_pos hMesh]
    apply mul_le_mul_of_nonneg_left _ hMesh.le
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hZ (by positivity))
      (by rw [hT]))
  refine ((abs_sub_le _ P _).trans (add_le_add hCollapsed hShift)).trans_eq ?_
  ring

end LevyProbe
