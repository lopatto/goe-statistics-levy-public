module

public import Gaussian.TruncatedCauchyFiniteSmoothing
import Gaussian.CauchyGeneratorEnvelope
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The cutoff equation for finite weighted continuum smoothing. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal BigOperators

namespace LevyProbe

/-- The second-difference kernel is integrable at zero for every twice
continuously differentiable function on the cutoff interval. -/
theorem integrableOn_truncatedCauchySymmetricDifference {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (cutoff : ℝ≥0) (x : ℝ) :
    IntegrableOn (fun z => (f (x+z)+f (x-z)-2*f x)/z^2) (Ioc 0 (cutoff : ℝ)) := by
  let η : ℝ := cutoff
  let F (z : ℝ) := (f (x+z)+f (x-z)-2*f x)/z^2
  have hCont : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 (by decide)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (x-η) (x+η)) hCont.continuousOn
  have hfCont := hf.continuous
  have hMeas : Measurable F := by unfold F; fun_prop
  have hBound (z : ℝ) (hz : z ∈ Ioc 0 η) : ‖F z‖ ≤ 2*M := by
    have hSecond (y : ℝ) (hy : y ∈ Icc (x-z) (x+z)) : |iteratedDeriv 2 f y| ≤ M := by
      have hLocal : y ∈ Icc (x-η) (x+η) :=
        ⟨(sub_le_sub_left hz.2 x).trans hy.1, hy.2.trans (add_le_add_right hz.2 x)⟩
      simpa only [Real.norm_eq_abs] using hM y hLocal
    have h := abs_symmetric_second_difference_le hf hz.1 hSecond
    have hzSq : 0 < z^2 := sq_pos_of_pos hz.1
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hzSq]
    exact (div_le_iff₀ hzSq).mpr h
  change Integrable F (volume.restrict (Ioc 0 η))
  exact (integrable_const (μ := volume.restrict (Ioc 0 η)) (2*M)).mono' hMeas.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono hBound)

variable {ι : Type*}

/-- The cutoff generator commutes with finite weighted sums of translated
cutoff kernels. The singular integrals are interpreted via the paired
second difference. -/
theorem truncatedCauchySymmetricGenerator_truncatedCauchyFiniteSmoothing
    (sites : Finset ι) (centers weights : ι → ℝ) {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (x : ℝ) :
    truncatedCauchySymmetricGenerator density cutoff
      (truncatedCauchyFiniteSmoothing sites centers weights time density cutoff) x =
      ∑ j ∈ sites, weights j * truncatedCauchySymmetricGenerator density cutoff
        (truncatedCauchyLebesgueDensity time density cutoff) (x-centers j) := by
  let p := truncatedCauchyLebesgueDensity time density cutoff
  let f := truncatedCauchyFiniteSmoothing sites centers weights time density cutoff
  let F (j : ι) (z : ℝ) := (p ((x-centers j)+z)+p ((x-centers j)-z)-2*p (x-centers j))/z^2
  have hp : ContDiff ℝ 2 p :=
    (contDiff_truncatedCauchyLebesgueDensity hTime hDensity hCutoff).of_le (by simp)
  have hInt (j : ι) : Integrable (fun z => weights j * F j z)
      (volume.restrict (Ioc 0 (cutoff : ℝ))) :=
    (integrableOn_truncatedCauchySymmetricDifference hp cutoff (x-centers j)).const_mul _
  have hEq (z : ℝ) : (f (x+z)+f (x-z)-2*f x)/z^2 = ∑ j ∈ sites, weights j * F j z := by
    dsimp only [f, F, truncatedCauchyFiniteSmoothing]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [show x+z-centers j = (x-centers j)+z by ring,
      show x-z-centers j = (x-centers j)-z by ring]
    ring
  unfold truncatedCauchySymmetricGenerator
  change (density : ℝ) * (∫ z in Ioc 0 (cutoff : ℝ), (f (x+z)+f (x-z)-2*f x)/z^2) =
    ∑ j ∈ sites, weights j * ((density : ℝ)*(∫ z in Ioc 0 (cutoff : ℝ), F j z))
  simp_rw [hEq]
  rw [integral_finsetSum sites (fun j _ => hInt j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  ring

/-- `universalityperturbation2`: the finite continuum smoothing at shifted
positive time solves the exact cutoff equation in the time variable used by
LSY v4 (3.100) and (3.125). -/
theorem hasDerivAt_shifted_time_truncatedCauchyFiniteSmoothing (sites : Finset ι)
    (centers weights : ι → ℝ) {time offset : ℝ} {density cutoff : ℝ≥0}
    (hTime : 0 < time+offset) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (x : ℝ) :
    HasDerivAt (fun t : ℝ => truncatedCauchyFiniteSmoothing sites centers weights
      (Real.toNNReal (t+offset)) density cutoff x)
      (truncatedCauchySymmetricGenerator density cutoff (truncatedCauchyFiniteSmoothing sites
        centers weights (Real.toNNReal (time+offset)) density cutoff) x) time := by
  have hBase := hasDerivAt_time_truncatedCauchyFiniteSmoothing sites centers weights hTime hDensity hCutoff x
  have h := hBase.comp time ((hasDerivAt_id time).add_const offset)
  have hPositive : 0 < Real.toNNReal (time+offset) := Real.toNNReal_pos.mpr hTime
  rw [truncatedCauchySymmetricGenerator_truncatedCauchyFiniteSmoothing sites centers weights
    hPositive hDensity hCutoff x]
  simpa only [Function.comp_def, id_eq, mul_one] using h

end LevyProbe
