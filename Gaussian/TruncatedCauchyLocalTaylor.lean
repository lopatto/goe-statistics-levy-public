module

public import Gaussian.CauchyGridMass
public import Gaussian.TruncatedCauchyFiniteSmoothing
public import Gaussian.ShortRangeLocalTaylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local spatial curvature for sampling the continuum smoothing at a pair of particles. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

variable {ι : Type*}

/-- `universalityperturbation2`: the Cauchy envelope at the initial
point controls the cutoff smoothing's second derivative throughout a
particle gap of at most one Cauchy scale. -/
theorem abs_iteratedDeriv_two_truncatedCauchyFiniteSmoothing_near_le (sites : Finset ι)
    (centers weights : ι → ℝ) {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) {x y : ℝ}
    (hNear : |y - x| ≤ Real.pi * (density : ℝ) * (time : ℝ)) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    |iteratedDeriv 2 (truncatedCauchyFiniteSmoothing sites centers weights time density cutoff) y| ≤
      (18 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)^2) *
        ∑ j ∈ sites, |weights j| * cauchyPDFReal 0 γ (x - centers j) := by
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let C := 3 * Real.exp (u * (Real.pi + 1)) * (2 / (γ : ℝ)^2)
  let P (z : ℝ) := ∑ j ∈ sites, |weights j| * cauchyPDFReal 0 γ (z - centers j)
  have hγ : 0 < γ := Real.toNNReal_pos.mpr (by positivity)
  have hγReal : (γ : ℝ) = Real.pi * (density : ℝ) * (time : ℝ) := Real.coe_toNNReal _ (by positivity)
  have hP : P y ≤ 3 * P x := by
    simp only [P, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hTerm := cauchyPDFReal_le_three_mul_of_abs_sub_le hγ (y - centers j) (x - centers j) (by
      rw [show y - centers j - (x - centers j) = y - x by ring, hγReal]
      exact hNear)
    simpa only [mul_left_comm 3 (|weights j|)] using
      mul_le_mul_of_nonneg_left hTerm (abs_nonneg (weights j))
  have h := abs_iteratedDeriv_truncatedCauchyFiniteSmoothing_le_cauchy
    sites centers weights hTime hDensity hCutoff 2 y
  have hBound : |iteratedDeriv 2 (truncatedCauchyFiniteSmoothing sites centers weights time density cutoff) y| ≤
      C * P y := by
    norm_num [C, P, γ, u] at h ⊢
    exact h
  change _ ≤ (18 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)^2) * P x
  exact (hBound.trans (mul_le_mul_of_nonneg_left hP (by dsimp [C]; positivity))).trans_eq (by
    dsimp [C]
    ring)

/-- `universalityperturbation2`: the two close-edge Taylor errors of the
sampled continuum smoothing, in the inverse-gap form used by the
weighted short-range comparison. -/
theorem truncatedCauchyFiniteSmoothing_local_taylor (sites : Finset ι)
    (centers weights : ι → ℝ) {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) {x y A : ℝ}
    (hNear : |y - x| ≤ Real.pi * (density : ℝ) * (time : ℝ)) (hA : A * (x - y) = 1) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    let F := truncatedCauchyFiniteSmoothing sites centers weights time density cutoff
    let curvature := (18 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)^2) *
        ∑ j ∈ sites, |weights j| * cauchyPDFReal 0 γ (x - centers j)
    |(deriv F x - deriv F y) * A| ≤ curvature ∧
      |F y - F x + deriv F x * (x - y)| ≤ curvature * (x - y)^2 := by
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let F := truncatedCauchyFiniteSmoothing sites centers weights time density cutoff
  let curvature := (18 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)^2) *
        ∑ j ∈ sites, |weights j| * cauchyPDFReal 0 γ (x - centers j)
  have hF : ContDiff ℝ 2 F := (contDiff_truncatedCauchyFiniteSmoothing sites centers weights
    hTime hDensity hCutoff).of_le (by simp)
  have hf (z : ℝ) (_ : z ∈ uIcc x y) : HasDerivAt F (deriv F z) z :=
    (hF.differentiable (by decide) z).hasDerivAt
  have hg (z : ℝ) (_ : z ∈ uIcc x y) : HasDerivAt (deriv F) (iteratedDeriv 2 F z) z := by
    simpa only [show (2 : ℕ) = 0 + 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_zero] using
      (hF.differentiable_deriv_two z).hasDerivAt
  have hBound (z : ℝ) (hz : z ∈ uIcc x y) : |iteratedDeriv 2 F z| ≤ curvature :=
    abs_iteratedDeriv_two_truncatedCauchyFiniteSmoothing_near_le sites centers weights hTime hDensity hCutoff
      ((abs_sub_left_of_mem_uIcc hz).trans hNear)
  obtain ⟨hGrad, hRem⟩ := shortRange_local_taylor hf hg hBound
  constructor
  · have hMul : |A| * |y - x| = 1 := by
      rw [abs_sub_comm y x, ← abs_mul, hA, abs_one]
    have h := mul_le_mul_of_nonneg_right hGrad (abs_nonneg A)
    rw [mul_assoc, mul_comm |y - x| |A|, hMul, mul_one] at h
    rw [abs_sub_comm (deriv F y) (deriv F x)] at h
    change |(deriv F x - deriv F y) * A| ≤ curvature
    rwa [abs_mul]
  · rwa [show F y - F x + deriv F x * (x - y) = F y - F x - deriv F x * (y - x) by ring,
      sub_sq_comm x y]

end LevyProbe
