module

public import Gaussian.ExponentialDerivativeTail
public import Gaussian.TruncatedCauchyDerivativeProfile
public import Gaussian.TruncatedCauchyDensityTail
import Gaussian.CauchySpatialDerivatives

/-! Exponential spatial derivative estimates on the cutoff scale. -/

@[expose] public section

noncomputable section

open ProbabilityTheory
open scoped NNReal Nat

namespace LevyProbe

private theorem cauchyPDFReal_le_sup {scale : ℝ≥0} (hs : 0 < scale) (x : ℝ) :
    cauchyPDFReal 0 scale x ≤ Real.pi⁻¹ * (scale : ℝ)⁻¹ := by
  have h := abs_iteratedDeriv_cauchyPDFReal_le_uniform hs 0 x
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, one_mul] at h
  exact (le_abs_self _).trans h

/-- `universalityperturbation2`: a spatially uniform bound on each derivative
of the positive-time cutoff Cauchy density. -/
theorem abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le_uniform {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (k : ℕ) (x : ℝ) :
    let γ := Real.pi * (density : ℝ) * (time : ℝ)
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    |iteratedDeriv k (truncatedCauchyLebesgueDensity time density cutoff) x| ≤
      3 * Real.exp (u * (Real.pi+1)) * ((k.factorial : ℝ) / γ^k) * (Real.pi⁻¹ * γ⁻¹) := by
  let γ := Real.pi * (density : ℝ) * (time : ℝ)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hScale : 0 < Real.toNNReal γ := Real.toNNReal_pos.mpr hγ
  have h := abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le hTime hDensity hCutoff k x
  dsimp only at h
  have hSup := cauchyPDFReal_le_sup hScale x
  change _ ≤ 3 * Real.exp (_ * (Real.pi+1)) * ((k.factorial : ℝ) / γ^k) * (Real.pi⁻¹ * γ⁻¹)
  change |iteratedDeriv k _ x| ≤
    3 * Real.exp (_ * (Real.pi+1)) * ((k.factorial : ℝ) / (Real.toNNReal γ : ℝ)^k) *
      cauchyPDFReal 0 (Real.toNNReal γ) x at h
  rw [Real.coe_toNNReal _ hγ.le] at h hSup
  exact h.trans (mul_le_mul_of_nonneg_left hSup (by positivity))

/-- `universalityperturbation2`: the exponential cutoff density estimate at
all spatial points, with the time-scale prefactor in LSY v4 (3.95). -/
theorem abs_truncatedCauchyLebesgueDensity_le_exp_tail {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (x : ℝ) :
    let γ := Real.pi * (density : ℝ) * (time : ℝ)
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    |truncatedCauchyLebesgueDensity time density cutoff x| ≤
      8 * Real.exp u * (Real.pi⁻¹ * γ⁻¹) * Real.exp (-|x| / (3 * (cutoff : ℝ))) := by
  let γ := Real.pi * (density : ℝ) * (time : ℝ)
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let half : ℝ≥0 := time / 2
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hCutoff' : 0 < (cutoff : ℝ) := hCutoff
  have hScale : 0 < Real.toNNReal γ := Real.toNNReal_pos.mpr hγ
  rw [abs_of_nonneg ((truncatedCauchyLebesgueDensity_spec hTime hDensity hCutoff).1 x)]
  change _ ≤ 8 * Real.exp u * (Real.pi⁻¹ * γ⁻¹) * Real.exp (-|x| / (3 * (cutoff : ℝ)))
  by_cases hx : x = 0
  · subst x
    rw [abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    have hSup := cauchyPDFReal_le_sup hScale 0
    rw [Real.coe_toNNReal _ hγ.le] at hSup
    calc
      _ ≤ Real.exp u * cauchyPDFReal 0 (Real.toNNReal γ) 0 :=
        truncatedCauchyLebesgueDensity_le_cauchyPDF hTime hDensity hCutoff 0
      _ ≤ Real.exp u * (Real.pi⁻¹ * γ⁻¹) :=
        mul_le_mul_of_nonneg_left hSup (Real.exp_pos _).le
      _ ≤ _ := by
        have hNonneg : 0 ≤ Real.exp u * (Real.pi⁻¹ * γ⁻¹) := by positivity
        nlinarith only [hNonneg]
  · have hTail := truncatedCauchyLebesgueDensity_exp_tail hTime hDensity hCutoff hx
    change _ ≤ 4 * (Real.exp (2 * (half : ℝ) * (density : ℝ) / (cutoff : ℝ)) *
      (Real.pi⁻¹ * (Real.pi * (density : ℝ) * (half : ℝ))⁻¹)) *
        Real.exp ((2 * (half : ℝ) * (density : ℝ) - |x|/3) / (cutoff : ℝ)) at hTail
    have hHalf : (half : ℝ) = (time : ℝ)/2 := by simp [half]
    have hRateHalf : 2 * (half : ℝ) * (density : ℝ) / (cutoff : ℝ) = u/2 := by
      rw [hHalf]
      dsimp only [u]
      ring
    have hScaleHalf : Real.pi * (density : ℝ) * (half : ℝ) = γ/2 := by
      rw [hHalf]
      dsimp only [γ]
      ring
    have hSplit : (2 * (half : ℝ) * (density : ℝ) - |x|/3) / (cutoff : ℝ) =
        u/2 + -|x|/(3 * (cutoff : ℝ)) := by
      rw [sub_div, hRateHalf]
      field_simp [hCutoff'.ne']
      ring
    have hScaleHalfInv : (γ/2)⁻¹ = 2*γ⁻¹ := by rw [inv_div, div_eq_mul_inv]
    have hExpDouble : Real.exp (u/2) * Real.exp (u/2) = Real.exp u := by
      rw [← Real.exp_add, add_halves]
    rw [hRateHalf, hScaleHalf, hScaleHalfInv, hSplit, Real.exp_add] at hTail
    refine hTail.trans_eq ?_
    calc
      _ = 8 * (Real.exp (u/2) * Real.exp (u/2)) * (Real.pi⁻¹ * γ⁻¹) *
        Real.exp (-|x|/(3 * (cutoff : ℝ))) := by ring
      _ = _ := by rw [hExpDouble]

/-- `universalityperturbation2`: every fixed spatial derivative is exponentially
small at distances beyond the cutoff scale, with explicit coefficients from
the time-scale derivative bounds and the exponential density estimate. -/
theorem abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le_exp_tail {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (k : ℕ) (x : ℝ) :
    let γ := Real.pi * (density : ℝ) * (time : ℝ)
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    let width := 3 * (cutoff : ℝ)
    let C := 8 * Real.exp u * (Real.pi⁻¹ * γ⁻¹)
    let M := fun j : ℕ => Real.toNNReal
      (3 * Real.exp (u * (Real.pi+1)) * ((j.factorial : ℝ) / γ^j) * (Real.pi⁻¹ * γ⁻¹))
    |iteratedDeriv k (truncatedCauchyLebesgueDensity time density cutoff) x| ≤
      exponentialDerivativeTailConstant width C M k * Real.exp (-|x| / (2^k * width)) := by
  let γ := Real.pi * (density : ℝ) * (time : ℝ)
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let width := 3 * (cutoff : ℝ)
  let C := 8 * Real.exp u * (Real.pi⁻¹ * γ⁻¹)
  let M := fun j : ℕ => Real.toNNReal
    (3 * Real.exp (u * (Real.pi+1)) * ((j.factorial : ℝ) / γ^j) * (Real.pi⁻¹ * γ⁻¹))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hWidth : 0 < width := by dsimp [width]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hGlobal (j : ℕ) (y : ℝ) :
      |iteratedDeriv j (truncatedCauchyLebesgueDensity time density cutoff) y| ≤ (M j : ℝ) := by
    dsimp only [M]
    rw [Real.coe_toNNReal _ (by positivity)]
    exact abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le_uniform hTime hDensity hCutoff j y
  exact abs_iteratedDeriv_le_exp_tail
    (contDiff_truncatedCauchyLebesgueDensity hTime hDensity hCutoff) hWidth hC
    (abs_truncatedCauchyLebesgueDensity_le_exp_tail hTime hDensity hCutoff) hGlobal k x

end LevyProbe
