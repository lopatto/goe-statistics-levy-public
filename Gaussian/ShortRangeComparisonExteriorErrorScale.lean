module

public import Gaussian.ShortRangeComparisonActualDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorbing exterior comparison errors at any desired polynomial order. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The entire exterior term in the signed comparison drift fits into
one small profile amplitude times a polynomial envelope. No tiny near
gap enters that envelope. -/
theorem shortRangeComparison_exterior_drift_error_le {scale ranks E gen gapInv force : ℝ}
    (hScale₁ : scale ≤ 1) (hCount : scale * ranks ≤ 1)
    (hE : 0 ≤ E) (hE₁ : E ≤ 1) (hGap : 0 ≤ gapInv) (hForce : 0 ≤ force) :
    2 * (scale * ((ranks * E^2) / (4 * (1/10 : ℝ)) + 2 * (ranks * E * E)) +
      E * (gen + E * (scale * (ranks * gapInv) + force))) + 2 * scale * (E * E + E^2) ≤
      E * (13 + 2 * gen + 2 * gapInv + 2 * force) := by
  have hE₂ := mul_le_mul_of_nonneg_right hE₁ hE
  have hG := mul_le_mul_of_nonneg_right hCount hGap
  have hQ := mul_le_mul_of_nonneg_right hCount (show 0 ≤ 9 * E^2 by positivity)
  have hD := mul_le_mul_of_nonneg_right hG (show 0 ≤ 2 * E^2 by positivity)
  have hI := mul_le_mul_of_nonneg_right hScale₁ (show 0 ≤ 4 * E^2 by positivity)
  have hBound := mul_le_mul_of_nonneg_left hE₂ (show 0 ≤ 13 + 2 * gapInv + 2 * force by positivity)
  norm_num only [div_div_eq_mul_div,one_mul] at *
  nlinarith only [hQ,hD,hI,hBound]

/-- A prescribed faster exterior amplitude absorbs a common polynomial
bound on the exterior defect envelope. -/
theorem shortRangeComparison_exterior_drift_error_le_power {N E envelope K P D exponent : ℝ}
    (hN : 0 < N) (hEnvelope : 0 ≤ envelope) (hK : 0 ≤ K)
    (hTail : E ≤ K * N^(-(D + exponent))) (hPoly : envelope ≤ P * N^exponent) :
    E * envelope ≤ (K * P) * N^(-D) := by
  apply (mul_le_mul hTail hPoly hEnvelope (by positivity)).trans_eq
  rw [show K * N^(-(D + exponent)) * (P * N^exponent) =
      (K * P) * (N^(-(D + exponent)) * N^exponent) by ring,
    ← Real.rpow_add hN,show -(D + exponent) + exponent = -D by ring]

end LevyProbe
