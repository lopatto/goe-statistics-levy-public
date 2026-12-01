module

public import Gaussian.ShortRangeCauchyProfileBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical Cauchy profile envelope from the finite kernel peak and inverse-square tail. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The discrete peak and inverse-square tail combine on the physical
grid. The coefficient keeps the exact density and label-threshold
conversion needed by the clipped first moment. -/
theorem shortRange_kernel_le_physical_cauchy_envelope
    {N ρ mesh time distance R peak tail entry : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (hTime : 0 < time) (hDist : 0 ≤ distance)
    (hPeak₀ : 0 ≤ peak) (hTail₀ : 0 ≤ tail) (hMesh : mesh = (N * ρ)⁻¹)
    (hPeak : entry ≤ peak / (N * time))
    (hFar : R * (N * time) < distance → entry ≤ tail * (N * time) / distance^2) :
    let ratio := max 1 (R / ρ)
    let C := max (peak * ρ * (1 + ratio^2)) (2 * tail / ρ)
    entry ≤ C * mesh * (time / (time^2 + (mesh * distance)^2)) := by
  intro ratio C
  have hMesh₀ : 0 < mesh := by rw [hMesh]; positivity
  have hRatio : 1 ≤ ratio := le_max_left _ _
  have hRatioR : R ≤ ratio * ρ := (div_le_iff₀ hρ).mp (le_max_right _ _)
  have hPeak' : entry ≤ (peak * ρ * mesh) / time := hPeak.trans_eq (by
    rw [hMesh]
    field_simp [hN.ne',hρ.ne',hTime.ne'])
  have hFar' : ratio * time < mesh * distance →
      entry ≤ (tail * mesh / ρ) * time / (mesh * distance)^2 := by
    intro hDist'
    have hWide := mul_lt_mul_of_pos_left hDist' (mul_pos hN hρ)
    have hre : (N * ρ) * (mesh * distance) = distance := by rw [hMesh,← mul_assoc,mul_inv_cancel₀ (mul_pos hN hρ).ne',one_mul]
    rw [hre] at hWide
    have hr := mul_le_mul_of_nonneg_right hRatioR (mul_nonneg hN.le hTime.le)
    have hThreshold : R * (N * time) < distance := lt_of_le_of_lt
      (hr.trans_eq (by ring)) hWide
    have hDistance : 0 < distance := by
      have hNZ : 0 < mesh * distance := lt_trans (mul_pos (zero_lt_one.trans_le hRatio) hTime) hDist'
      exact pos_of_mul_pos_right hNZ hMesh₀.le
    refine (hFar hThreshold).trans_eq ?_
    rw [hMesh]
    field_simp [hN.ne',hρ.ne',hDistance.ne']
  have h := le_shortRangeCauchyProfile_of_peak_far hTime (mul_nonneg hMesh₀.le hDist) hRatio
    (by positivity : 0 ≤ peak * ρ * mesh) (by positivity : 0 ≤ tail * mesh / ρ) hPeak' hFar'
  have hConst : max (peak * ρ * mesh * (1 + ratio^2)) (2 * (tail * mesh / ρ)) = C * mesh := by
    unfold C
    rw [max_mul_of_nonneg _ _ hMesh₀.le]
    congr 1 <;> ring
  rw [hConst] at h
  exact h.trans_eq (mul_div_assoc _ _ _)

end LevyProbe
