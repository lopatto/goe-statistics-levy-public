module

public import Gaussian.CanonicalMixedBulkWindow
public import Gaussian.FreeSpectralMeasureNoAtoms
import Mathlib.Tactic.FieldSimp

/-! The actual mixed law inherits its initial all-height Poisson bound. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory

namespace LevyProbe

/-- The positive-height subordination displacement is at most the square root
of time. Consequently the original initial all-height pole bound controls
the physical evolved law at all bulk heights, including time zero. -/
theorem canonicalMixedBulkWindow_im_stieltjes_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {E R T t₀ c D b V P ρ₀ : ℝ}
    (hBulk : CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) {z : ℂ} (hz : 0 < z.im)
    (hEnergy : |z.re-E| ≤ 2*R) :
    (freeSpectralMeasureStieltjes μ t z).im ≤ V := by
  by_cases h0 : t = 0
  · rw [h0,freeSpectralMeasureStieltjes_zero μ hz]
    exact (hBulk.initialPole z hz
      (hEnergy.trans (le_add_of_nonneg_right (Real.sqrt_nonneg T)))).1
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
  let m := freeSpectralMeasureStieltjes μ t z
  let w := z+(t:ℂ)*m
  obtain ⟨hm,hFix⟩ := freeSpectralMeasureStieltjes_spec μ ht.1 hz
  have hw : 0 < w.im := by
    dsimp only [w]
    rw [Complex.add_im,Complex.im_ofReal_mul]
    exact add_pos_of_pos_of_nonneg hz (mul_nonneg ht.1 hm.le)
  have hSq : t*Real.sqrt t⁻¹ = Real.sqrt t := by
    rw [Real.sqrt_inv,← div_eq_mul_inv]
    exact (div_eq_iff (Real.sqrt_pos.mpr ht₀).ne').mpr (Real.mul_self_sqrt ht.1).symm
  have hShift : t*|m.re| ≤ Real.sqrt t := calc
    _ ≤ t*‖m‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) ht.1
    _ ≤ t*Real.sqrt t⁻¹ := mul_le_mul_of_nonneg_left
      (norm_freeSpectralMeasureStieltjes_le_sqrt_inv_time μ ht₀ hz) ht.1
    _ = _ := hSq
  have hNear : |w.re-E| ≤ 2*R+Real.sqrt T := by
    dsimp only [w]
    rw [Complex.add_re,Complex.re_ofReal_mul,add_sub_right_comm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg ht.1]
    exact add_le_add hEnergy (hShift.trans (Real.sqrt_le_sqrt ht.2))
  have h := (hBulk.initialPole w hw hNear).1
  exact hFix ▸ h

end LevyProbe
