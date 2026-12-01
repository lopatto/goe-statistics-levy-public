module

public import Gaussian.FreeSpectralMeasureLaw
public import Gaussian.PoissonMassCutoffs
import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! The actual positive-time free spectral law has no atoms. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- A variance-time bound on the physical transform is valid uniformly
as the external height tends to zero. -/
theorem norm_freeSpectralMeasureStieltjes_le_sqrt_inv_time
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : 0 < z.im) :
    ‖freeSpectralMeasureStieltjes μ t z‖ ≤ Real.sqrt t⁻¹ := by
  obtain ⟨hm,hM⟩ := freeSpectralMeasureStieltjes_spec μ ht.le hz
  have hSq := sq_norm_subordination_le_inv_time μ ht hz.le hm hM
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    (hSq.trans_eq (Real.sq_sqrt (inv_nonneg.mpr ht.le)).symm)

/-- The physical probability law charges no singleton at positive variance time. -/
theorem nullSingletonClass_of_freeSpectralMeasureStieltjes_eq (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t)
    (hRep : ∀ z : ℂ, 0 < z.im → freeSpectralMeasureStieltjes μ t z = spectralMeasureStieltjes ν z) :
    NullSingletonClass ν := by
  refine ⟨fun E => ?_⟩
  let C := Real.sqrt t⁻¹
  have hC : 0 < C := Real.sqrt_pos.mpr (inv_pos.mpr ht)
  have hB (η : ℝ) (hη : 0 < η) : ν.real {E} ≤ η*C := by
    have hz : 0 < (⟨E,η⟩ : ℂ).im := hη
    have hTop := ((Complex.im_le_norm _).trans
      (norm_freeSpectralMeasureStieltjes_le_sqrt_inv_time μ ht hz))
    rw [hRep _ hz] at hTop
    have h := measureReal_ball_mul_poissonFloor_le_im_spectralMeasureStieltjes ν (E := E)
      (r := 0) hη le_rfl
    simp only [sub_zero,add_zero,Icc_self,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add] at h
    have he : η/η^2 = η⁻¹ := by field_simp [hη.ne']
    rw [he,← div_eq_mul_inv] at h
    exact (div_le_iff₀ hη).mp (h.trans hTop) |>.trans_eq (by ring)
  apply (measureReal_eq_zero_iff (measure_ne_top ν _)).mp
  refine le_antisymm ?_ (by positivity)
  by_contra! hPos
  have h := hB (ν.real {E}/(2*C)) (div_pos hPos (by positivity))
  have he : (ν.real {E}/(2*C))*C = ν.real {E}/2 := by field_simp [hC.ne']
  rw [he] at h
  linarith only [h,hPos]

end LevyProbe
