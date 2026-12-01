module

public import Gaussian.FreeSpectralMeasureCDFRepresentation
public import Mathlib.Probability.CDF

/-! The exact mixed free law and its closed left cumulative distribution. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The physical free spectral probability distribution, with its actual
starting law at variance time zero. -/
def freeSpectralMeasureLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) : Measure ℝ := by
  classical
  exact if ht : 0 < t then (exists_probabilityMeasure_with_freeSpectralMeasureStieltjes μ ht.le).choose
    else μ

instance freeSpectralMeasureLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    IsProbabilityMeasure (freeSpectralMeasureLaw μ t) := by
  classical
  unfold freeSpectralMeasureLaw
  split_ifs with ht
  · exact (exists_probabilityMeasure_with_freeSpectralMeasureStieltjes μ ht.le).choose_spec.1
  · infer_instance

@[simp] theorem freeSpectralMeasureLaw_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    freeSpectralMeasureLaw μ 0 = μ := by
  classical
  simp only [freeSpectralMeasureLaw,lt_irrefl,dite_false]

/-- The constructed probability law has the exact physical transform. -/
theorem freeSpectralMeasureLaw_stieltjes (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    spectralMeasureStieltjes (freeSpectralMeasureLaw μ t) z = freeSpectralMeasureStieltjes μ t z := by
  classical
  rcases eq_or_lt_of_le ht with he | hP
  · subst t
    rw [freeSpectralMeasureLaw_zero,freeSpectralMeasureStieltjes_zero μ hz]
  · unfold freeSpectralMeasureLaw
    rw [dite_eq_left hP]
    exact ((exists_probabilityMeasure_with_freeSpectralMeasureStieltjes μ hP.le).choose_spec.2 z hz).symm

/-- An atomless probability measure has a continuous closed left mass. -/
theorem continuous_measureReal_Iic_of_nullSingleton (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : Continuous (fun E => ν.real (Iic E)) := by
  have hF : Continuous (cdf ν : ℝ → ℝ) := by
    refine continuous_iff_continuousAt.mpr fun E => continuousAt_iff_continuous_left'_right'.mpr ⟨?_,?_⟩
    · apply (monotone_cdf ν).continuousWithinAt_Iio_iff_leftLim_eq.mpr
      have h := (cdf ν).measure_singleton E
      rw [measure_cdf,(show ν {E} = 0 from measure_singleton E)] at h
      have hNonneg := sub_nonneg.mpr ((monotone_cdf ν).leftLim_le (le_refl E))
      have hZero : cdf ν E-Function.leftLim (cdf ν) E = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.mp h.symm) hNonneg
      exact (sub_eq_zero.mp hZero).symm
    · exact ((cdf ν).right_continuous E).mono Ioi_subset_Ici_self
  have hEq : (fun E => ν.real (Iic E)) = (cdf ν : ℝ → ℝ) := funext fun E => (cdf_eq_real ν E).symm
  rwa [hEq]

/-- The physical free CDF is continuous at every energy at positive time. -/
theorem continuous_freeSpectralMeasureLaw_CDF (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) : Continuous (fun E => (freeSpectralMeasureLaw μ t).real (Iic E)) := by
  let ν := freeSpectralMeasureLaw μ t
  let _ : NullSingletonClass ν := nullSingletonClass_of_freeSpectralMeasureStieltjes_eq μ ν ht
    (fun _ hz => (freeSpectralMeasureLaw_stieltjes μ ht.le hz).symm)
  exact continuous_measureReal_Iic_of_nullSingleton ν

/-- The logarithmic primitive of the actual mixed law equals its fixed rank
CDF wherever the physical branch stays at positive internal height. -/
theorem freeSpectralMeasureLaw_CDF_eq_physical (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) {E : ℝ} {m : ℂ} (hH : 0 < ((E : ℂ)+(t : ℂ)*m).im)
    (hL : Tendsto (fun η : ℝ => freeSpectralMeasureStieltjes μ t ((E : ℂ)+(η : ℂ)*Complex.I))
      (nhdsWithin 0 (Ioi 0)) (nhds m)) :
    (freeSpectralMeasureLaw μ t).real (Iic E) = spectralMeasureFreeCDFAt μ t (E : ℂ) m :=
  (spectralMeasureFreeCDFAt_eq_measureReal_Iic_of_boundary μ (freeSpectralMeasureLaw μ t) ht
    (fun _ hz => (freeSpectralMeasureLaw_stieltjes μ ht.le hz).symm) hH hL).symm

end LevyProbe
