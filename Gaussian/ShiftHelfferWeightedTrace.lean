module

public import Gaussian.ShiftHelfferWeighted
public import Gaussian.ShiftHelfferTrace
public import Reduction.SpectrumMeasurability
import Mathlib.Analysis.Normed.Group.Bounded

/-! Weighted expectations of the actual random-matrix spectral statistic. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace LevyProbe

/-- The unnormalized linear statistic with the eigenvalues counted with multiplicity. -/
def shiftSpectralStatistic {n : ℕ} (f : ℝ → ℝ) (w : UpperEntries n) : ℝ :=
  ∑ i, f (eigenvalue w i)

theorem measurable_shiftSpectralStatistic {n : ℕ} {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (shiftSpectralStatistic (n := n) f) :=
  Finset.measurable_sum _ fun i _ => hf.comp (measurable_eigenvalue i)

theorem abs_shiftSpectralStatistic_le {n : ℕ} {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ a, |f a| ≤ C) (w : UpperEntries n) :
    |shiftSpectralStatistic f w| ≤ (n : ℝ) * C := by
  unfold shiftSpectralStatistic
  calc
    |∑ i, f (eigenvalue w i)| ≤ ∑ i, |f (eigenvalue w i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum fun i _ => hC _
    _ = _ := by simp

/-- The finite-matrix formula can be averaged with a bounded complex weight.
The multiplication by the almost-analytic numerator is integrable in both
variables, including at arbitrarily small nonzero heights. -/
theorem integral_helfferDbarTwice_mul_weighted_trace
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ]
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y)
    {W : UpperEntries n → ℂ} (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hMW : ∀ w, ‖W w‖ ≤ M) :
    let H (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 *
      ∫ w, W w * Matrix.trace (resolventMatrix w p.1 p.2) ∂μ
    Integrable H ∧ (∫ p, H p) =
      Complex.ofReal (2 * Real.pi) * ∫ w, W w * (shiftSpectralStatistic f w : ℂ) ∂μ := by
  intro H
  let D (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  let G (i : Fin n) (p : ℝ × ℝ) (w : UpperEntries n) :=
    helfferScalarResolvent (eigenvalue w i) p.1 p.2
  let Q (i : Fin n) (p : ℝ × ℝ) := D p * ∫ w, W w * G i p w ∂μ
  have hF (i : Fin n) :=
    integral_helfferDbarTwice_mul_weighted_resolvent (μ := μ) hf hχ hfs hχs he hflat heven
      (measurable_eigenvalue i) hW hM hMW
  have hGI (p : ℝ × ℝ) (hp : p.2 ≠ 0) (i : Fin n) :
      Integrable (fun w => W w * G i p w) μ := by
    have hGm : Measurable (fun w => G i p w) := by
      have := measurable_eigenvalue i
      unfold G helfferScalarResolvent
      fun_prop
    refine (integrable_const (M * |p.2|⁻¹)).mono'
      (hW.mul hGm).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [norm_mul]
    exact mul_le_mul (hMW w) (norm_helfferScalarResolvent_le_inv_height _ _ hp)
      (norm_nonneg _) hM
  have hQ (p : ℝ × ℝ) : H p = ∑ i, Q i p := by
    by_cases hp : p.2 = 0
    · have hd : deriv χ 0 = 0 := deriv_helfferCutoff_eq_zero hflat (by simpa using he)
      have hD : D p = 0 := by simp [D, helfferDbarTwice, hp, hd]
      change D p * _ = _
      simp [Q, hD]
    · change D p * (∫ w, W w * Matrix.trace (resolventMatrix w p.1 p.2) ∂μ) = _
      simp_rw [trace_resolventMatrix_eq_sum_helfferScalarResolvent, Finset.mul_sum]
      rw [integral_finsetSum _ (fun i _ => hGI p hp i), Finset.mul_sum]
  have hQI (i : Fin n) : Integrable (Q i) := (hF i).1
  refine ⟨?_, ?_⟩
  · rw [show H = (fun p => ∑ i, Q i p) from funext hQ]
    exact integrable_finsetSum Finset.univ (fun i _ => hQI i)
  obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuous hf.continuous
  have hTest (i : Fin n) : Integrable (fun w => W w * (f (eigenvalue w i) : ℂ)) μ := by
    have hm : Measurable (fun w => ((f (eigenvalue w i) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hf.continuous.measurable.comp (measurable_eigenvalue i))
    refine (integrable_const (M * C)).mono'
      (hW.mul hm).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hMW w) (hC _) (norm_nonneg _) hM
  simp_rw [hQ, integral_finsetSum _ (fun i _ => hQI i)]
  calc
    _ = ∑ i : Fin n, Complex.ofReal (2 * Real.pi) *
      (∫ w, W w * (f (eigenvalue w i) : ℂ) ∂μ) :=
        Finset.sum_congr rfl fun i _ => (hF i).2
    _ = _ := by
      simp_rw [shiftSpectralStatistic, Complex.ofReal_sum, Finset.mul_sum]
      rw [integral_finsetSum _ (fun i _ => hTest i), Finset.mul_sum]

end LevyProbe
