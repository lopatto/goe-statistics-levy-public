module

public import Gaussian.DeformedShiftCavityRadiusMean
public import Gaussian.DeformedShiftResponseMean
import Gaussian.GOEConditioning

/-! The expected native response can use the clipped Cauchy disk in
the actual T2 Wick coefficient. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- At a clipped native radius, the expected response differs from
the free response only by the measured differentiated cavity error. -/
theorem norm_integral_deformedShiftSchurTraceResponse_sub_freeDeriv_le_of_radius
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hRη : R ≤ |z.im|/2)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ v ∈ Metric.sphere z R,
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    ‖(∫ w, deformedShiftSchurTraceResponse w i z.re z.im ∂gaussianFrom u t)-
      (t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤
      t*(2*K/((n : ℝ)*|z.im| * R)+(5/|z.im|^2)*(gaussianFrom u t).real Gᶜ) := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let S (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z
  let D := deriv (deformedFreeStieltjesComplex u t) z
  have hS : Integrable S μ := (integrable_const ((|z.im|⁻¹)^2)).mono'
    (measurable_normalizedMinorResolventSquareTraceComplex i hz).aestronglyMeasurable
    (ae_of_all _ fun w => norm_normalizedMinorResolventSquareTraceComplex_le w i hz)
  have hI : (∫ w, S w ∂μ)-D = ∫ w, S w-D ∂μ := by
    rw [integral_sub hS (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [integral_deformedShiftSchurTraceResponse_eq_minorSquareTrace u hu i ht.le hz,← mul_sub]
  change ‖(t : ℂ)*((∫ w, S w ∂μ)-D)‖ ≤ _
  rw [hI,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (integral_norm_minorSquare_sub_freeDeriv_le_of_radius u i ht hz hK hR hRη hG hLocal)) ht.le

end LevyProbe
