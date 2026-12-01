module

public import Gaussian.DeformedShiftHolomorphicLoop
public import Gaussian.DeformedShiftExpectedLoopStability
public import Gaussian.DeformedShiftT1TraceMoment
public import Gaussian.DeformedShiftT1MeasuredAggregate
import Gaussian.GOEConditioning

/-! Given Schur stability, T1 is a holomorphic
quantitative error in the original full covariance equation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace LevyProbe

/-- The exact residual after dividing the T2 phase replacement by the
actual expected Schur stability. -/
def deformedShiftT1SolvedResidual {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℂ :=
  let μ := gaussianFrom u t
  shiftComplexResolventCovariance μ (shiftSpectralPhase μ f s) z-
    deformedShiftT2PhaseCovarianceComplex μ f s z/(1-deformedShiftExpectedSchurResponse u t z)

/-- On the physical upper half-plane, the pointwise covariance residual
is bounded by the sum of the actual T1 site errors divided by stability. -/
theorem norm_deformedShiftT1SolvedResidual_le_of_site_sum
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) (t : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (s : ℝ) {z : ℂ} (hz : 0 < z.im) {b R : ℝ} (hb : 0 < b)
    (hStable : b ≤ ‖1-deformedShiftExpectedSchurResponse u t z‖) :
    let μ := gaussianFrom u t
    let m (w : UpperEntries n) := traceResolvent w z.re z.im
    let D (i : Fin n) (w : UpperEntries n) := diagonalResolvent w i z.re z.im-
      (∫ y, diagonalResolvent y i z.re z.im ∂μ)
    let W := shiftSpectralPhase μ f s
    let P (i : Fin n) := deformedShiftMinorPhase μ f i s
    let v (i : Fin n) := (t : ℂ)/(deformedShiftMeanSchurDenominator u i t z)^2
    (∑ i, ‖(∫ w, P i w*D i w ∂μ)-v i*(∫ w, W w*(m w-(∫ y, m y ∂μ)) ∂μ)‖) ≤ R →
    ‖deformedShiftT1SolvedResidual u t f s z‖ ≤ R/b := by
  intro μ m D W P v hSum
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let r (i : Fin n) := ‖(∫ w, P i w*D i w ∂μ)-v i*(∫ w, W w*(m w-(∫ y, m y ∂μ)) ∂μ)‖
  have hQ : (n : ℂ)⁻¹*∑ i, v i = deformedShiftExpectedSchurResponse u t z := by
    unfold v deformedShiftExpectedSchurResponse
    simp only [div_eq_mul_inv,inv_pow,← Finset.mul_sum]
    ring
  have hZ := shiftComplexResolventCovariance_eq_height (μ := μ)
    (measurable_shiftSpectralPhase μ hf s) zero_le_one (fun w => (norm_shiftSpectralPhase μ f s w).le)
    z.re hz.ne'
  have hT := deformedShiftT2PhaseCovarianceComplex_eq_height μ f s z.re z.im
  rw [Complex.re_add_im] at hZ hT
  have h := norm_shiftResolventCovariance_sub_T2_div_stability_le (μ := μ)
    hn hf s z.re hz v r hb (fun _ => le_rfl) (by
      change b ≤ ‖1-((n : ℂ)⁻¹*∑ i, v i)‖
      rw [hQ]
      exact hStable)
  dsimp only at h
  rw [hQ,← hZ,← hT] at h
  exact h.trans (div_le_div_of_nonneg_right hSum hb.le)

/-- The diagonal covariance reflects exactly with its conjugated weight. -/
theorem shiftDiagonalResolventCovarianceComplex_conj {n : ℕ}
    (μ : Measure (UpperEntries n)) (i : Fin n) (W : UpperEntries n → ℂ) (z : ℂ) :
    shiftDiagonalResolventCovarianceComplex μ i W (conj z) =
      conj (shiftDiagonalResolventCovarianceComplex μ i (fun w => conj (W w)) z) := by
  unfold shiftDiagonalResolventCovarianceComplex
  simp_rw [← integral_conj,map_mul,map_sub,Complex.conj_conj,diagonalResolventComplex_conj]
  rw [integral_conj]

/-- The finite T2 phase difference has the actual reflection law at the
opposite characteristic frequency. -/
theorem deformedShiftT2PhaseCovarianceComplex_conj {n : ℕ}
    (μ : Measure (UpperEntries n)) (f : ℝ → ℝ) (s : ℝ) (z : ℂ) :
    deformedShiftT2PhaseCovarianceComplex μ f s (conj z) =
      conj (deformedShiftT2PhaseCovarianceComplex μ f (-s) z) := by
  unfold deformedShiftT2PhaseCovarianceComplex
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shiftDiagonalResolventCovarianceComplex_conj]
  congr 2
  funext w
  simp only [Pi.sub_apply,map_sub,conj_shiftSpectralPhase,deformedShiftMinorPhase]

/-- Reflection of the actual T1 residual preserves the same power bounds
on the opposite nonreal strip. -/
theorem deformedShiftT1SolvedResidual_conj {n : ℕ}
    (u : UpperEntries n) (t : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (s : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    deformedShiftT1SolvedResidual u t f s (conj z) =
      conj (deformedShiftT1SolvedResidual u t f (-s) z) := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hZ (x : ℝ) (v : ℂ) (hv : v.im ≠ 0) :
      shiftComplexResolventCovariance μ (shiftSpectralPhase μ f x) v =
        shiftResolventCovariance μ (shiftSpectralPhase μ f x) v.re v.im := by
    simpa only [Complex.re_add_im] using (shiftComplexResolventCovariance_eq_height
      (measurable_shiftSpectralPhase μ hf x) zero_le_one (fun w => (norm_shiftSpectralPhase μ f x w).le)
      v.re hv)
  have hc : (conj z).im ≠ 0 := by simpa only [Complex.conj_im,neg_ne_zero] using hz
  have hQ : deformedShiftExpectedSchurResponse u t (conj z) =
      conj (deformedShiftExpectedSchurResponse u t z) := by
    simp only [deformedShiftExpectedSchurResponse,deformedShiftMeanSchurDenominator_conj,
      map_mul,map_div₀,map_natCast,map_sum,map_pow,map_inv₀,Complex.conj_ofReal]
  change shiftComplexResolventCovariance μ (shiftSpectralPhase μ f s) (conj z)-
    deformedShiftT2PhaseCovarianceComplex μ f s (conj z)/(1-deformedShiftExpectedSchurResponse u t (conj z)) =
      conj (shiftComplexResolventCovariance μ (shiftSpectralPhase μ f (-s)) z-
        deformedShiftT2PhaseCovarianceComplex μ f (-s) z/(1-deformedShiftExpectedSchurResponse u t z))
  rw [hZ s (conj z) hc,hZ (-s) z hz,hQ,deformedShiftT2PhaseCovarianceComplex_conj]
  simp only [map_sub,map_div₀,map_one,Complex.conj_re,Complex.conj_im,
    shiftResolventCovariance_neg_height,conj_shiftSpectralPhase]

end LevyProbe
