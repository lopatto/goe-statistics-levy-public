module

public import Gaussian.DeformedShiftSchurCrossMoment
public import Gaussian.DeformedShiftCavitySpectral

/-! The normalized differentiated divided difference in LSY v4 (6.96). -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- After multiplication by the original matrix dimension, the exact
cross-height off-diagonal contraction has coefficient `2t^2` before the
spectral derivative of the normalized minor-trace divided difference. -/
theorem integral_mul_schurFluctuation_traceResponse_eq_dividedDifference_deriv_of_ne
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z')
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let Q₁ (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
    let Q₂ (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z'.re z'.im
    let M (w : UpperEntries n) (v : ℂ) := normalizedMinorResolventTrace w i v.re v.im
    (n : ℂ)*(∫ w, W w*(Q₁ w*Q₂ w) ∂μ) =
      2*(t : ℂ)^2*(∫ w, W w*deriv (fun v => (M w z-M w v)/(z-v)) z' ∂μ) := by
  intro μ W Q₁ Q₂ M
  let G (w : UpperEntries n) (v : ℂ) := minorResolvent w i v.re v.im
  let F (w : UpperEntries n) := deriv (fun v => (M w z-M w v)/(z-v)) z'
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt i.isLt)
  have hWick := integral_mul_gaussianSchurFluctuation_deformedShiftSchurTraceResponseCentered_eq_trace_of_ne
    u hu i ht z.re z'.re hz hz' T hT hC
  change (∫ w, W w*(Q₁ w*Q₂ w) ∂μ) = 2*((t/(n : ℝ) : ℝ) : ℂ)^2 *
    ∫ w, W w*(G w z*(G w z'*G w z')).trace ∂μ at hWick
  have hD (w : UpperEntries n) : (G w z*(G w z'*G w z')).trace = (n : ℂ)*F w := by
    have hd : F w = (G w z*(G w z'*G w z')).trace/(n : ℂ) :=
      (hasDerivAt_minorResolvent_dividedDifference w i hz hz' hne).deriv
    rw [hd, ← mul_div_assoc, mul_div_cancel_left₀ _ hn]
  change (n : ℂ)*(∫ w, W w*(Q₁ w*Q₂ w) ∂μ) = 2*(t : ℂ)^2*(∫ w, W w*F w ∂μ)
  rw [hWick]
  simp_rw [hD, mul_left_comm (W _) (n : ℂ), integral_const_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp [hn]

theorem integral_mul_schurFluctuation_traceResponse_eq_dividedDifference_deriv
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im) (hne : z ≠ z')
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let Q₁ (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
    let Q₂ (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z'.re z'.im
    let M (w : UpperEntries n) (v : ℂ) := normalizedMinorResolventTrace w i v.re v.im
    (n : ℂ)*(∫ w, W w*(Q₁ w*Q₂ w) ∂μ) =
      2*(t : ℂ)^2*(∫ w, W w*deriv (fun v => (M w z-M w v)/(z-v)) z' ∂μ) :=
  integral_mul_schurFluctuation_traceResponse_eq_dividedDifference_deriv_of_ne
    u hu i ht hz.ne' hz'.ne' hne T hT hC

end LevyProbe
