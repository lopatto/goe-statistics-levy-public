module

public import Gaussian.DeformedShiftT2LinearWick
public import Gaussian.DeformedShiftT2ReferenceWick
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The actual finite Wick sum uses the filled physical divided
difference, with the ensemble means retained in every coefficient. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace LevyProbe

/-- The solved Wick approximation with measured ensemble-mean
denominators and each actual conditional deleted phase. -/
def deformedShiftT2ExpectedWick {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f : ℝ → ℝ) (s : ℝ) (z q : ℂ) : ℂ :=
  let μ := gaussianFrom u t
  let A (v : ℂ) (i : Fin n) := deformedShiftMeanSchurDenominator u i t v
  let B (i : Fin n) := 1+∫ w, deformedShiftSchurTraceResponse w i q.re q.im ∂μ
  let P (i : Fin n) := ∫ w, deformedShiftMinorPhase μ f i s w ∂μ
  let D := deformedShiftFreeDividedDifference u t z
  let H₁ := -(2*(t : ℂ)^2*deriv D q)
  let H₂ := 2*(t : ℂ)^2*D q+2*(t : ℂ)
  let Q := 1-deformedShiftExpectedSchurResponse u t z
  (n : ℂ)⁻¹*∑ i, ((A z i)⁻¹)^2/Q*((A q i)⁻¹*H₁+((A q i)⁻¹)^2*B i*H₂)*P i

/-- Away from the same-height diagonal, the filled kernel is exactly
the signed sum of the actual measured Wick contractions. -/
theorem deformedShiftT2ExpectedWick_eq_linearWick_sum_of_ne
    {n : ℕ} (u : UpperEntries n) (t : ℝ) (f : ℝ → ℝ) (s : ℝ) {z q : ℂ} (hne : z ≠ q) :
    deformedShiftT2ExpectedWick u t f s z q =
      (∑ i, ((n : ℂ)⁻¹*deformedShiftT2LinearWick u t f i s z q)/
        (deformedShiftMeanSchurDenominator u i t z)^2)/
      (1-deformedShiftExpectedSchurResponse u t z) := by
  let m := deformedFreeStieltjesComplex u t
  let Q := 1-deformedShiftExpectedSchurResponse u t z
  let D := deformedShiftFreeDividedDifference u t z
  let A (v : ℂ) (i : Fin n) := deformedShiftMeanSchurDenominator u i t v
  let S (i : Fin n) := deformedShiftT2LinearWick u t f i s z q
  have hD : D =ᶠ[𝓝 q] (fun v => (m z-m v)/(z-v)) :=
    (eventually_ne_nhds hne.symm).mono
      (fun v hv => deformedShiftFreeDividedDifference_of_ne u t hv.symm)
  have hTerm (i : Fin n) :
      ((A z i)⁻¹)^2/Q*
        ((A q i)⁻¹*(-(2*(t : ℂ)^2*deriv D q))+
          ((A q i)⁻¹)^2*(1+∫ w, deformedShiftSchurTraceResponse w i q.re q.im ∂gaussianFrom u t)*
            (2*(t : ℂ)^2*D q+2*(t : ℂ)))*
        (∫ w, deformedShiftMinorPhase (gaussianFrom u t) f i s w ∂gaussianFrom u t) =
      ((S i)/(A z i)^2)/Q := by
    unfold S deformedShiftT2LinearWick
    dsimp only
    change _ = ((-(2*(t : ℂ)^2*deriv (fun v => (m z-m v)/(z-v)) q)/(A q i)+
        (1+∫ w, deformedShiftSchurTraceResponse w i q.re q.im ∂gaussianFrom u t)/(A q i)^2*
          (2*(t : ℂ)+2*(t : ℂ)^2*D q))*
        (∫ w, deformedShiftMinorPhase (gaussianFrom u t) f i s w ∂gaussianFrom u t))/(A z i)^2/Q
    rw [hD.deriv_eq]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  change (n : ℂ)⁻¹*∑ i, ((A z i)⁻¹)^2/Q*
      ((A q i)⁻¹*(-(2*(t : ℂ)^2*deriv D q))+
        ((A q i)⁻¹)^2*(1+∫ w, deformedShiftSchurTraceResponse w i q.re q.im ∂gaussianFrom u t)*
          (2*(t : ℂ)^2*D q+2*(t : ℂ)))*
      (∫ w, deformedShiftMinorPhase (gaussianFrom u t) f i s w ∂gaussianFrom u t) =
      (∑ i, ((n : ℂ)⁻¹*S i)/(A z i)^2)/Q
  simp_rw [hTerm,div_eq_mul_inv,mul_assoc]
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end LevyProbe
