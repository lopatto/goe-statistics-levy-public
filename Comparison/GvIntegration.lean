module

public import Comparison.InterpolationEvent
public import Comparison.InterpolationObservable
import Comparison.EndpointIntegration
import Comparison.InterpolationIntegral
import Comparison.LabeledExpectation

/-!
# From the conditional derivative estimate to Green comparison

Given a bound on the conditional derivative at each interior interpolation
parameter, differentiation under the conditional law and the arcsine estimate
give the full Green comparison.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace LevyProbe

/-- `derivativeestimate`, `Proofm1`: the absolute expected derivative at every
interior interpolation parameter. This is the estimate supplied by the one-site
Taylor expansion and Gaussian integration by parts. -/
def GreenDerivativeEstimate : Prop :=
  ∀ (α : ℝ) (p : Cutoffs α) (law : EntryLaw α) (m : ℕ), 0 < α → α < 2 → 0 < m →
    ∃ ε rate : ℝ, 0 < ε ∧ 0 < rate ∧ ∀ C₀ > 0, ∃ d₀ : ℕ, ∀ d > d₀,
      ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
        ∀ (energy height : Fin m → ℝ) (F : (Fin m → ℝ) → ℝ)
          (projection : Fin m → Bool) (label : UpperIndex n → Bool),
          (∀ a, Real.rpow n (-2) < height a) → ContDiff ℝ d F →
          (∀ ℓ ≤ d, ∀ j : Fin ℓ → Fin m, ∀ x : Fin m → ℝ,
            (∀ a, |x a| ≤ 2 * Real.rpow n ε) →
              |coordinateDerivative F j x| ≤ Real.rpow n (C₀ * ε)) →
          (∀ ℓ ≤ d, ∀ j : Fin ℓ → Fin m, ∀ x : Fin m → ℝ,
            (∀ a, |x a| ≤ 2 * (n : ℝ)^2) →
              |coordinateDerivative F j x| ≤ Real.rpow n C₀) →
          (let labels := Finset.univ.filter fun ij : Fin n × Fin n =>
             label ⟨(min ij.1 ij.2, max ij.1 ij.2),
               (min_le_left ..).trans (le_max_left ..)⟩
           (labels.card : ℝ) ≤ Real.rpow n (1 + α * p.ρ + ε)) →
          0 < jointWithGOE law n (labelClass p label) →
          let μ := conditionalLabelLaw p law label
          let coords := greenCoordinates p law energy height projection
          let bad := comparisonBad p law energy height (Real.rpow n ε)
          ∀ J ≥ 0,
            (∀ ℓ ≤ d, ∀ indices : Fin ℓ → Fin m, ∀ i j : Fin m → Fin n,
              ∀ γ ∈ Icc (0 : ℝ) 1,
                (∫ xw, |coordinateDerivative F indices (coords i j γ xw)| ∂μ) ≤ J) →
            ∀ i j : Fin m → Fin n, ∀ γ ∈ Ioo (0 : ℝ) 1,
              |∫ xw, ∑ a, coordinateDerivative F (fun _ : Fin 1 => a) (coords i j γ xw) *
                greenCoordinateVelocities p law energy height projection i j γ xw a ∂μ| ≤
                (C * (Real.rpow n (-rate) * (J+1) + (μ bad).toReal * Real.rpow n (C+C₀))) /
                  Real.sqrt (1-γ^2)

/-- `gvcompare`: the conditional derivative estimate implies the comparison
uniformly at both endpoints and at every intermediate parameter. -/
theorem greenComparison_of_derivativeEstimate (derivative : GreenDerivativeEstimate) :
    GreenComparison := by
  intro α p law m hα hα₂ hm
  obtain ⟨ε, rate, hε, hrate, h⟩ := derivative α p law m hα hα₂ hm
  refine ⟨ε, rate, hε, hrate, fun C₀ hC₀ => ?_⟩
  obtain ⟨d₀, hd₀⟩ := h C₀ hC₀
  refine ⟨d₀, fun d hd => ?_⟩
  obtain ⟨C, hC, n₀, hbound⟩ := hd₀ d hd
  let C' := C*(1+Real.pi)
  have hC' : 0 < C' := mul_pos hC (by linarith [Real.pi_pos])
  refine ⟨C', hC', n₀, ?_⟩
  intro n hn hnpos energy height F projection label hheight hF hbox₁ hbox₂ hcount hpos
  dsimp only
  intro J hJ hJbound i j γ hγ
  let μ := conditionalLabelLaw p law label
  let _ : IsProbabilityMeasure μ := conditionalLabelLaw_probability p law label hpos
  let bad := comparisonBad (n := n) p law energy height (Real.rpow n ε)
  let test (t : ℝ) := ∫ xw, F (greenCoordinates p law energy height projection i j t xw) ∂μ
  let dtest (t : ℝ) := ∫ xw, ∑ a, coordinateDerivative F (fun _ : Fin 1 => a)
      (greenCoordinates p law energy height projection i j t xw) *
      greenCoordinateVelocities p law energy height projection i j t xw a ∂μ
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hN' : 1 ≤ (n : ℝ) := by exact_mod_cast hnpos
  have hη (a : Fin m) : 0 < height a := (Real.rpow_pos_of_pos hN _).trans (hheight a)
  have hd₁ : (1 : ℕ∞ω) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hF₁ : ContDiff ℝ 1 F := hF.of_le hd₁
  have htest : Continuous test := continuous_integral_interpolatedObservable p law energy height
    projection i j hη μ hF₁.continuous
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt test (dtest t) t :=
    hasDerivAt_conditionalGreenObservable hnpos p law label hpos energy height projection i j hη hF₁
      ⟨(by linarith [ht.1]), ht.2⟩
  let P := Real.rpow n (-rate) * (J+1) + (μ bad).toReal * Real.rpow n (C+C₀)
  have hp₁ : 0 < Real.rpow n (-rate) * (J+1) := mul_pos (Real.rpow_pos_of_pos hN _) (by linarith)
  have hQ : 0 ≤ (μ bad).toReal := ENNReal.toReal_nonneg
  have hP : 0 < P := hp₁.trans_le (le_add_of_nonneg_right (mul_nonneg hQ (Real.rpow_nonneg hN.le _)))
  have hDbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : |dtest t| ≤ C*P / Real.sqrt (1-t^2) :=
    hbound n hn hnpos energy height F projection label hheight hF hbox₁ hbox₂ hcount hpos
      J hJ hJbound i j t ht
  have hAbs := abs_sub_le_pi_of_hasDerivAt (mul_nonneg hC.le hP.le) htest.continuousOn hderiv hDbound hγ
  have hCcmp : C ≤ C' := by
    dsimp [C']
    nlinarith [mul_pos hC Real.pi_pos]
  have hCoeff : C*(Real.pi/2) < C' := by
    dsimp [C']
    exact mul_lt_mul_of_pos_left (by linarith [Real.pi_pos]) hC
  have hPow : Real.rpow n (C+C₀) ≤ Real.rpow n (C'+C₀) :=
    Real.rpow_le_rpow_of_exponent_le hN' (add_le_add hCcmp le_rfl)
  change |test γ - test 0| < C' * Real.rpow n (-rate) * (J+1) +
    C' * (μ bad).toReal * Real.rpow n (C'+C₀)
  calc
    _ ≤ (C*P)*(Real.pi/2) := hAbs
    _ = (C*(Real.pi/2))*P := by ring
    _ < C'*P := mul_lt_mul_of_pos_right hCoeff hP
    _ ≤ C'*(Real.rpow n (-rate)*(J+1) + (μ bad).toReal*Real.rpow n (C'+C₀)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPow hQ)) hC'.le
    _ = _ := by ring

end LevyProbe
