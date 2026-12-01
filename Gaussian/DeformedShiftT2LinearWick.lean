module

public import Gaussian.DeformedShiftT2SiteDeletionResidual
public import Gaussian.DeformedShiftDenominatorCrossError
public import Gaussian.DeformedShiftCenteredCrossError

/-! The signed actual T2 linear deletion has both conditional Wick
contractions, evaluated at the same ensemble-mean denominators. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The deletion phase is unchanged by applying its deletion map again. -/
theorem deformedShiftMinorPhase_zeroSites {n : ℕ} (μ : Measure (UpperEntries n))
    (f : ℝ → ℝ) (i : Fin n) (s : ℝ) (w : UpperEntries n) :
    deformedShiftMinorPhase μ f i s (zeroSites w {i}) = deformedShiftMinorPhase μ f i s w := by
  simp only [deformedShiftMinorPhase]
  congr 1
  funext j
  by_cases hj : j.1.1 ∈ ({i} : Finset (Fin n)) ∨ j.1.2 ∈ ({i} : Finset (Fin n))
  · simp only [zeroSites,hj,ite_true]
  · simp only [zeroSites,hj,ite_false]

/-- The leading pair of Wick contractions, before replacing the
expected denominators, expected response and minor-phase mean. -/
def deformedShiftT2LinearWick {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f : ℝ → ℝ) (i : Fin n) (s : ℝ) (z q : ℂ) : ℂ :=
  let μ := gaussianFrom u t
  let a := deformedShiftMeanSchurDenominator u i t q
  let b := 1+∫ w, deformedShiftSchurTraceResponse w i q.re q.im ∂μ
  let m := deformedFreeStieltjesComplex u t
  let D := deformedShiftFreeDividedDifference u t z q
  let H := deriv (fun v => (m z-m v)/(z-v)) q
  (-(2*(t : ℂ)^2*H)/a+b/a^2*(2*(t : ℂ)+2*(t : ℂ)^2*D))*
    (∫ w, deformedShiftMinorPhase μ f i s w ∂μ)

/-- With the true deletion phase as outer tilt and a clipped Cauchy
radius in the second height, both measured contractions approximate
the genuine T2 linear term with their original signs. -/
theorem norm_deformedShiftT2LinearDeletion_sub_wick_le_of_radius
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z q : ℂ} (hz : z.im ≠ 0) (hq : q.im ≠ 0) (hne : z ≠ q)
    {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hRq : R ≤ |q.im|/2)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hP : (gaussianFrom u t).real Gᶜ ≤ 1/(n : ℝ)^2)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.closedBall q R),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    let a := deformedShiftMeanSchurDenominator u i t q
    let b := 1+∫ w, deformedShiftSchurTraceResponse w i q.re q.im ∂μ
    let W := deformedShiftT2OuterWeight u t f i s z
    ‖(n : ℂ)*deformedShiftT2LinearDeletion u t i W q-deformedShiftT2LinearWick u t f i s z q‖ ≤
      (2*t^2*(32*K/((n : ℝ)*|z.im| *R^2)+81/(|z.im| * |q.im|^2)*μ.real Gᶜ) +
        t^2*(K+2)/|z.im| *(2*K/((n : ℝ)*|q.im| *R)+5/((n : ℝ)*|q.im|^2)))/‖a‖ +
      ‖b‖/‖a‖^2*(2*t^2*(5*K/((n : ℝ)*|z.im| *R)+11/(|z.im| *|q.im|)*μ.real Gᶜ)+
        t^2*(K+2)^2/((n : ℝ)*|z.im| *|q.im|)) := by
  intro μ a b W
  let T := deformedShiftMinorPhase μ f i s
  let c := ∫ w, T w ∂μ
  let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i q.re q.im
  let A (w : UpperEntries n) := deformedShiftSchurDenominator w i q.re q.im
  let m := deformedFreeStieltjesComplex u t
  let D := deformedShiftFreeDividedDifference u t z q
  let H := deriv (fun v => (m z-m v)/(z-v)) q
  let J := (n : ℂ)*(∫ w, W w*(B w-(∫ y, B y ∂μ)) ∂μ)-2*(t : ℂ)^2*H*c
  let L := (n : ℂ)*(∫ w, W w*(A w-a) ∂μ)-(2*(t : ℂ)+2*(t : ℂ)^2*D)*c
  have hT : Measurable T := measurable_deformedShiftMinorPhase μ hf i s
  have hTb (w : UpperEntries n) : ‖T w‖ ≤ 1 := (norm_deformedShiftMinorPhase μ f i s w).le
  have hTf (w : UpperEntries n) : T (zeroSites w {i}) = T w :=
    deformedShiftMinorPhase_zeroSites μ f i s w
  have hP' : μ.real Gᶜ ≤ ((n : ℝ)⁻¹)^2 := hP.trans_eq (by rw [inv_pow, one_div])
  have hAA := norm_integral_centered_schurDenominators_sub_freeDividedDifference_le_of_radius
    u hu i ht hz hq hne T hT hTb hK hR hRq hG hP hLocal
  have hAB := norm_integral_centered_schurCrossResponse_sub_freeDividedDerivative_le_of_radius
    u hu i ht hz hq hne T hT hTb hK hR hRq hG hP' hLocal
  dsimp only at hAA hAB
  simp only [hTf, mul_one] at hAA hAB
  have hEq : (n : ℂ)*deformedShiftT2LinearDeletion u t i W q-
      deformedShiftT2LinearWick u t f i s z q = -J/a+b/a^2*L := by
    unfold deformedShiftT2LinearDeletion deformedShiftT2LinearWick J L
    dsimp only
    change (n : ℂ)*(-(∫ w, W w*(B w-(∫ v, B v ∂μ)) ∂μ)/a+
      b/a^2*(∫ w, W w*(A w-a) ∂μ))-
      (-(2*(t : ℂ)^2*H)/a+b/a^2*(2*(t : ℂ)+2*(t : ℂ)^2*D))*c = _
    simp only [div_eq_mul_inv]
    ring
  simp only [hEq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_neg]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    simpa only [J,W,deformedShiftT2OuterWeight,deformedShiftMeanSchurDenominator,mul_assoc] using hAB
  · rw [norm_mul, norm_div, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [L,W,A,a,μ,T,D,c,deformedShiftT2OuterWeight,deformedShiftMeanSchurDenominator,mul_assoc] using hAA

end LevyProbe
