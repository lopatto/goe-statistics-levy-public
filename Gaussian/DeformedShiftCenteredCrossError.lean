module

public import Gaussian.DeformedShiftCrossExpectationError
public import Gaussian.DeformedShiftCrossCentering
public import Gaussian.ShiftCenteredSecondMoment
public import Gaussian.DeformedShiftCavityRadius

/-! Native two-height approximation for the ensemble-centered Schur contraction of LSY v4 §6.7. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

private theorem sqrt_add_sq_mul_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    Real.sqrt (a^2+b^2*p) ≤ a+b*Real.sqrt p := by
  refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
  calc
    a^2+b^2*p = a^2+b^2*(Real.sqrt p)^2 := by rw [Real.sq_sqrt hp]
    _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg ha hb) (Real.sqrt_nonneg p)]

/-- The ensemble-centered product satisfies the same physical derivative
approximation as the conditionally centered Wick term, with the additional
product of two native cavity mean errors explicitly bounded. -/
theorem norm_integral_centered_schurCrossResponse_sub_freeDividedDerivative_le_of_trace_errors
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z')
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C)
    {K : ℝ} (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hP : (gaussianFrom u t).real Gᶜ ≤ ((n : ℝ)⁻¹)^2)
    (hLocal : ∀ w ∈ G,
      ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
        K/((n : ℝ)*|z.im|))
    {Y₀ Q₀ : ℝ} (hY₀ : 0 ≤ Y₀) (hQ₀ : 0 ≤ Q₀)
    (hYSq : ∀ w ∈ G, ‖normalizedMinorResolventSquareTraceComplex w i z'-
      deriv (deformedFreeStieltjesComplex u t) z'‖ ≤ Y₀)
    (hQSq : ∀ w ∈ G,
      ‖(minorResolvent w i z.re z.im*(minorResolvent w i z'.re z'.im*
        minorResolvent w i z'.re z'.im)).trace/(n : ℂ)-
        deriv (fun v => (deformedFreeStieltjesComplex u t z-deformedFreeStieltjesComplex u t v)/(z-v)) z'‖ ≤ Q₀) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z'.re z'.im
    let F := deformedFreeStieltjesComplex u t
    let L := deriv (fun v => (F z-F v)/(z-v)) z'
    ‖(n : ℂ)*(∫ w, W w*((A w-(∫ q, A q ∂μ))*(B w-(∫ q, B q ∂μ))) ∂μ) -
      2*(t : ℂ)^2*L*(∫ w, W w ∂μ)‖ ≤
      2*t^2*C*(Q₀+81/(|z.im| * |z'.im|^2)*μ.real Gᶜ) +
        t^2*C*(K+2)/|z.im| * (Y₀+5/((n : ℝ)*|z'.im|^2)) := by
  intro μ W A B F L
  let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
  let v (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z'
  let X (w : UpperEntries n) := m w-(∫ q, m q ∂μ)
  let Y (w : UpperEntries n) := v w-(∫ q, v q ∂μ)
  let a := |z.im|
  let b := |z'.im|
  let p := μ.real Gᶜ
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 < a := abs_pos.mpr hz
  have hb : 0 < b := abs_pos.mpr hz'
  have hp : 0 ≤ p := measureReal_nonneg
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC u)
  have hm : Measurable m := measurable_normalizedMinorResolventTrace i z.re hz
  have hv : Measurable v := measurable_normalizedMinorResolventSquareTraceComplex i hz'
  have hmB (w : UpperEntries n) : ‖m w‖ ≤ a⁻¹ := norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz
  have hvB (w : UpperEntries n) : ‖v w‖ ≤ (b⁻¹)^2 := norm_normalizedMinorResolventSquareTraceComplex_le w i hz'
  have hm₂ : MemLp m 2 μ := (memLp_const (a⁻¹ : ℝ)).of_le hm.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact hmB w)
  have hv₂ : MemLp v 2 μ := (memLp_const ((b⁻¹)^2)).of_le hv.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact hvB w)
  have hX (w : UpperEntries n) : ‖m w-F z‖ ≤ 2/a := by
    refine (norm_sub_le _ _).trans ((add_le_add (hmB w)
      (norm_deformedFreeStieltjesComplex_le_inv_abs_height hn u ht.le hz)).trans_eq ?_)
    dsimp only [a]
    ring
  have hY (w : UpperEntries n) : ‖v w-deriv F z'‖ ≤ 5/b^2 := by
    refine (norm_sub_le _ _).trans ((add_le_add (hvB w)
      (norm_deriv_deformedFreeStieltjesComplex_le hn u ht hz')).trans_eq ?_)
    change b⁻¹^2+4/b^2=5/b^2
    field_simp [hb.ne']
    norm_num
  have hXM : (∫ w, ‖X w‖^2 ∂μ) ≤ (K/((n : ℝ)*a))^2+(2/a)^2*p :=
    integral_norm_sq_sub_mean_le_of_good_event hm (F z) hG (by positivity)
      hLocal hX
  have hYM : (∫ w, ‖Y w‖^2 ∂μ) ≤ Y₀^2+(5/b^2)^2*p :=
    integral_norm_sq_sub_mean_le_of_good_event hv (deriv F z') hG (by positivity) hYSq hY
  have hPs : Real.sqrt p ≤ (n : ℝ)⁻¹ := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,hP⟩
  have hSX : Real.sqrt (∫ w, ‖X w‖^2 ∂μ) ≤ (K+2)/((n : ℝ)*a) := by
    refine (Real.sqrt_le_sqrt hXM).trans ((sqrt_add_sq_mul_le (by positivity) (by positivity) hp).trans ?_)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPs (by positivity : 0 ≤ 2/a))).trans_eq ?_
    field_simp [hN.ne',ha.ne']
  have hSY : Real.sqrt (∫ w, ‖Y w‖^2 ∂μ) ≤ Y₀+5/((n : ℝ)*b^2) := by
    refine (Real.sqrt_le_sqrt hYM).trans ((sqrt_add_sq_mul_le (by positivity) (by positivity) hp).trans ?_)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPs (by positivity : 0 ≤ 5/b^2))).trans_eq ?_
    field_simp [hN.ne',hb.ne']
  have hV : ‖∫ w, W w*(X w*Y w) ∂μ‖ ≤ C*((K+2)/((n : ℝ)*a))*(Y₀+5/((n : ℝ)*b^2)) := by
    refine (norm_integral_tilted_mul_le_sqrt_moments (hm₂.sub (memLp_const _))
      (hv₂.sub (memLp_const _)) hC₀ (fun w => hC (zeroSites w {i}))).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hSX hC₀) hSY (Real.sqrt_nonneg _) (by positivity)
  have hSplit := integral_mul_centered_deformedShiftSchurDenominator_response_eq u hu i ht.le hz hz' T hT hC
  have hCore := norm_integral_schurCrossResponse_sub_freeDividedDerivative_le_of_trace_error u hu i ht hz hz' hne T hT hC hG hQ₀ hQSq
  dsimp only at hSplit hCore
  rw [hSplit,mul_add,add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add hCore ?_)
  change ‖(n : ℂ)*((t : ℂ)^2*(∫ w, W w*(X w*Y w) ∂μ))‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (sq_nonneg t)) hN.le).trans_eq ?_
  change _ = t^2*C*(K+2)/a*(Y₀+5/((n : ℝ)*b^2))
  field_simp [hN.ne',ha.ne',hb.ne']

/-- Half-height specialization of the centered expectation error,
with the original explicit coefficients. -/
theorem norm_integral_centered_schurCrossResponse_sub_freeDividedDerivative_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z')
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C)
    {K : ℝ} (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hP : (gaussianFrom u t).real Gᶜ ≤ ((n : ℝ)⁻¹)^2)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.closedBall z' (|z'.im|/2)),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z'.re z'.im
    let F := deformedFreeStieltjesComplex u t
    let L := deriv (fun v => (F z-F v)/(z-v)) z'
    ‖(n : ℂ)*(∫ w, W w*((A w-(∫ q, A q ∂μ))*(B w-(∫ q, B q ∂μ))) ∂μ) -
      2*(t : ℂ)^2*L*(∫ w, W w ∂μ)‖ ≤
      2*t^2*C*(80*K/((n : ℝ)*|z.im| * |z'.im|^2)+81/(|z.im| * |z'.im|^2)*μ.real Gᶜ) +
        t^2*C*(K+2)*(4*K+5)/((n : ℝ)*|z.im| * |z'.im|^2) := by
  have h := norm_integral_centered_schurCrossResponse_sub_freeDividedDerivative_le_of_trace_errors
    u hu i ht hz hz' hne T hT hC hK hG hP (fun w hw => hLocal w hw z (Set.mem_insert _ _))
    (Y₀ := 4*K/((n : ℝ)*|z'.im|^2)) (Q₀ := 80*K/((n : ℝ)*|z.im| *|z'.im|^2))
    (by positivity) (by positivity)
    (fun w hw => norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le u w i ht hz' hK
      (fun v hv => hLocal w hw v (Set.mem_insert_of_mem _ (Metric.sphere_subset_closedBall hv))))
    (fun w hw => norm_normalizedMinorCrossSquareTrace_sub_freeDividedDerivative_le u w i ht hz hz' hne hK
      (hLocal w hw z (Set.mem_insert _ _)) (fun v hv => hLocal w hw v (Set.mem_insert_of_mem _ hv)))
  exact h.trans_eq (by ring)

/-- The actual ensemble-centered Wick response with the clipped
native local-law radius in the second spectral variable. -/
theorem norm_integral_centered_schurCrossResponse_sub_freeDividedDerivative_le_of_radius
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z')
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hRb : R ≤ |z'.im|/2)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hP : (gaussianFrom u t).real Gᶜ ≤ ((n : ℝ)⁻¹)^2)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.closedBall z' R),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z'.re z'.im
    let F := deformedFreeStieltjesComplex u t
    let L := deriv (fun v => (F z-F v)/(z-v)) z'
    ‖(n : ℂ)*(∫ w, W w*((A w-(∫ q, A q ∂μ))*(B w-(∫ q, B q ∂μ))) ∂μ) -
      2*(t : ℂ)^2*L*(∫ w, W w ∂μ)‖ ≤
      2*t^2*C*(32*K/((n : ℝ)*|z.im| *R^2)+81/(|z.im| * |z'.im|^2)*μ.real Gᶜ) +
        t^2*C*(K+2)/|z.im| * (2*K/((n : ℝ)*|z'.im| *R)+5/((n : ℝ)*|z'.im|^2)) := by
  exact norm_integral_centered_schurCrossResponse_sub_freeDividedDerivative_le_of_trace_errors
    u hu i ht hz hz' hne T hT hC hK hG hP (fun w hw => hLocal w hw z (Set.mem_insert _ _))
    (Y₀ := 2*K/((n : ℝ)*|z'.im| *R)) (Q₀ := 32*K/((n : ℝ)*|z.im| *R^2))
    (by positivity) (by positivity)
    (fun w hw => norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le_of_radius u w i ht hz' hK hR hRb
      (fun v hv => hLocal w hw v (Set.mem_insert_of_mem _ (Metric.sphere_subset_closedBall hv))))
    (fun w hw => norm_normalizedMinorCrossSquareTrace_sub_freeDividedDerivative_le_of_radius u w i ht hz hz' hne
      hK hR hRb (hLocal w hw z (Set.mem_insert _ _)) (fun v hv => hLocal w hw v (Set.mem_insert_of_mem _ hv)))

end LevyProbe
