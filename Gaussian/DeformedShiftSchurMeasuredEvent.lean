module

public import Gaussian.DeformedShiftSchurScaleRatio
public import Gaussian.DeformedShiftExpectedDenominatorHeightMoments
import Gaussian.GOEConditioning

/-! Passing the native Schur moments to a measurable good event, with
the expected and actual denominator floors used by the two loop terms. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The measured centered denominator event has the required probability
and height-plus-time floor, under the exact moment and approximation budgets. -/
theorem exists_deformedShiftSchur_measured_event_of_budgets
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {k : ℕ} (hk : 0 < k) {d p c : ℝ} (hd : 0 < d) (hc : 0 < c)
    {K : ℝ} (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hFree : c ≤ |(deformedFreeStieltjesComplex u t z).im|)
    (hLocal : ∀ w ∈ G, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|)) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let a₀ := ∫ v, A v ∂μ
    let L := a+t*c/2
    K/((n : ℝ)*a)+2/a*μ.real Gᶜ ≤ c/2 → d ≤ L/2 →
    (∫ w, ‖A w-a₀‖^k ∂μ) ≤ d^k*p →
    L ≤ ‖a₀‖ ∧ ∃ S : Set (UpperEntries n), MeasurableSet S ∧ μ.real Sᶜ ≤ p ∧
      ∀ w ∈ S, ‖A w-a₀‖ ≤ d ∧ L/2 ≤ ‖A w‖ := by
  intro μ a A a₀ L hMass hSize hMoment
  let b := z-(symmetricFill u i i : ℂ)+(t : ℂ)*deformedFreeStieltjesComplex u t z
  have ha : 0 < a := abs_pos.mpr hz
  have hA : Measurable A := ((continuous_resolventEntry i i z.re z.im hz).measurable.inv).neg
  have hClose : ‖a₀-b‖ ≤ t*c/2 := by
    refine (norm_integral_deformedShiftSchurDenominator_sub_freeStieltjes_le u hu i ht hz hK hG hLocal).trans ?_
    exact (mul_le_mul_of_nonneg_left hMass ht).trans_eq (by ring)
  have hL : L ≤ ‖a₀‖ :=
    abs_height_add_half_densityTime_le_norm_of_deformedShift_reference_close u i ht hz hFree hClose
  let S := {w | ‖A w-a₀‖ ≤ d}
  refine ⟨hL,S, measurableSet_le (hA.sub_const a₀).norm measurable_const,?_,?_⟩
  · have hS' : Sᶜ = {w | d < ‖A w-a₀‖} := by ext w; simp [S,not_le]
    rw [hS']
    exact (measureReal_norm_centered_deformedShiftSchurDenominator_gt_le_moment
      u hu i ht hz hk hd).trans ((div_le_iff₀ (pow_pos hd _)).2 (hMoment.trans_eq (mul_comm _ _)))
  · intro w hw
    have hnorm : ‖a₀‖-‖A w‖ ≤ ‖A w-a₀‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have hGood : ‖A w-a₀‖ ≤ d := hw
    exact ⟨hGood,by linarith only [hL,hSize,hnorm,hGood]⟩

end LevyProbe
