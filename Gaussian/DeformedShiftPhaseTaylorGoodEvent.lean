module

public import Gaussian.DeformedShiftPhaseExpectation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The quadratic phase remainder is controlled by the actual variance of the deleted
statistic, with a separate contribution from the exceptional resolvent event. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The factor multiplying the phase Taylor error can be estimated by its sharper
bound on a measurable good event. -/
theorem integral_norm_mul_sq_sub_le_of_good_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ℂ} (hZ : Integrable Z μ) {X Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) {D : ℝ} (hD : ∀ w, |X w-Y w| ≤ D)
    {G : Set Ω} (hG : MeasurableSet G) {L B : ℝ} (hL : 0 ≤ L)
    (hGood : ∀ w ∈ G, ‖Z w‖ ≤ L) (hGlobal : ∀ w, ‖Z w‖ ≤ B) :
    (∫ w, ‖Z w‖*(X w-Y w)^2 ∂μ) ≤
      L*(∫ w, (X w-Y w)^2 ∂μ) + B*D^2*μ.real Gᶜ := by
  let U (w : Ω) := (X w-Y w)^2
  have hU₀ (w : Ω) : 0 ≤ U w := sq_nonneg _
  have hUcap (w : Ω) : U w ≤ D^2 := by
    dsimp only [U]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hD w) 2
  have hU : Measurable U := (hX.sub hY).pow_const 2
  have hUI : Integrable U μ := (integrable_const (D^2)).mono' hU.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (hU₀ w)]; exact hUcap w)
  have hZI : Integrable (fun w => ‖Z w‖*U w) μ :=
    hZ.norm.mul_bdd hU.aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (hU₀ w)]; exact hUcap w)
  have hOn : (∫ w in G, ‖Z w‖*U w ∂μ) ≤ ∫ w in G, L*U w ∂μ :=
    integral_mono_ae hZI.integrableOn (hUI.const_mul L).integrableOn
      (ae_restrict_of_forall_mem hG fun w hw =>
        mul_le_mul_of_nonneg_right (hGood w hw) (hU₀ w))
  have hOff : (∫ w in Gᶜ, ‖Z w‖*U w ∂μ) ≤ ∫ _ in Gᶜ, B*D^2 ∂μ := by
    apply integral_mono_ae hZI.integrableOn (integrable_const _)
    exact ae_of_all _ fun w =>
      mul_le_mul (hGlobal w) (hUcap w) (hU₀ w) ((norm_nonneg _).trans (hGlobal w))
  rw [setIntegral_const,smul_eq_mul,mul_comm (μ.real Gᶜ)] at hOff
  rw [← integral_add_compl hG hZI]
  refine (add_le_add hOn hOff).trans ?_
  rw [integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hUI (ae_of_all _ hU₀)) hL) le_rfl

/-- The weighted first-order comparison of the full and minor phases with explicit
good-event and exceptional-event contributions. -/
theorem norm_integral_weighted_phase_sub_linear_le_of_good_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ℂ} (hZ : Integrable Z μ) {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    {D : ℝ} (hD : ∀ w, |X w-Y w| ≤ D) (s : ℝ)
    {G : Set Ω} (hG : MeasurableSet G) {L B : ℝ} (hL : 0 ≤ L)
    (hGood : ∀ w ∈ G, ‖Z w‖ ≤ L) (hGlobal : ∀ w, ‖Z w‖ ≤ B) :
    let W (X : Ω → ℝ) (w : Ω) := Complex.exp (Complex.ofReal (s*X w)*Complex.I)
    ‖(∫ w, Z w * (W X w-W Y w) ∂μ) -
      ((s : ℂ)*Complex.I) * ∫ w, Z w*Complex.ofReal (X w-Y w)*W Y w ∂μ‖ ≤
      s^2*(L*(∫ w, (X w-Y w)^2 ∂μ) + B*D^2*μ.real Gᶜ) := by
  exact (norm_integral_weighted_phase_sub_linear_le hZ hX hY hD s).trans
    (mul_le_mul_of_nonneg_left
      (integral_norm_mul_sq_sub_le_of_good_event hZ hX hY hD hG hL hGood hGlobal)
      (sq_nonneg s))

end LevyProbe
