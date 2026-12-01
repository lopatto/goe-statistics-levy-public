module

public import Gaussian.DeformedShiftExceptionalMoments
import Mathlib.MeasureTheory.Function.L2Space

/-! A measured good denominator floor controls the square mean of an
integrable reciprocal product, with the original exceptional tail. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The quotient uses the genuine good denominator on the measured event.
Its complementary numerator mass is controlled by the fourth moment. -/
theorem memLp_and_integral_norm_sq_div_le_of_good_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F A : Ω → ℂ} (hF : Measurable F) (hA : Measurable A)
    (h₂ : Integrable (fun w => ‖F w‖^2) μ) (h₄ : Integrable (fun w => ‖F w‖^4) μ)
    {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (hDirect : ∀ w, a ≤ ‖A w‖)
    {S : Set Ω} (hS : MeasurableSet S) (hFloor : ∀ w ∈ S, L ≤ ‖A w‖) :
    let Q (w : Ω) := F w/A w
    MemLp Q 2 μ ∧ (∫ w, ‖Q w‖^2 ∂μ) ≤
      (∫ w, ‖F w‖^2 ∂μ)/L^2+
        Real.sqrt (∫ w, ‖F w‖^4 ∂μ)*Real.sqrt (μ.real Sᶜ)/a^2 := by
  intro Q
  let X (w : Ω) := ‖Q w‖^2
  have hQ : Measurable Q := hF.div hA
  have hpt {b : ℝ} (hb : 0 < b) (w : Ω) (hB : b ≤ ‖A w‖) :
      X w ≤ (b^2)⁻¹*‖F w‖^2 := by
    change ‖F w/A w‖^2 ≤ _
    rw [norm_div,div_pow]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hb)
      (pow_le_pow_left₀ hb.le hB 2)).trans_eq (by ring)
  have hX : Integrable X μ := (h₂.const_mul ((a^2)⁻¹)).mono'
    (hQ.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt ha w (hDirect w))
  refine ⟨(memLp_two_iff_integrable_sq_norm hQ.aestronglyMeasurable).2 hX,?_⟩
  have hG : (∫ w in S, X w ∂μ) ≤ (L^2)⁻¹*(∫ w in S, ‖F w‖^2 ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hX.integrableOn (h₂.const_mul _).integrableOn
      (ae_restrict_of_forall_mem hS fun w hw => hpt hL w (hFloor w hw))
  have hB : (∫ w in Sᶜ, X w ∂μ) ≤ (a^2)⁻¹*(∫ w in Sᶜ, ‖F w‖^2 ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hX.integrableOn (h₂.const_mul _).integrableOn
      (ae_of_all _ fun w => hpt ha w (hDirect w))
  have hOff := setIntegral_le_sqrt_integral_sq_mul_measureReal
    (hF.norm.pow_const 2) (fun _ => sq_nonneg _)
    (show Integrable (fun w => (‖F w‖^2)^2) μ from by simpa only [← pow_mul] using h₄) Sᶜ
  change (∫ w, X w ∂μ) ≤ _
  rw [← integral_add_compl hS hX]
  refine ((add_le_add hG hB).trans (add_le_add
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral h₂ (ae_of_all _ fun _ => sq_nonneg _))
      (by positivity)) (mul_le_mul_of_nonneg_left hOff (by positivity)))).trans_eq ?_
  simp only [← pow_mul]
  ring

end LevyProbe
