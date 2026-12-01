module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-! Converting a bounded high-probability estimate to a moment estimate. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- A probability-one global bound controls the contribution of the
exceptional event to a nonnegative integral. -/
theorem integral_le_of_nonneg_of_good_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) (hg₀ : ∀ w, 0 ≤ g w)
    {G : Set Ω} (hG : MeasurableSet G) {a b : ℝ} (ha : 0 ≤ a)
    (hGood : ∀ w ∈ G, g w ≤ a) (hGlobal : ∀ w, g w ≤ b) :
    (∫ w, g w ∂μ) ≤ a + b * μ.real Gᶜ := by
  have hI : Integrable g μ := (integrable_const b).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (hg₀ w)]; exact hGlobal w)
  have hGoodI : (∫ w in G, g w ∂μ) ≤ μ.real G * a := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply integral_mono_ae hI.integrableOn (integrable_const a)
    exact ae_restrict_of_forall_mem hG hGood
  have hBadI : (∫ w in Gᶜ, g w ∂μ) ≤ μ.real Gᶜ * b := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply integral_mono_ae hI.integrableOn (integrable_const b)
    exact ae_of_all _ hGlobal
  rw [← integral_add_compl hG hI]
  calc
    _ ≤ μ.real G * a + μ.real Gᶜ * b := add_le_add hGoodI hBadI
    _ ≤ 1 * a + b * μ.real Gᶜ := by
      rw [mul_comm b]
      exact add_le_add (mul_le_mul_of_nonneg_right measureReal_le_one ha) le_rfl
    _ = _ := by rw [one_mul]

end LevyProbe
