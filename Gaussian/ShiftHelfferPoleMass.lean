module

public import Gaussian.GOECDFResolventTransfer
import Mathlib.MeasureTheory.Integral.Prod

/-! The two-dimensional integrable majorant supplied by the Cauchy pole mass. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace LevyProbe

private theorem norm_helfferScalarResolvent_swap (a x y : ℝ) :
    ‖helfferScalarResolvent a x y‖ = ‖helfferScalarResolvent x a y‖ := by
  have h : helfferScalarResolvent a x y = -conj (helfferScalarResolvent x a y) := by
    simp only [helfferScalarResolvent, map_inv₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [← inv_neg]
    congr 1
    ring
  rw [h, norm_neg, Complex.norm_conj]

/-- The integral of a pole squared in the real energy has the same Cauchy mass
as the integral in the real spectral parameter. -/
theorem integral_norm_helfferScalarResolvent_sq_energy (a : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (∫ x, ‖helfferScalarResolvent a x y‖^2) = Real.pi / |y| := by
  simp_rw [norm_helfferScalarResolvent_swap a]
  exact integral_norm_helfferScalarResolvent_sq a hy

/-- An integrable upper bound for the double-pole almost-analytic kernel
at small height, already weighted by the imaginary cutoff. -/
def heightWeightedScalarPoleSquare (χ : ℝ → ℝ) (a : ℝ) (z : ℝ × ℝ) : ℝ :=
  |z.2| * |χ z.2| * ‖helfferScalarResolvent a z.1 z.2‖^2

private theorem heightWeightedScalarPoleSquare_nonneg (χ : ℝ → ℝ) (a : ℝ) (z : ℝ × ℝ) :
    0 ≤ heightWeightedScalarPoleSquare χ a z := by
  unfold heightWeightedScalarPoleSquare
  positivity

/-- Each measurable distribution of scalar poles has the same integrable
absolute majorant with the given imaginary cutoff. -/
theorem integrable_and_integral_heightWeightedScalarPoleSquare {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hχI : Integrable χ) (a : ℝ) :
    Integrable (heightWeightedScalarPoleSquare χ a) ∧
      (∫ p, heightWeightedScalarPoleSquare χ a p) = Real.pi * ∫ y, |χ y| := by
  let J := heightWeightedScalarPoleSquare χ a
  have hJm : Measurable J := by
    unfold J heightWeightedScalarPoleSquare helfferScalarResolvent
    fun_prop
  have hSlice (y : ℝ) : Integrable (fun x => J (x,y)) := by
    by_cases hy : y = 0
    · simp [J, heightWeightedScalarPoleSquare, hy]
    · have hI : Integrable (fun x => ‖helfferScalarResolvent a x y‖^2) :=
        Integrable.of_integral_ne_zero (by
          rw [integral_norm_helfferScalarResolvent_sq_energy a hy]
          exact div_ne_zero Real.pi_pos.ne' (abs_pos.mpr hy).ne')
      exact hI.const_mul (|y| * |χ y|)
  have hSliceVal (y : ℝ) (hy : y ≠ 0) : (∫ x, J (x,y)) = Real.pi * |χ y| := by
    change (∫ x, |y| * |χ y| * ‖helfferScalarResolvent a x y‖^2) = _
    rw [integral_const_mul, integral_norm_helfferScalarResolvent_sq_energy a hy]
    field_simp [(abs_pos.mpr hy).ne']
  have hAE : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
    rw [ae_iff]
    simp
  have hNJ (y : ℝ) (hy : y ≠ 0) : (∫ x, ‖J (x,y)‖) = Real.pi * |χ y| := by
    have hAbs (x : ℝ) : ‖J (x,y)‖ = J (x,y) :=
      Real.norm_of_nonneg (heightWeightedScalarPoleSquare_nonneg χ a (x,y))
    simp_rw [hAbs]
    exact hSliceVal y hy
  have hJI : Integrable J ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff' hJm.aestronglyMeasurable).2 ⟨ae_of_all _ hSlice, ?_⟩
    exact (hχI.abs.const_mul Real.pi).congr (hAE.mono fun y hy => (hNJ y hy).symm)
  refine ⟨by simpa only [Measure.volume_eq_prod] using hJI, ?_⟩
  change (∫ p, J p) = _
  rw [Measure.volume_eq_prod, integral_prod_symm _ hJI, ← integral_const_mul]
  exact integral_congr_ae (hAE.mono hSliceVal)

theorem integrable_heightWeightedScalarPoleSquare_of_measurable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχI : Integrable χ)
    {v : Ω → ℝ} (hv : Measurable v) :
    Integrable (fun z : (ℝ × ℝ) × Ω => heightWeightedScalarPoleSquare χ (v z.2) z.1)
      (volume.prod μ) := by
  let J (z : (ℝ × ℝ) × Ω) := heightWeightedScalarPoleSquare χ (v z.2) z.1
  have hM : Measurable J := by unfold J heightWeightedScalarPoleSquare helfferScalarResolvent; fun_prop
  refine (integrable_prod_iff' hM.aestronglyMeasurable).2 ⟨ae_of_all _ fun w => ?_, ?_⟩
  · exact (integrable_and_integral_heightWeightedScalarPoleSquare hχ hχI (v w)).1
  · refine (integrable_const (Real.pi * ∫ y, |χ y|)).congr (ae_of_all _ fun w => ?_)
    change _ = ∫ z, ‖heightWeightedScalarPoleSquare χ (v w) z‖
    simp_rw [Real.norm_of_nonneg (heightWeightedScalarPoleSquare_nonneg χ (v w) _)]
    exact (integrable_and_integral_heightWeightedScalarPoleSquare hχ hχI (v w)).2.symm

end LevyProbe
