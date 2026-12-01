module

public import Mathlib.MeasureTheory.Integral.Prod

/-! A nonnegative product kernel is integrable when its sectional integrals have an integrable cap. -/

@[expose] public section

open Filter MeasureTheory

namespace LevyProbe

theorem integrable_prod_and_integral_le_of_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {F : X × Y → ℝ} (hF : Measurable F) (hNonneg : 0 ≤ᵐ[μ.prod ν] F)
    (hSections : ∀ᵐ x ∂μ, Integrable (fun y => F (x, y)) ν)
    {B : X → ℝ} (hB : Integrable B μ) (hCap : ∀ᵐ x ∂μ, (∫ y, F (x, y) ∂ν) ≤ B x) :
    Integrable F (μ.prod ν) ∧ (∫ p, F p ∂μ.prod ν) ≤ ∫ x, B x ∂μ := by
  have hPos : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ F (x, y) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hF)).mp hNonneg
  have hEq : (fun x => ∫ y, ‖F (x, y)‖ ∂ν) =ᵐ[μ] (fun x => ∫ y, F (x, y) ∂ν) := by
    filter_upwards [hPos] with x hx
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    exact Real.norm_of_nonneg hy
  have hIntAux : Integrable (fun x => ∫ y, ‖F (x, y)‖ ∂ν) μ := by
    have hM := hF.stronglyMeasurable.norm.integral_prod_right' (ν := ν)
    refine hB.mono' hM.aestronglyMeasurable ?_
    filter_upwards [hEq, hPos, hCap] with x hx hPos' hCap'
    rw [hx, Real.norm_of_nonneg (integral_nonneg_of_ae hPos')]
    exact hCap'
  have hI : Integrable F (μ.prod ν) :=
    (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨hSections, hIntAux⟩
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI]
  exact integral_mono_ae hI.integral_prod_left hB hCap

end LevyProbe
