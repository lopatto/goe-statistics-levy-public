module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The rectangular integration by parts used for the scalar resolvent formula. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The real divergence integral over a rectangle is its boundary integral.
Only continuity of the two displayed partial derivatives is needed. -/
theorem integral_rectangle_sub_partial_eq_boundary
    {u v ux vy : ℝ → ℝ → ℝ} {a b e r : ℝ} (hab : a ≤ b) (her : e ≤ r)
    (hux : ContinuousOn (Function.uncurry ux) (Icc a b ×ˢ Icc e r))
    (hvy : ContinuousOn (Function.uncurry vy) (Icc a b ×ˢ Icc e r))
    (du : ∀ y ∈ Icc e r, ∀ x ∈ Icc a b, HasDerivAt (fun z => u z y) (ux x y) x)
    (dv : ∀ x ∈ Icc a b, ∀ y ∈ Icc e r, HasDerivAt (v x) (vy x y) y) :
    (∫ p in Icc a b ×ˢ Icc e r, (ux p.1 p.2 - vy p.1 p.2)) =
      (∫ y in Icc e r, (u b y - u a y)) - ∫ x in Icc a b, (v x r - v x e) := by
  let μ := volume.restrict (Icc a b)
  let ν := volume.restrict (Icc e r)
  have hvol : (volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ Icc e r) = μ.prod ν := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have huxI : Integrable (Function.uncurry ux) (μ.prod ν) := by
    rw [← hvol]
    exact hux.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hvyI : Integrable (Function.uncurry vy) (μ.prod ν) := by
    rw [← hvol]
    exact hvy.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hu (y : ℝ) (hy : y ∈ Icc e r) :
      (∫ x, ux x y ∂μ) = u b y - u a y := by
    have hc : ContinuousOn (fun x => ux x y) (Icc a b) :=
      hux.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, hy⟩)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => du y hy x (uIcc_of_le hab ▸ hx)) (hc.intervalIntegrable_of_Icc hab)
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hFTC
    exact hFTC
  have hv (x : ℝ) (hx : x ∈ Icc a b) :
      (∫ y, vy x y ∂ν) = v x r - v x e := by
    have hc : ContinuousOn (vy x) (Icc e r) :=
      hvy.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => dv x hx y (uIcc_of_le her ▸ hy)) (hc.intervalIntegrable_of_Icc her)
    rw [intervalIntegral.integral_of_le her, ← integral_Icc_eq_integral_Ioc] at hFTC
    exact hFTC
  rw [hvol]
  change (∫ p, Function.uncurry ux p - Function.uncurry vy p ∂(μ.prod ν)) = _
  rw [integral_sub huxI hvyI, integral_prod_symm _ huxI, integral_prod _ hvyI]
  congr 1
  · exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono hu)
  · exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono hv)

end LevyProbe
