module

public import Limiting.LaplaceRepresentation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-! Sector preservation and existence of the physical scalar fixed point. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

theorem integral_pos_of_ae_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Integrable f μ) (hpos : ∀ᵐ x ∂μ, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => h.le) hf).mpr
  have hs : Function.support f =ᵐ[μ] (univ : Set ℝ) :=
    hpos.mono fun x hx => by simp [hx.ne']
  rw [measure_congr hs, measure_univ]
  exact zero_lt_one

theorem sectorInterior_integral {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℂ} (hf : Integrable f μ)
    (hsec : ∀ᵐ x ∂μ, sectorInterior p (f x)) :
    sectorInterior p (∫ x, f x ∂μ) := by
  let slope := Real.tan (Real.pi * p / 2)
  have hsec' : ∀ᵐ x ∂μ, 0 < (f x).re ∧ |(f x).im| < slope * (f x).re :=
    hsec.mono fun x hx => (sectorInterior_iff_abs_im_lt hp hp₁ (f x)).mp hx
  have hRe : 0 < ∫ x, (f x).re ∂μ :=
    integral_pos_of_ae_pos hf.re (hsec'.mono fun _ hx => hx.1)
  have habs : Integrable (fun x => |(f x).im|) μ := hf.im.abs
  have hReInt : Integrable (fun x => (f x).re) μ := hf.re
  have hScaleInt : Integrable (fun x => slope * (f x).re) μ := hReInt.const_mul slope
  have hgap : 0 < ∫ x, (slope * (f x).re - |(f x).im|) ∂μ :=
    integral_pos_of_ae_pos (hScaleInt.sub habs)
      (hsec'.mono fun _ hx => sub_pos.mpr hx.2)
  have hlt : (∫ x, |(f x).im| ∂μ) < slope * ∫ x, (f x).re ∂μ := by
    rwa [integral_sub hScaleInt habs, integral_const_mul, sub_pos] at hgap
  have hle : |∫ x, (f x).im ∂μ| ≤ ∫ x, |(f x).im| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun x => (f x).im)
  apply (sectorInterior_iff_abs_im_lt hp hp₁ _).mpr
  have hReEq : (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re := integral_re hf
  have hImEq : (∫ x, (f x).im ∂μ) = (∫ x, f x ∂μ).im := integral_im hf
  rw [← hReEq, ← hImEq]
  exact ⟨hRe, hle.trans_lt hlt⟩

/-- `psi`: the fractional-moment transform maps the closed sector strictly inside itself. -/
theorem sectorInterior_phi {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z w : ℂ} (hz : 0 < z.im) (hw : sector (α / 2) w) :
    sectorInterior (α / 2) (phi α z w) := by
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  let : IsProbabilityMeasure (positiveStableMeasure (α / 2)) :=
    isProbabilityMeasure_positiveStableMeasure hp hp₁
  rw [phi_eq_integral_stableDenominator hα hα₂ hz hw]
  apply sectorInterior_integral hp hp₁
    (laplaceMoment_eq_integral_stableDenominator hp hp₁ hp hz hw).1
  filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁] with l hl
  exact sectorInterior_cpow_neg hp hp₁
    (hz.trans_le (im_le_stableDenominator_re hp hp₁.le hw hl))

/-- `psi`: Brouwer's theorem on the bounded part of the sector produces a fixed point. -/
theorem exists_phi_sector_fixedPoint {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z : ℂ} (hz : 0 < z.im) :
    ∃ w, sector (α / 2) w ∧ phi α z w = w := by
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  let r := z.im ^ (-(α / 2))
  let C : Set ℂ := {w | sector (α / 2) w} ∩ Metric.closedBall 0 r
  have hC : IsCompact C := (isCompact_closedBall 0 r).inter_left (isClosed_sector hp hp₁)
  have hconv : Convex ℝ C := (convex_sector hp hp₁).inter (convex_closedBall 0 r)
  have hne : C.Nonempty := by
    refine ⟨0, ?_, ?_⟩
    · exact ⟨0, 0, le_rfl, by simpa using (show 0 ≤ Real.pi * (α / 2) / 2 by positivity), by simp⟩
    · simpa [Metric.mem_closedBall] using (show 0 ≤ r from Real.rpow_nonneg hz.le _)
  have hcont : ContinuousOn (phi α z) C :=
    (continuousOn_phi hα hα₂ hz).mono fun _ hx => sector_re_nonneg hp₁.le hx.1
  have hmap : MapsTo (phi α z) C C := by
    intro w hw
    refine ⟨sectorInterior_sector hp.le hp₁.le (sectorInterior_phi hα hα₂ hz hw.1), ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using
      norm_phi_le hα hα₂ hz (sector_re_nonneg hp₁.le hw.1)
  obtain ⟨w, hw, hfix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex_continuousOn hC hconv hne hcont hmap
  exact ⟨w, hw.1, hfix⟩

/-- `stieltjespsi`: the first inverse-resolvent moment has strictly positive real part. -/
theorem re_psi_pos {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z w : ℂ} (hz : 0 < z.im) (hw : sector (α / 2) w) :
    0 < (psi α z w).re := by
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  let : IsProbabilityMeasure (positiveStableMeasure (α / 2)) :=
    isProbabilityMeasure_positiveStableMeasure hp hp₁
  have hI : Integrable (fun l => (stableDenominator (α / 2) z w l)⁻¹)
      (positiveStableMeasure (α / 2)) := by
    simpa [Complex.cpow_neg_one] using
      (laplaceMoment_eq_integral_stableDenominator hp hp₁ zero_lt_one hz hw).1
  rw [psi_eq_integral_stableDenominator hα hα₂ hz hw]
  have heq :
      (∫ l, ((stableDenominator (α / 2) z w l)⁻¹).re ∂positiveStableMeasure (α / 2)) =
        (∫ l, (stableDenominator (α / 2) z w l)⁻¹ ∂positiveStableMeasure (α / 2)).re :=
    integral_re hI
  rw [← heq]
  apply integral_pos_of_ae_pos hI.re
  filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁] with l hl
  have hpos := hz.trans_le (im_le_stableDenominator_re hp hp₁.le hw hl)
  change 0 < ((stableDenominator (α / 2) z w l)⁻¹).re
  rw [Complex.inv_re]
  exact div_pos hpos (Complex.normSq_pos.mpr (by intro h; simp [h] at hpos))

end LevyProbe
