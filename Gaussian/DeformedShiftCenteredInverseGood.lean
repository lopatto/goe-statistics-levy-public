module

public import Gaussian.ShiftExpectationBounds
public import Mathlib.Analysis.Complex.Basic

/-! The centered inverse Schur entry retains its expected denominator
weight on a measured good event. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The inverse around a deterministic denominator can be centered using the
same event, keeping a separate absolute-height term on its complement. -/
theorem norm_inv_sub_integral_inv_le_of_good_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → ℂ} (hA : Measurable A) {a : ℂ} {l d : ℝ}
    (hl : 0 < l) (ha : l ≤ ‖a‖) (hd : 0 ≤ d) (hda : d ≤ ‖a‖/2)
    (hGlobal : ∀ w, l ≤ ‖A w‖) {S : Set Ω} (hS : MeasurableSet S)
    (hGood : ∀ w ∈ S, ‖A w-a‖ ≤ d) :
    ∀ w ∈ S, ‖(A w)⁻¹-(∫ v, (A v)⁻¹ ∂μ)‖ ≤ 4*d/‖a‖^2+(2/l)*μ.real Sᶜ := by
  have ha₀ : 0 < ‖a‖ := hl.trans_le ha
  have hInvCap (w : Ω) : ‖(A w)⁻¹‖ ≤ l⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hl (hGlobal w)
  have hInvA : ‖a⁻¹‖ ≤ l⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hl ha
  have hInv : Integrable (fun w => (A w)⁻¹) μ :=
    (integrable_const (l⁻¹:ℝ)).mono' hA.inv.aestronglyMeasurable (ae_of_all _ hInvCap)
  have hGap (w : Ω) (hw : w ∈ S) : ‖(A w)⁻¹-a⁻¹‖ ≤ 2*d/‖a‖^2 := by
    have hZ : ‖a‖-‖A w‖ ≤ ‖A w-a‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have hA₁ : ‖a‖/2 ≤ ‖A w‖ := by linarith only [hZ,hGood w hw,hda]
    have hInvEq : (A w)⁻¹-a⁻¹ = -(A w-a)/(A w*a) := by
      field_simp [norm_pos_iff.mp ha₀,norm_pos_iff.mp (hl.trans_le (hGlobal w))]
      ring
    rw [hInvEq,norm_div,norm_neg,norm_mul]
    calc
      _ ≤ d/(‖A w‖*‖a‖) := div_le_div_of_nonneg_right (hGood w hw) (by positivity)
      _ ≤ d/((‖a‖/2)*‖a‖) := div_le_div_of_nonneg_left hd (by positivity)
        (mul_le_mul_of_nonneg_right hA₁ ha₀.le)
      _ = _ := by field_simp
  have hMean : ‖(∫ v, (A v)⁻¹ ∂μ)-a⁻¹‖ ≤ 2*d/‖a‖^2+(2/l)*μ.real Sᶜ := by
    have h := norm_integral_le_integral_norm (μ := μ) (f := fun w => (A w)⁻¹-a⁻¹)
    rw [integral_sub hInv (integrable_const _),integral_const,probReal_univ,one_smul] at h
    refine h.trans (integral_le_of_nonneg_of_good_event (hA.inv.sub_const _).norm
      (fun _ => norm_nonneg _) hS (by positivity) hGap ?_)
    intro w
    exact (norm_sub_le _ _).trans ((add_le_add (hInvCap w) hInvA).trans_eq (by ring))
  intro w hw
  rw [show (A w)⁻¹-(∫ v, (A v)⁻¹ ∂μ) =
    ((A w)⁻¹-a⁻¹)-((∫ v, (A v)⁻¹ ∂μ)-a⁻¹) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add (hGap w hw) hMean).trans_eq (by ring))

end LevyProbe
