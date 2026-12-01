module

public import Gaussian.ShiftExpectationBounds
public import Mathlib.Analysis.Complex.Basic

/-! Fixed powers of a bounded centered observable can use a sharper
measured bound around a deterministic reference. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- A measured bound near a deterministic reference controls the ensemble
centered moment. The complementary event retains the full bound. -/
theorem integral_norm_pow_sub_mean_le_of_good_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℂ} (hX : Measurable X) (a : ℂ) (k : ℕ)
    {B C q : ℝ} (hq : 0 ≤ q) (hXcap : ∀ w, ‖X w‖ ≤ B) (ha : ‖a‖ ≤ C)
    {S : Set Ω} (hS : MeasurableSet S) (hGood : ∀ w ∈ S, ‖X w-a‖ ≤ q) :
    let p := μ.real Sᶜ
    (∫ w, ‖X w-(∫ v, X v ∂μ)‖^k ∂μ) ≤ (2*q+(B+C)*p)^k+(2*B)^k*p := by
  intro p
  have hXI : Integrable X μ :=
    (integrable_const B).mono' hX.aestronglyMeasurable (ae_of_all _ hXcap)
  have hMean : ‖∫ w, X w ∂μ‖ ≤ B := by
    refine (norm_integral_le_of_norm_le (integrable_const B) (ae_of_all _ hXcap)).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  have hRef : ‖(∫ w, X w ∂μ)-a‖ ≤ q+(B+C)*p := by
    have h := norm_integral_le_integral_norm (μ := μ) (f := fun w => X w-a)
    rw [integral_sub hXI (integrable_const _),integral_const,probReal_univ,one_smul] at h
    exact h.trans (integral_le_of_nonneg_of_good_event (hX.sub_const a).norm
      (fun w => norm_nonneg _) hS hq hGood (fun w => (norm_sub_le _ _).trans
        (add_le_add (hXcap w) ha)))
  have hOn (w : Ω) (hw : w ∈ S) :
      ‖X w-(∫ v, X v ∂μ)‖ ≤ 2*q+(B+C)*p := by
    rw [show X w-(∫ v, X v ∂μ) = (X w-a)-((∫ v, X v ∂μ)-a) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add (hGood w hw) hRef).trans_eq (by ring))
  have hOff (w : Ω) : ‖X w-(∫ v, X v ∂μ)‖ ≤ 2*B :=
    (norm_sub_le _ _).trans ((add_le_add (hXcap w) hMean).trans_eq (by ring))
  have hB : 0 ≤ B := (norm_nonneg _).trans hMean
  have hC : 0 ≤ C := (norm_nonneg _).trans ha
  exact integral_le_of_nonneg_of_good_event ((hX.sub_const _).norm.pow_const k)
    (fun _ => pow_nonneg (norm_nonneg _) _) hS (show 0 ≤ (2*q+(B+C)*p)^k by unfold p; positivity)
    (fun w hw => pow_le_pow_left₀ (norm_nonneg _) (hOn w hw) k)
    (fun w => pow_le_pow_left₀ (norm_nonneg _) (hOff w) k)

end LevyProbe
