module

public import Gaussian.ShortRangeComparisonGoodStart
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Normalized Lebesgue measure on the auxiliary start interval. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace LevyProbe

/-- The uniform probability on the closed parameter interval used to
choose the auxiliary initial time in LSY v4 (3.174). -/
def shortRangeComparisonStartMeasure (a b : ℝ) : Measure (Icc a b) :=
  (ENNReal.ofReal (b - a))⁻¹ • Measure.comap Subtype.val volume

theorem isProbabilityMeasure_shortRangeComparisonStartMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (shortRangeComparisonStartMeasure a b) := by
  let emb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := a) (b := b))
  have hVol : (Measure.comap Subtype.val volume : Measure (Icc a b)) univ = ENNReal.ofReal (b - a) := by
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun S hS => emb.measurableSet_image.mpr hS) volume MeasurableSet.univ, Set.image_univ, Subtype.range_coe,
      Real.volume_Icc]
  constructor
  rw [shortRangeComparisonStartMeasure,smul_apply,hVol]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)) ENNReal.ofReal_ne_top

/-- Its mean is the interval integral divided by the original time
length. The endpoints have zero Lebesgue mass. -/
theorem integral_shortRangeComparisonStartMeasure {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    (∫ s : Icc a b, f s.val ∂shortRangeComparisonStartMeasure a b) = (∫ t in a..b, f t) / (b - a) := by
  rw [shortRangeComparisonStartMeasure,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
    integral_subtype_comap measurableSet_Icc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le,
    smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem integrable_shortRangeComparisonStartMeasure {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
    Integrable (fun s : Icc a b => f s.val) (shortRangeComparisonStartMeasure a b) := by
  have hF : Integrable (f ∘ Subtype.val) (Measure.comap Subtype.val volume : Measure (Icc a b)) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hf)
  unfold shortRangeComparisonStartMeasure
  exact hF.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)))

end LevyProbe
