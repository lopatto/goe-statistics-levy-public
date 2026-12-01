module

public import CanonicalDefinitions
public import TauCeti.Probability.Distributions.Stable.Basic
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.Exponent

/-! The normalization and tails of the actual symmetric stable law of a Lévy entry. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set TauCeti.Probability
open scoped Topology NNReal

namespace LevyProbe

private theorem stableScale_base_pos {α : ℝ} (hα : α ∈ Ioo 0 2) :
    0 < Real.pi / (2 * Real.sin (Real.pi * α / 2) * Real.Gamma α) := by
  apply div_pos Real.pi_pos
  have hAngle₀ : 0 < Real.pi * α / 2 :=
    div_pos (mul_pos Real.pi_pos hα.1) (by norm_num)
  have hAngleπ : Real.pi * α / 2 < Real.pi := by
    have h := mul_lt_mul_of_pos_left hα.2 Real.pi_pos
    linarith
  exact mul_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hAngle₀ hAngleπ))
    (Real.Gamma_pos_of_pos hα.1)

/-- `stable`: the manuscript scale is positive throughout the admissible range. -/
theorem stableScale_pos {α : ℝ} (hα : α ∈ Ioo 0 2) : 0 < stableScale α :=
  Real.rpow_pos_of_pos (stableScale_base_pos hα) _

private def stableNNScale {α : ℝ} (hα : α ∈ Ioo 0 2) : ℝ≥0 :=
  ⟨stableScale α, (stableScale_pos hα).le⟩

private theorem coe_stableNNScale {α : ℝ} (hα : α ∈ Ioo 0 2) :
    (stableNNScale hα : ℝ) = stableScale α := rfl

private theorem oneSidedStableTailConstant {α : ℝ} (hα : α ∈ Ioo 0 2) :
    stableTailConstant α * (stableScale α) ^ α = 1 / 2 := by
  have hbase := stableScale_base_pos hα
  have hpow : (stableScale α) ^ α = Real.pi / (2 * Real.sin (Real.pi * α / 2) * Real.Gamma α) := by
    unfold stableScale
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hα.1.ne', Real.rpow_one]
  have hsin : Real.sin (Real.pi * α / 2) ≠ 0 := by
    apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne'
    · exact div_pos (mul_pos Real.pi_pos hα.1) (by norm_num)
    · have h := mul_lt_mul_of_pos_left hα.2 Real.pi_pos
      linarith
  rw [stableTailConstant_def, hpow]
  field_simp [Real.pi_ne_zero, hsin, (Real.Gamma_pos_of_pos hα.1).ne']

/-- `betasigmaalphalaw`: an entry measure given by the manuscript characteristic
function equals Tau Ceti's stable measure at zero skew and location. -/
theorem isStableLaw_eq_stableMeasure {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} {μ : Measure ℝ} (hμ : IsStableLaw α s μ) :
    μ = stableMeasure α 0 s 0 := by
  let _ : IsProbabilityMeasure μ := hμ.1
  let _ : IsProbabilityMeasure (stableMeasure α 0 s 0) :=
    isProbabilityMeasure_stableMeasure ⟨hα.1, hα.2.le⟩ (by simp) _ _
  apply Measure.ext_of_charFun
  funext t
  have hex : stableCharacteristicExponent α 0 ((s : ℝ) * t) =
      ((-|((s : ℝ) * t)| ^ α : ℝ) : ℂ) :=
    Complex.ext (by simp [stableCharacteristicExponent_re hα.1.ne'])
      (by rw [stableCharacteristicExponent_im_eq_mul]; simp)
  have h := charFun_stableMeasure (α := α) (β := 0) ⟨hα.1, hα.2.le⟩ (by simp) s 0 t
  rw [hex] at h
  rw [charFun_apply_real, h]
  have hI (x : ℝ) : (t : ℂ) * (x : ℂ) * Complex.I = Complex.I * (t : ℂ) * (x : ℂ) := by
    ring
  simp_rw [hI]
  rw [hμ.2]
  simp only [zero_mul, Complex.ofReal_zero, zero_add, ← Complex.ofReal_exp, Real.rpow_eq_pow]
  rw [abs_mul, abs_of_nonneg s.coe_nonneg, Real.mul_rpow s.coe_nonneg (abs_nonneg t), neg_mul]

/-- `stable`: both one-sided tails contribute one half under the given normalization. -/
theorem tendsto_rpow_mul_isStableLaw_real_abs_gt {α : ℝ} (hα : α ∈ Ioo 0 2)
    {μ : Measure ℝ} (hμ : IsStableLaw α (stableScale α) μ) :
    Tendsto (fun t : ℝ => t ^ α * μ.real {x | t < |x|}) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hid : μ = stableMeasure α 0 (stableNNScale hα) 0 :=
    isStableLaw_eq_stableMeasure hα (s := stableNNScale hα) hμ
  have hright : Tendsto (fun t : ℝ => t ^ α * μ.real (Ioi t)) atTop (𝓝 (1 / 2 : ℝ)) := by
    rw [hid, ← oneSidedStableTailConstant hα]
    simpa only [coe_stableNNScale, add_zero, mul_one] using
      tendsto_rpow_mul_stableMeasure_real_Ioi (β := 0)
        (s := stableNNScale hα) (m := 0) hα (by simp)
  have hleft : Tendsto (fun t : ℝ => t ^ α * μ.real (Iio (-t))) atTop (𝓝 (1 / 2 : ℝ)) := by
    rw [hid, ← oneSidedStableTailConstant hα]
    simpa only [coe_stableNNScale, sub_zero, mul_one] using
      tendsto_rpow_mul_stableMeasure_real_Iio_neg (β := 0)
        (s := stableNNScale hα) (m := 0) hα (by simp)
  have hsum : Tendsto (fun t : ℝ => t ^ α * μ.real (Ioi t) + t ^ α * μ.real (Iio (-t))) atTop
      (𝓝 1) := by
    convert hright.add hleft using 1
    norm_num
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hset : {x : ℝ | t < |x|} = Ioi t ∪ Iio (-t) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, or_iff_left (by linarith : ¬ x < -t)]
    · rw [abs_of_nonpos hx, or_iff_right (by linarith : ¬ t < x)]
      constructor <;> intro h <;> linarith
  have hdisj : Disjoint (Ioi t) (Iio (-t)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have hx' : t < x := hx
    have hy' : x < -t := hy
    linarith
  rw [hset, measureReal_union hdisj measurableSet_Iio, mul_add]

end LevyProbe
