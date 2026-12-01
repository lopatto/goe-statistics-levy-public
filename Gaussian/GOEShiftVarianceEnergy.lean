module

public import Gaussian.GOEShiftVarianceWeight
public import Gaussian.ShiftMesoscopicVariance
import Mathlib.MeasureTheory.Integral.Prod

/-! Comparison between the exact BEYY variance and the unweighted central energy. -/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped NNReal

namespace LevyProbe

/-- The two-point GOE energy in BEYY v3. The variance itself is this energy divided by `2π²`. -/
def goeShiftDifferenceEnergy (f : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo (-2) 2, ∫ y in Ioo (-2) 2,
    goeShiftVarianceWeight x y * mesoscopicDifferenceQuotientSq f x y

private theorem differenceQuotientSq_nonneg {f : ℝ → ℝ} (x y : ℝ) :
    0 ≤ mesoscopicDifferenceQuotientSq f x y := by
  unfold mesoscopicDifferenceQuotientSq
  exact sq_nonneg _

private theorem integrable_goeShiftWeightedEnergy {f : ℝ → ℝ} (hf : Measurable f)
    {K : ℝ≥0} (hLip : LipschitzWith K f) :
    let ν := (volume : Measure ℝ).restrict (Ioo (-2) 2)
    Integrable (fun p : ℝ × ℝ => goeShiftVarianceWeight p.1 p.2 *
      mesoscopicDifferenceQuotientSq f p.1 p.2) (ν.prod ν) := by
  let A := Ioo (-2 : ℝ) 2
  let ν := (volume : Measure ℝ).restrict A
  letI : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  let w := goeShiftVarianceEndpoint
  have hW : Integrable w ν := integrableOn_goeShiftVarianceEndpoint
  have hMem : ∀ᵐ p : ℝ × ℝ ∂ν.prod ν, p ∈ A ×ˢ A := by
    rw [show ν.prod ν = ((volume : Measure ℝ).prod volume).restrict (A ×ˢ A) from Measure.prod_restrict _ _]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hMeas : Measurable (fun p : ℝ × ℝ => goeShiftVarianceWeight p.1 p.2 *
      mesoscopicDifferenceQuotientSq f p.1 p.2) :=
    measurable_goeShiftVarianceWeight.mul (measurable_mesoscopicDifferenceQuotientSq hf)
  change Integrable _ (ν.prod ν)
  refine ((hW.const_mul (8 * (K : ℝ)^2)).mul_prod hW).mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [hMem] with p hp
  have hx : p.1 ∈ A := hp.1
  have hy : p.2 ∈ A := hp.2
  have hNonneg : 0 ≤ goeShiftVarianceWeight p.1 p.2 := zero_le_one.trans (one_le_goeShiftVarianceWeight hx hy)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hNonneg (differenceQuotientSq_nonneg _ _))]
  calc
    _ ≤ (8 * w p.1 * w p.2) * (K : ℝ)^2 :=
      mul_le_mul (goeShiftVarianceWeight_le_endpoint hx hy)
        (mesoscopicDifferenceQuotientSq_le hLip.lipschitzOnWith (mem_univ _) (mem_univ _))
        (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (goeShiftVarianceEndpoint_nonneg _))
          (goeShiftVarianceEndpoint_nonneg _))
    _ = _ := by ring

private theorem mesoscopicDifferenceEnergy_eq_integral_prod {f : ℝ → ℝ} (hf : Measurable f)
    {K : ℝ≥0} (hLip : LipschitzWith K f) (R : ℝ) :
    let ν := (volume : Measure ℝ).restrict (Icc (-R) R)
    mesoscopicDifferenceEnergy f R = ∫ p : ℝ × ℝ,
      mesoscopicDifferenceQuotientSq f p.1 p.2 ∂ν.prod ν := by
  intro ν
  letI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let g (p : ℝ × ℝ) := mesoscopicDifferenceQuotientSq f p.1 p.2
  have hI : Integrable g (ν.prod ν) := by
    refine (integrable_const ((K : ℝ)^2)).mono'
      (measurable_mesoscopicDifferenceQuotientSq hf).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    change ‖mesoscopicDifferenceQuotientSq f p.1 p.2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (differenceQuotientSq_nonneg _ _)]
    exact mesoscopicDifferenceQuotientSq_le hLip.lipschitzOnWith (mem_univ _) (mem_univ _)
  exact (integral_prod g hI).symm

/-- `universalityperturbation2`: the exact GOE variance retains the lower bound from the
central unit interval, with only its fixed overall normalization to apply. -/
theorem mesoscopicDifferenceEnergy_le_goeShiftDifferenceEnergy {f : ℝ → ℝ} (hf : Measurable f)
    {K : ℝ≥0} (hLip : LipschitzWith K f) :
    mesoscopicDifferenceEnergy f 1 ≤ goeShiftDifferenceEnergy f := by
  let A := Ioo (-2 : ℝ) 2
  let B := Icc (-1 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict A
  let ν := (volume : Measure ℝ).restrict B
  let g (p : ℝ × ℝ) := mesoscopicDifferenceQuotientSq f p.1 p.2
  let w (p : ℝ × ℝ) := goeShiftVarianceWeight p.1 p.2
  have hB : B ⊆ A := fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩
  have hProduct : (B ×ˢ B) ⊆ A ×ˢ A := fun _ h => ⟨hB h.1, hB h.2⟩
  letI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  letI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hg : Integrable g (ν.prod ν) := by
    refine (integrable_const ((K : ℝ)^2)).mono'
      (measurable_mesoscopicDifferenceQuotientSq hf).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    change ‖mesoscopicDifferenceQuotientSq f p.1 p.2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (differenceQuotientSq_nonneg _ _)]
    exact mesoscopicDifferenceQuotientSq_le hLip.lipschitzOnWith (mem_univ _) (mem_univ _)
  have hw := integrable_goeShiftWeightedEnergy hf hLip
  have hwm : IntegrableOn (fun p => w p * g p) (A ×ˢ A) ((volume : Measure ℝ).prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hw
  have hwB : Integrable (fun p => w p * g p) (ν.prod ν) := by
    rw [show ν.prod ν = ((volume : Measure ℝ).prod volume).restrict (B ×ˢ B) from Measure.prod_restrict _ _]
    exact hwm.mono_set hProduct
  have hLocal : (∫ p, g p ∂ν.prod ν) ≤ ∫ p, w p * g p ∂ν.prod ν := by
    refine integral_mono_ae hg hwB ?_
    rw [show ν.prod ν = ((volume : Measure ℝ).prod volume).restrict (B ×ˢ B) from Measure.prod_restrict _ _]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_goeShiftVarianceWeight (hB hp.1) (hB hp.2))
  have hFull : (∫ p, w p * g p ∂ν.prod ν) ≤ ∫ p, w p * g p ∂μ.prod μ := by
    rw [show ν.prod ν = ((volume : Measure ℝ).prod volume).restrict (B ×ˢ B) from Measure.prod_restrict _ _,
      show μ.prod μ = ((volume : Measure ℝ).prod volume).restrict (A ×ˢ A) from Measure.prod_restrict _ _]
    refine setIntegral_mono_set hwm ?_ (ae_of_all _ hProduct)
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact mul_nonneg (zero_le_one.trans (one_le_goeShiftVarianceWeight hp.1 hp.2)) (sq_nonneg _)
  rw [mesoscopicDifferenceEnergy_eq_integral_prod hf hLip,
    goeShiftDifferenceEnergy, ← integral_prod _ hw]
  exact hLocal.trans hFull

/-- `universalityperturbation2`: the exact GOE variance is bounded by the central energy
and a finite edge term for tests constant outside the central half-unit interval. -/
theorem goeShiftDifferenceEnergy_le_central_add {f : ℝ → ℝ} (hf : Measurable f)
    {K : ℝ≥0} (hLip : LipschitzWith K f) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ x ∈ Ioo (-2) 2, |f x| ≤ M)
    (hPos : ∀ x ∈ Ioo (-2) 2, ∀ y ∈ Ioo (-2) 2, 1 / 2 ≤ x → 1 / 2 ≤ y → f x = f y)
    (hNeg : ∀ x ∈ Ioo (-2) 2, ∀ y ∈ Ioo (-2) 2, x ≤ -(1 / 2) → y ≤ -(1 / 2) → f x = f y) :
    goeShiftDifferenceEnergy f ≤ 2 * mesoscopicDifferenceEnergy f 1 +
      128 * M^2 * (∫ x in Ioo (-2) 2, goeShiftVarianceEndpoint x)^2 := by
  let A := Ioo (-2 : ℝ) 2
  let B := Icc (-1 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict A
  let ν := (volume : Measure ℝ).restrict B
  let q (p : ℝ × ℝ) := mesoscopicDifferenceQuotientSq f p.1 p.2
  let w (p : ℝ × ℝ) := goeShiftVarianceWeight p.1 p.2
  let c := (B ×ˢ B).indicator q
  let e := goeShiftVarianceEndpoint
  let r (p : ℝ × ℝ) := (128 * M^2 * e p.1) * e p.2
  letI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hmeasB : MeasurableSet (B ×ˢ B) := measurableSet_Icc.prod measurableSet_Icc
  have hB : B ⊆ A := fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩
  have hProduct : (B ×ˢ B) ⊆ A ×ˢ A := fun _ h => ⟨hB h.1, hB h.2⟩
  have hq : Integrable q (μ.prod μ) := by
    refine (integrable_const ((K : ℝ)^2)).mono'
      (measurable_mesoscopicDifferenceQuotientSq hf).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    change ‖mesoscopicDifferenceQuotientSq f p.1 p.2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (differenceQuotientSq_nonneg _ _)]
    exact mesoscopicDifferenceQuotientSq_le hLip.lipschitzOnWith (mem_univ _) (mem_univ _)
  have hc : Integrable c (μ.prod μ) := hq.integrableOn.integrable_indicator hmeasB
  have he : Integrable e μ := integrableOn_goeShiftVarianceEndpoint
  have hr : Integrable r (μ.prod μ) := (he.const_mul (128 * M^2)).mul_prod he
  have hw : Integrable (fun p => w p * q p) (μ.prod μ) := integrable_goeShiftWeightedEnergy hf hLip
  have hr₀ (p : ℝ × ℝ) : 0 ≤ r p := by
    unfold r e goeShiftVarianceEndpoint
    positivity
  have hc₀ (p : ℝ × ℝ) : 0 ≤ c p := by
    unfold c
    by_cases hp : p ∈ B ×ˢ B
    · rw [indicator_of_mem hp]
      exact sq_nonneg _
    · rw [indicator_of_notMem hp]
  have hPlateau (x : ℝ) (hx : x ∈ A) (y : ℝ) (hy : y ∈ A) (hxB : x ∉ B)
      (hclose : |x - y| < 1/2) : f x = f y := by
    have hx' : ¬ (-1 ≤ x ∧ x ≤ 1) := hxB
    rcases not_and_or.mp hx' with hx' | hx'
    · exact hNeg x hx y hy (by linarith [lt_of_not_ge hx']) (by linarith [(abs_lt.mp hclose).1])
    · exact hPos x hx y hy (by linarith [lt_of_not_ge hx']) (by linarith [(abs_lt.mp hclose).2])
  have hPoint (p : ℝ × ℝ) (hp : p ∈ A ×ˢ A) : w p * q p ≤ 2 * c p + r p := by
    by_cases hcentral : p ∈ B ×ˢ B
    · have hwc := mul_le_mul_of_nonneg_right (goeShiftVarianceWeight_le_two hcentral.1 hcentral.2)
        (sq_nonneg ((f p.1 - f p.2) / (p.1 - p.2)))
      rw [show c p = q p from indicator_of_mem hcentral q]
      exact hwc.trans (le_add_of_nonneg_right (hr₀ p))
    by_cases hsep : (1 / 2 : ℝ) ≤ |p.1 - p.2|
    · have hNum : |f p.1 - f p.2| ≤ 2 * M := by
        have h := abs_add_le (f p.1) (-f p.2)
        rw [← sub_eq_add_neg, abs_neg] at h
        exact h.trans (by linarith [hBound _ hp.1, hBound _ hp.2])
      have hDen : 0 < |p.1 - p.2| := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hsep
      have hRatio : |(f p.1 - f p.2) / (p.1 - p.2)| ≤ 4 * M := by
        rw [abs_div, div_le_iff₀ hDen]
        refine hNum.trans ?_
        have h := mul_le_mul_of_nonneg_left hsep (show 0 ≤ 4 * M by positivity)
        linarith only [h]
      have hQ : q p ≤ 16 * M^2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hRatio 2
        rw [sq_abs, mul_pow] at h
        norm_num at h
        exact h
      have hW := goeShiftVarianceWeight_le_endpoint hp.1 hp.2
      have hW₀ : 0 ≤ 8 * e p.1 * e p.2 := by unfold e goeShiftVarianceEndpoint; positivity
      calc
        _ ≤ (8 * e p.1 * e p.2) * (16 * M^2) :=
          mul_le_mul hW hQ (sq_nonneg _) hW₀
        _ = r p := by unfold r; ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by norm_num) (hc₀ p))
    have hClose : |p.1 - p.2| < 1 / 2 := lt_of_not_ge hsep
    have hValue : f p.1 = f p.2 := by
      by_cases hx : p.1 ∈ B
      · have hy : p.2 ∉ B := fun hy => hcentral ⟨hx, hy⟩
        exact (hPlateau p.2 hp.2 p.1 hp.1 hy (by rwa [abs_sub_comm])).symm
      · exact hPlateau p.1 hp.1 p.2 hp.2 hx hClose
    have hQ₀ : q p = 0 := by unfold q mesoscopicDifferenceQuotientSq; simp [hValue]
    rw [hQ₀, mul_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (hc₀ p)) (hr₀ p)
  have hAE : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p ∈ A ×ˢ A := by
    rw [show μ.prod μ = ((volume : Measure ℝ).prod volume).restrict (A ×ˢ A) from Measure.prod_restrict _ _]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hMain : (∫ p, w p * q p ∂μ.prod μ) ≤ ∫ p, 2 * c p + r p ∂μ.prod μ := by
    refine integral_mono_ae hw ((hc.const_mul 2).add hr) ?_
    filter_upwards [hAE] with p hp
    exact hPoint p hp
  have hCenter : (∫ p, c p ∂μ.prod μ) = mesoscopicDifferenceEnergy f 1 := by
    change (∫ p, (B ×ˢ B).indicator q p ∂μ.prod μ) = _
    rw [integral_indicator hmeasB]
    rw [show μ.prod μ = ((volume : Measure ℝ).prod volume).restrict (A ×ˢ A) from Measure.prod_restrict _ _,
      Measure.restrict_restrict hmeasB, inter_eq_left.mpr hProduct]
    rw [← Measure.prod_restrict]
    exact (mesoscopicDifferenceEnergy_eq_integral_prod hf hLip 1).symm
  have hR : (∫ p, r p ∂μ.prod μ) = 128 * M^2 * (∫ x, e x ∂μ)^2 := by
    unfold r
    rw [integral_prod_mul (fun x => 128 * M^2 * e x) e, integral_const_mul]
    ring
  rw [goeShiftDifferenceEnergy, ← integral_prod _ hw]
  refine hMain.trans_eq ?_
  rw [integral_add (hc.const_mul 2) hr, integral_const_mul, hCenter, hR] <;> rfl

end LevyProbe
