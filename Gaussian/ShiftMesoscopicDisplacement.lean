module

public import Gaussian.ShiftMesoscopicVariance
import Mathlib.MeasureTheory.Integral.Prod

/-! A change of variables to positive displacements for the variance integral. -/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped NNReal

namespace LevyProbe

private theorem mesoscopicDifferenceQuotientSq_comm (f : ℝ → ℝ) (x y : ℝ) :
    mesoscopicDifferenceQuotientSq f x y = mesoscopicDifferenceQuotientSq f y x := by
  unfold mesoscopicDifferenceQuotientSq
  rw [show f y - f x = -(f x - f y) by ring, show y - x = -(x - y) by ring, neg_div_neg_eq]

private theorem finite_restrict_of_volume_Icc (a b : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩

private theorem finite_restrict_of_volume_Ioc (a b : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

/-- `universalityperturbation2`: it suffices to control the whole-line variance at each
positive displacement. The square's two triangles combine by symmetry, and the change
of variables `y = x + h` is performed before enlarging the base-point interval. -/
theorem mesoscopicDifferenceEnergy_le_integral_displacement {f B : ℝ → ℝ} (hf : Measurable f)
    {K : ℝ≥0} (hLip : LipschitzWith K f) {T : ℝ}
    (hBI : IntegrableOn B (Ioc 0 (2 * T)))
    (hBound : ∀ h ∈ Ioc 0 (2 * T), Integrable (fun x => mesoscopicDifferenceQuotientSq f x (x + h)) ∧
      (∫ x, mesoscopicDifferenceQuotientSq f x (x + h)) ≤ B h) :
    mesoscopicDifferenceEnergy f T ≤ 2 * ∫ h in Ioc 0 (2 * T), B h := by
  let A := Icc (-T) T
  let L := Ioc 0 (2 * T)
  let μ := (volume : Measure ℝ).restrict A
  let ν := (volume : Measure ℝ).restrict L
  letI : IsFiniteMeasure μ := finite_restrict_of_volume_Icc (-T) T
  letI : IsFiniteMeasure ν := finite_restrict_of_volume_Ioc 0 (2 * T)
  let F (p : ℝ × ℝ) := mesoscopicDifferenceQuotientSq f p.1 p.2
  let H (p : ℝ × ℝ) := if p.1 < p.2 then F p else 0
  let G (p : ℝ × ℝ) := mesoscopicDifferenceQuotientSq f p.1 (p.1 + p.2)
  have hFM : Measurable F := measurable_mesoscopicDifferenceQuotientSq hf
  have hHM : Measurable H := Measurable.ite (measurableSet_lt measurable_fst measurable_snd) hFM measurable_const
  have hGM : Measurable G := hFM.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hK (x y : ℝ) : ‖mesoscopicDifferenceQuotientSq f x y‖ ≤ (K : ℝ)^2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mesoscopicDifferenceQuotientSq_le hLip.lipschitzOnWith (mem_univ x) (mem_univ y)
  have hFI : Integrable F (μ.prod μ) := (integrable_const ((K : ℝ)^2)).mono'
    hFM.aestronglyMeasurable (ae_of_all _ fun p => hK p.1 p.2)
  have hHI : Integrable H (μ.prod μ) := by
    refine (integrable_const ((K : ℝ)^2)).mono' hHM.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    by_cases ht : p.1 < p.2
    · simpa only [H, if_pos ht, F] using hK p.1 p.2
    · simp only [H, if_neg ht, norm_zero]
      positivity
  have hGI : Integrable G (μ.prod ν) := (integrable_const ((K : ℝ)^2)).mono'
    hGM.aestronglyMeasurable (ae_of_all _ fun p => hK p.1 (p.1 + p.2))
  have hSplit : F = fun p => H p + H p.swap := by
    funext p
    rcases lt_trichotomy p.1 p.2 with ht | heq | ht
    · simp [H, ht, ht.not_gt]
    · simp [H, heq, F, mesoscopicDifferenceQuotientSq]
    · simpa only [H, Prod.fst_swap, Prod.snd_swap, if_neg ht.not_gt, if_pos ht, zero_add, F] using
        mesoscopicDifferenceQuotientSq_comm f p.1 p.2
  have hTriangle : mesoscopicDifferenceEnergy f T = 2 * ∫ x, ∫ y, H (x, y) ∂μ ∂μ := by
    change (∫ x, ∫ y, F (x, y) ∂μ ∂μ) = _
    rw [← integral_prod F hFI, hSplit]
    change (∫ p, H p + (H ∘ Prod.swap) p ∂(μ.prod μ)) = _
    rw [integral_add hHI hHI.swap,
      show (∫ p, (H ∘ Prod.swap) p ∂(μ.prod μ)) = ∫ p, H p ∂(μ.prod μ) from integral_prod_swap H,
      integral_prod H hHI, two_mul]
  have hPoint (x : ℝ) (hx : x ∈ A) : (∫ y, H (x, y) ∂μ) ≤ ∫ h, G (x, h) ∂ν := by
    let q := mesoscopicDifferenceQuotientSq f x
    have hx₀ : -T ≤ x := hx.1
    have hx₁ : x ≤ T := hx.2
    have hEq : (fun y => H (x, y)) = (Ioi x).indicator q := by
      classical
      funext y
      rfl
    have hSet : A ∩ Ioi x = Ioc x T := by
      ext y
      simp only [mem_inter_iff, A, mem_Icc, mem_Ioi, mem_Ioc]
      constructor
      · exact fun h => ⟨h.2, h.1.2⟩
      · exact fun h => ⟨⟨hx₀.trans h.1.le, h.2⟩, h.1⟩
    have hEqInt : (∫ y, H (x, y) ∂μ) = ∫ y in Ioc x T, q y := by
      rw [hEq, integral_indicator measurableSet_Ioi]
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm, hSet]
    have hShift : (∫ y in Ioc x T, q y) = ∫ h in Ioc 0 (T - x), q (x + h) := by
      rw [← intervalIntegral.integral_of_le hx₁, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hx₁)]
      symm
      simpa only [add_zero, show x + (T - x) = T by ring] using
        (intervalIntegral.integral_comp_add_left (f := q) (a := 0) (b := T - x) x)
    have hInt : IntegrableOn (fun h => q (x + h)) L := by
      have hConst : IntegrableOn (fun _ : ℝ => (K : ℝ)^2) L := integrable_const _
      have hqM : Measurable (fun h : ℝ => q (x + h)) :=
        hGM.comp (measurable_const.prodMk measurable_id)
      exact hConst.mono' hqM.aestronglyMeasurable (ae_of_all _ fun h => hK x (x + h))
    rw [hEqInt, hShift]
    exact setIntegral_mono_set hInt (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun h hh =>
      ⟨hh.1, hh.2.trans (by linarith)⟩)
  have hHT : IntegrableOn (fun x => ∫ y, H (x, y) ∂μ) A := hHI.integral_prod_left
  have hGT : IntegrableOn (fun x => ∫ h, G (x, h) ∂ν) A := hGI.integral_prod_left
  have hGTR : IntegrableOn (fun h => ∫ x, G (x, h) ∂μ) L := hGI.integral_prod_right
  have hCompare : (∫ h, ∫ x, G (x, h) ∂μ ∂ν) ≤ ∫ h in L, B h := by
    refine setIntegral_mono_on hGTR hBI measurableSet_Ioc (fun h hh => ?_)
    exact (setIntegral_le_integral (hBound h hh).1 (ae_of_all _ fun _ => sq_nonneg _)).trans (hBound h hh).2
  rw [hTriangle]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∫ x, ∫ h, G (x, h) ∂ν ∂μ := setIntegral_mono_on hHT hGT measurableSet_Icc hPoint
    _ = ∫ h, ∫ x, G (x, h) ∂μ ∂ν := integral_integral_swap hGI
    _ ≤ _ := hCompare

end LevyProbe
