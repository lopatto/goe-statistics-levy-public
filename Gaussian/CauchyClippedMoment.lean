module

public import Gaussian.CauchyTailJumpMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! The logarithmic first moment of a Cauchy profile with a bounded distance test. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The Cauchy envelope of scale `s` times a distance test capped at radius `t`. -/
def cauchyClippedDistanceWeight (s t x : ℝ) : ℝ := s/(s^2+x^2)*min (|x|/t) 1

theorem cauchyClippedDistanceWeight_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ cauchyClippedDistanceWeight s t x := by
  unfold cauchyClippedDistanceWeight
  positivity

theorem cauchyClippedDistanceWeight_neg (s t x : ℝ) :
    cauchyClippedDistanceWeight s t (-x) = cauchyClippedDistanceWeight s t x := by
  simp only [cauchyClippedDistanceWeight, neg_sq, abs_neg]

theorem continuous_cauchyClippedDistanceWeight {s : ℝ} (hs : 0 < s) (t : ℝ) :
    Continuous (cauchyClippedDistanceWeight s t) := by
  unfold cauchyClippedDistanceWeight
  have hDenom : Continuous (fun x : ℝ => s^2+x^2) := by fun_prop
  have hRatio : Continuous (fun x : ℝ => s/(s^2+x^2)) := continuous_const.div hDenom
    (fun x => (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (sq_nonneg x)).ne')
  have hAbs : Continuous (fun x : ℝ => |x|) := by fun_prop
  exact hRatio.mul ((hAbs.div_const t).min continuous_const)

theorem integrable_cauchyClippedDistanceWeight {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Integrable (cauchyClippedDistanceWeight s t) := by
  let γ := Real.toNNReal s
  have hγ : (γ : ℝ) = s := Real.coe_toNNReal _ hs.le
  refine ((integrable_cauchyPDFReal 0 (γ := γ)).const_mul Real.pi).mono'
    (continuous_cauchyClippedDistanceWeight hs t).aestronglyMeasurable ?_
  filter_upwards with x
  have hEq : s/(s^2+x^2) = Real.pi*cauchyPDFReal 0 γ x := by
    rw [cauchyPDFReal_def, sub_zero, hγ, div_eq_mul_inv, add_comm (s^2)]
    calc
      _ = Real.pi*Real.pi⁻¹*(s*(x^2+s^2)⁻¹) := by rw [mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
      _ = _ := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (cauchyClippedDistanceWeight_nonneg hs.le ht.le x), ← hEq]
  unfold cauchyClippedDistanceWeight
  exact mul_le_of_le_one_right (by positivity) (min_le_right _ _)

/-- `universalityperturbation2`: the first-moment integral in LSY v4 (3.165)
is logarithmic between the two scales and of order `s/t` outside that range. -/
theorem integral_cauchyClippedDistanceWeight_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (∫ x, cauchyClippedDistanceWeight s t x) ≤ 2*(s/t)*(2+Real.log (t/s)) := by
  have ht : 0 < t := hs.trans_le hst
  let g := cauchyClippedDistanceWeight s t
  let near := (Ioc (0 : ℝ) s).indicator (fun _ => t⁻¹)
  let middle := (Ioc s t).indicator (fun x => (s/t)*x⁻¹)
  let far := fun x => s*cauchyRightTailWeight t x
  let B (x : ℝ) := near x+middle x+far x
  have hNearInt : Integrable near :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrable_const (μ := volume.restrict (Ioc 0 s)) _)
  have hMidCont : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc s t) := by
    rw [uIcc_of_le hst]
    refine continuousOn_inv₀.mono ?_
    intro x hx
    exact (hs.trans_le hx.1).ne'
  have hMidIoc : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc s t) := hMidCont.intervalIntegrable.1
  have hMiddleInt : Integrable middle :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hMidIoc.const_mul _)
  have hFarInt : Integrable far := (integrable_cauchyRightTailWeight ht).const_mul s
  have hBInt : Integrable B := (hNearInt.add hMiddleInt).add hFarInt
  have hBNegInt : Integrable (fun x => B (-x)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hBInt
  have hNearNonneg (x : ℝ) : 0 ≤ near x := indicator_nonneg (fun _ _ => inv_nonneg.mpr ht.le) x
  have hMiddleNonneg (x : ℝ) : 0 ≤ middle x :=
    indicator_nonneg (fun z (hz : z ∈ Ioc s t) =>
      mul_nonneg (by positivity) (inv_nonneg.mpr (hs.trans hz.1).le)) x
  have hFarNonneg (x : ℝ) : 0 ≤ far x :=
    mul_nonneg hs.le (indicator_nonneg (fun z _ => inv_nonneg.mpr (sq_nonneg z)) x)
  have hBNonneg (x : ℝ) : 0 ≤ B x :=
    add_nonneg (add_nonneg (hNearNonneg x) (hMiddleNonneg x)) (hFarNonneg x)
  have hBPos (x : ℝ) (hx : 0 ≤ x) : g x ≤ B x := by
    rcases hx.eq_or_lt with heq | hx
    · subst x
      simpa only [g, cauchyClippedDistanceWeight, abs_zero, zero_div, min_eq_left zero_le_one, mul_zero]
        using hBNonneg 0
    by_cases hNear : x ≤ s
    · have hFirst : g x ≤ t⁻¹ := by
        change s/(s^2+x^2)*min (|x|/t) 1 ≤ t⁻¹
        rw [abs_of_pos hx, min_eq_left ((div_le_one ht).mpr (hNear.trans hst))]
        calc
          _ ≤ (s/s^2)*(s/t) := by
            exact mul_le_mul (div_le_div_of_nonneg_left hs.le (sq_pos_of_pos hs)
              (le_add_of_nonneg_right (sq_nonneg x))) (div_le_div_of_nonneg_right hNear ht.le)
              (by positivity) (by positivity)
          _ = _ := by field_simp [hs.ne', ht.ne']
      have hValue : near x = t⁻¹ := indicator_of_mem (show x ∈ Ioc 0 s from ⟨hx, hNear⟩) _
      exact hFirst.trans (by unfold B; rw [hValue]; linarith [hMiddleNonneg x, hFarNonneg x])
    · by_cases hMiddle : x ≤ t
      · have hSecond : g x ≤ (s/t)*x⁻¹ := by
          change s/(s^2+x^2)*min (|x|/t) 1 ≤ _
          rw [abs_of_pos hx, min_eq_left ((div_le_one ht).mpr hMiddle)]
          calc
            _ ≤ (s/x^2)*(x/t) := mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left hs.le (sq_pos_of_pos hx) (le_add_of_nonneg_left (sq_nonneg s)))
              (by positivity)
            _ = _ := by field_simp [hx.ne', ht.ne']
        have hValue : middle x = (s/t)*x⁻¹ :=
          indicator_of_mem (show x ∈ Ioc s t from ⟨lt_of_not_ge hNear, hMiddle⟩) _
        exact hSecond.trans (by unfold B; rw [hValue]; linarith [hNearNonneg x, hFarNonneg x])
      · have hThird : g x ≤ s*(x^2)⁻¹ := by
          change s/(s^2+x^2)*min (|x|/t) 1 ≤ _
          calc
            _ ≤ s/(s^2+x^2) := mul_le_of_le_one_right (by positivity) (min_le_right _ _)
            _ ≤ s/x^2 := div_le_div_of_nonneg_left hs.le (sq_pos_of_pos hx)
              (le_add_of_nonneg_left (sq_nonneg s))
            _ = _ := div_eq_mul_inv _ _
        have hValue : far x = s*(x^2)⁻¹ := by
          dsimp only [far, cauchyRightTailWeight]
          rw [indicator_of_mem (show x ∈ Ioi t from lt_of_not_ge hMiddle), cauchyJumpWeight]
        exact hThird.trans (by unfold B; rw [hValue]; linarith [hNearNonneg x, hMiddleNonneg x])
  have hPoint (x : ℝ) : g x ≤ B x+B (-x) := by
    by_cases hx : 0 ≤ x
    · exact (hBPos x hx).trans (le_add_of_nonneg_right (hBNonneg _))
    · change cauchyClippedDistanceWeight s t x ≤ _
      rw [← cauchyClippedDistanceWeight_neg s t x]
      exact (hBPos (-x) (neg_nonneg.mpr (le_of_not_ge hx))).trans (le_add_of_nonneg_left (hBNonneg _))
  have hNearVal : (∫ x, near x) = s/t := by
    simp only [near, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hs.le,
      sub_zero, smul_eq_mul, div_eq_mul_inv]
  have hMidVal : (∫ x, middle x) = (s/t)*Real.log (t/s) := by
    simp only [middle, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hst,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hs ht]
  have hFarVal : (∫ x, far x) = s/t := by
    simp only [far, integral_const_mul, cauchyRightTailWeight, integral_indicator measurableSet_Ioi,
      integral_cauchyJumpWeight_Ioi ht, div_eq_mul_inv]
  have hBVal : (∫ x, B x) = (s/t)*(2+Real.log (t/s)) := by
    have hNearMiddleInt : Integrable (fun x => near x+middle x) := hNearInt.add hMiddleInt
    dsimp only [B]
    rw [integral_add hNearMiddleInt hFarInt, integral_add hNearInt hMiddleInt,
      hNearVal, hMidVal, hFarVal]
    ring
  have hReflect : (∫ x, B (-x)) = ∫ x, B x :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding B
  calc
    _ ≤ ∫ x, B x+B (-x) := integral_mono (integrable_cauchyClippedDistanceWeight hs ht)
      (hBInt.add hBNegInt) hPoint
    _ = _ := by rw [integral_add hBInt hBNegInt, hReflect, hBVal]; ring

end LevyProbe
