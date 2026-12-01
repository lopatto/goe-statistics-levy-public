module

public import Gaussian.TruncatedCauchyGenerator
import Gaussian.CauchyScaleEnvelope
import Gaussian.CauchyTailJumpMeasure
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Pointwise control of the cutoff generator by a full Cauchy profile. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The symmetric second difference is bounded by the maximum second
derivative between its two sample points. -/
theorem abs_symmetric_second_difference_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x z M : ℝ} (hz : 0 < z)
    (hM : ∀ y ∈ Icc (x-z) (x+z), |iteratedDeriv 2 f y| ≤ M) :
    |f (x+z) + f (x-z) - 2*f x| ≤ 2*M*z^2 := by
  have hDiff : Differentiable ℝ f := hf.differentiable (by decide)
  have hDeriv : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  obtain ⟨a, ha, hA⟩ := exists_deriv_eq_slope f (show x-z < x by linarith)
    hDiff.continuous.continuousOn hDiff.differentiableOn
  obtain ⟨b, hb, hB⟩ := exists_deriv_eq_slope f (show x < x+z by linarith)
    hDiff.continuous.continuousOn hDiff.differentiableOn
  have hab : a < b := ha.2.trans hb.1
  obtain ⟨c, hc, hC⟩ := exists_deriv_eq_slope (deriv f) hab
    hDeriv.continuous.continuousOn hDeriv.differentiableOn
  have hRadius : c ∈ Icc (x-z) (x+z) :=
    ⟨(ha.1.trans hc.1).le, (hc.2.trans hb.2).le⟩
  have hSecond : |deriv (deriv f) c| ≤ M := by
    simpa only [show (2 : ℕ) = 0+1+1 by decide, iteratedDeriv_succ, iteratedDeriv_zero] using hM c hRadius
  rw [show x-(x-z) = z by ring] at hA
  rw [show x+z-x = z by ring] at hB
  have hA' := (eq_div_iff hz.ne').mp hA
  have hB' := (eq_div_iff hz.ne').mp hB
  have hab' : 0 < b-a := sub_pos.mpr hab
  have hC' := (eq_div_iff hab'.ne').mp hC
  rw [show f (x+z) + f (x-z) - 2*f x = (deriv f b - deriv f a)*z by linarith [hA', hB'],
    ← hC', abs_mul, abs_mul, abs_of_pos hz, abs_of_pos hab']
  calc
    _ ≤ M*(b-a)*z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSecond hab'.le) hz.le
    _ ≤ M*(2*z)*z := by
      apply mul_le_mul_of_nonneg_right _ hz.le
      apply mul_le_mul_of_nonneg_left (by linarith [ha.1, hb.2])
      exact (abs_nonneg _).trans hSecond
    _ = _ := by ring

private theorem cauchyPDFReal_local_le {scale : ℝ≥0} (hs : 0 < scale) {x y : ℝ}
    (hNear : |x-y| ≤ (scale : ℝ)) :
    cauchyPDFReal 0 scale y ≤ 3*cauchyPDFReal 0 scale x := by
  have hS : 0 < (scale : ℝ) := hs
  have hDistSq : (x-y)^2 ≤ (scale : ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hNear 2
  have hDen : x^2+(scale : ℝ)^2 ≤ 3*(y^2+(scale : ℝ)^2) := by
    nlinarith [sq_nonneg ((x-y)-y)]
  have hDenPos : 0 < (x^2+(scale : ℝ)^2)/3 := by positivity
  have hInv := inv_anti₀ hDenPos (show (x^2+(scale : ℝ)^2)/3 ≤ y^2+(scale : ℝ)^2 by linarith)
  have hInv' : (y^2+(scale : ℝ)^2)⁻¹ ≤ 3 * (x^2+(scale : ℝ)^2)⁻¹ := by
    convert hInv using 1
    rw [div_eq_mul_inv, mul_inv_rev, inv_inv]
  simp only [cauchyPDFReal_def, sub_zero]
  calc
    _ ≤ Real.pi⁻¹ * (scale : ℝ) * (3*(x^2+(scale : ℝ)^2)⁻¹) :=
      mul_le_mul_of_nonneg_left hInv' (by positivity)
    _ = _ := by ring

private theorem inv_sq_le_cauchyPDF {scale : ℝ≥0} (hs : 0 < scale) {z : ℝ}
    (hz : (scale : ℝ) ≤ z) :
    (z^2)⁻¹ ≤ (2*Real.pi/(scale : ℝ))*cauchyPDFReal 0 scale z := by
  have hS : 0 < (scale : ℝ) := hs
  have hp : 0 < (z^2+(scale : ℝ)^2)/2 := by positivity
  have hinv := inv_anti₀ hp
    (show (z^2+(scale : ℝ)^2)/2 ≤ z^2 by nlinarith [pow_le_pow_left₀ hS.le hz 2])
  rw [cauchyPDFReal_def, sub_zero]
  convert hinv using 1
  rw [show (((z^2+(scale : ℝ)^2)/2)⁻¹) = 2*(z^2+(scale : ℝ)^2)⁻¹ by
    rw [div_eq_mul_inv, mul_inv_rev, inv_inv]]
  field_simp [Real.pi_ne_zero, hS.ne']

private theorem cauchyPDF_product_integrable_integral {scale : ℝ≥0} (hs : 0 < scale) (x : ℝ) :
    Integrable (fun z => cauchyPDFReal 0 scale (x-z)*cauchyPDFReal 0 scale z) ∧
      (∫ z, cauchyPDFReal 0 scale (x-z)*cauchyPDFReal 0 scale z) =
        cauchyPDFReal 0 (scale+scale) x := by
  let p := cauchyPDFReal 0 scale
  have hNonneg (z : ℝ) : 0 ≤ p z := (cauchyPDF_pos 0 hs.ne' z).le
  have hCont : Continuous p := by
    rw [← iteratedDeriv_zero (f := p)]
    exact continuous_iff_continuousAt.mpr fun z =>
      (hasDerivAt_iteratedDeriv_cauchyPDFReal hs 0 z).continuousAt
  constructor
  · have hPint : Integrable p := integrable_cauchyPDFReal 0
    refine (hPint.const_mul ((Real.pi*(scale : ℝ))⁻¹)).mono' (by fun_prop) ?_
    filter_upwards with z
    change ‖p (x-z)*p z‖ ≤ (Real.pi*(scale : ℝ))⁻¹*p z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hNonneg _) (hNonneg _))]
    apply mul_le_mul_of_nonneg_right _ (hNonneg _)
    have h := abs_iteratedDeriv_cauchyPDFReal_le_uniform hs 0 (x-z)
    simpa [iteratedDeriv_zero, abs_of_nonneg (cauchyPDF_pos 0 hs.ne' (x-z)).le, mul_inv_rev, mul_comm] using h
  · have h := integral_cauchyPDFReal_sub_cauchyMeasure hs scale x
    rw [cauchyMeasure_of_scale_ne_zero 0 hs.ne',
      integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 scale)
        (ae_of_all _ fun z => by simp [cauchyPDF_def])] at h
    calc
      _ = ∫ z, (cauchyPDF 0 scale z).toReal • cauchyPDFReal 0 scale (x-z) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hs.ne' z).le,
          smul_eq_mul, mul_comm]
      _ = _ := h

private theorem cauchyPDF_product_add_integrable_integral {scale : ℝ≥0} (hs : 0 < scale) (x : ℝ) :
    Integrable (fun z => cauchyPDFReal 0 scale (x+z)*cauchyPDFReal 0 scale z) ∧
      (∫ z, cauchyPDFReal 0 scale (x+z)*cauchyPDFReal 0 scale z) =
        cauchyPDFReal 0 (scale+scale) x := by
  have h := cauchyPDF_product_integrable_integral hs x
  have hEq : (fun z => cauchyPDFReal 0 scale (x+z)*cauchyPDFReal 0 scale z) =
      fun z => cauchyPDFReal 0 scale (x - (-z))*cauchyPDFReal 0 scale (-z) := by
    funext z
    simp only [sub_neg_eq_add, cauchyPDFReal_def, sub_zero, neg_sq]
  rw [hEq]
  refine ⟨(Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable h.1, ?_⟩
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun z : ℝ => cauchyPDFReal 0 scale (x-z)*cauchyPDFReal 0 scale z)).trans h.2

/-- `universalityperturbation2`: Cauchy bounds on a smooth function and its
second derivative control the cutoff generator by the same Cauchy profile.
The estimate is uniform in the cutoff, as needed in LSY v4 (5.35). -/
theorem abs_truncatedCauchySymmetricGenerator_le_cauchy {scale : ℝ≥0} (hs : 0 < scale)
    (density : ℝ≥0) (cutoff : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {valueBound secondBound : ℝ} (hValueBound : 0 ≤ valueBound) (hSecondBound : 0 ≤ secondBound)
    (hValue : ∀ y, |f y| ≤ valueBound*cauchyPDFReal 0 scale y)
    (hSecond : ∀ y, |iteratedDeriv 2 f y| ≤ (secondBound/(scale : ℝ)^2)*cauchyPDFReal 0 scale y)
    (x : ℝ) :
    |truncatedCauchySymmetricGenerator density cutoff f x| ≤
      (density : ℝ) * ((6*secondBound+(8*Real.pi+2)*valueBound)/(scale : ℝ)) *
        cauchyPDFReal 0 scale x := by
  let p := cauchyPDFReal 0 scale
  let γ : ℝ := scale
  let C := (6*secondBound/γ^2)*p x
  let A := valueBound*(2*Real.pi/γ)
  let T := 2*valueBound*p x
  let near := (Ioc 0 γ).indicator (fun _ => C)
  let far (z : ℝ) := A*(p (x+z)*p z + p (x-z)*p z)
  let tail (z : ℝ) := T*cauchyRightTailWeight γ z
  let bound (z : ℝ) := near z + far z + tail z
  let F := (Ioc 0 cutoff).indicator (fun z => (f (x+z)+f (x-z)-2*f x)/z^2)
  have hγ : 0 < γ := hs
  have hp (y : ℝ) : 0 ≤ p y := (cauchyPDF_pos 0 hs.ne' y).le
  have hC : 0 ≤ C := by dsimp [C]; exact mul_nonneg (by positivity) (hp x)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : 0 ≤ T := by dsimp [T]; exact mul_nonneg (by positivity) (hp x)
  have hNearInt : Integrable near :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrable_const (μ := volume.restrict (Ioc 0 γ)) C)
  have hPlus := cauchyPDF_product_add_integrable_integral hs x
  have hMinus := cauchyPDF_product_integrable_integral hs x
  have hFarInt : Integrable far := (hPlus.1.add hMinus.1).const_mul A
  have hTailInt : Integrable tail := (integrable_cauchyRightTailWeight hγ).const_mul T
  have hBoundInt : Integrable bound := (hNearInt.add hFarInt).add hTailInt
  have hNearNonneg (z : ℝ) : 0 ≤ near z := indicator_nonneg (fun _ _ => hC) z
  have hFarNonneg (z : ℝ) : 0 ≤ far z :=
    mul_nonneg hA (add_nonneg (mul_nonneg (hp _) (hp _)) (mul_nonneg (hp _) (hp _)))
  have hTailNonneg (z : ℝ) : 0 ≤ tail z :=
    mul_nonneg hT (indicator_nonneg (fun w _ => inv_nonneg.mpr (sq_nonneg w)) z)
  have hMajorant (z : ℝ) : ‖F z‖ ≤ bound z := by
    by_cases hz : z ∈ Ioc 0 cutoff
    · have hzPos : 0 < z := hz.1
      have hzSq : 0 < z^2 := sq_pos_of_pos hzPos
      have hzInv : 0 ≤ (z^2)⁻¹ := inv_nonneg.mpr hzSq.le
      change ‖(Ioc 0 cutoff).indicator (fun z => (f (x+z)+f (x-z)-2*f x)/z^2) z‖ ≤ _
      rw [indicator_of_mem hz, Real.norm_eq_abs, abs_div, abs_of_nonneg hzSq.le]
      by_cases hzNear : z ≤ γ
      · have hzIn : z ∈ Ioc 0 γ := ⟨hzPos, hzNear⟩
        have hMax (y : ℝ) (hy : y ∈ Icc (x-z) (x+z)) :
            |iteratedDeriv 2 f y| ≤ 3*(secondBound/γ^2)*p x := by
          have hDist : |x-y| ≤ γ := by
            rw [abs_le]
            exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
          refine (hSecond y).trans ?_
          have H := mul_le_mul_of_nonneg_left (cauchyPDFReal_local_le hs hDist)
            (show 0 ≤ secondBound/γ^2 by positivity)
          convert H using 1
          ring
        have hNear' : |f (x+z)+f (x-z)-2*f x| / z^2 ≤ C := by
          apply (div_le_iff₀ hzSq).mpr
          have H := abs_symmetric_second_difference_le hf hzPos hMax
          convert H using 1
          dsimp [C]
          ring
        refine hNear'.trans ?_
        have hN : near z = C := indicator_of_mem hzIn _
        dsimp only [bound]
        rw [hN]
        linarith [hFarNonneg z, hTailNonneg z]
      · have hzFar : z ∈ Ioi γ := lt_of_not_ge hzNear
        have hTri : |f (x+z)+f (x-z)-2*f x| ≤ |f (x+z)|+|f (x-z)|+2*|f x| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact add_le_add (abs_add_le _ _) le_rfl
        rw [div_eq_mul_inv]
        calc
          _ ≤ (|f (x+z)|+|f (x-z)|+2*|f x|)*(z^2)⁻¹ :=
            mul_le_mul_of_nonneg_right hTri hzInv
          _ ≤ (valueBound*(p (x+z)+p (x-z))+T)*(z^2)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ hzInv
            dsimp only [T]
            have H := add_le_add (add_le_add (hValue (x+z)) (hValue (x-z)))
              (mul_le_mul_of_nonneg_left (hValue x) (by norm_num : (0 : ℝ) ≤ 2))
            convert H using 1
            ring
          _ ≤ valueBound*(p (x+z)+p (x-z))*((2*Real.pi/γ)*p z)+T*(z^2)⁻¹ := by
            rw [add_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left (inv_sq_le_cauchyPDF hs hzFar.le)
              (mul_nonneg hValueBound (add_nonneg (hp _) (hp _)))) le_rfl
          _ = far z + tail z := by
            dsimp [far, tail, A, cauchyRightTailWeight, cauchyJumpWeight]
            rw [indicator_of_mem hzFar, cauchyJumpWeight]
            ring
          _ ≤ bound z := by dsimp only [bound]; linarith [hNearNonneg z]
    · change ‖(Ioc 0 cutoff).indicator (fun z => (f (x+z)+f (x-z)-2*f x)/z^2) z‖ ≤ _
      rw [indicator_of_notMem hz, norm_zero]
      exact add_nonneg (add_nonneg (hNearNonneg z) (hFarNonneg z)) (hTailNonneg z)
  have hFmeas : Measurable F := by
    have hfc := hf.continuous
    exact (by fun_prop : Measurable (fun z => (f (x+z)+f (x-z)-2*f x)/z^2)).indicator measurableSet_Ioc
  have hFInt : Integrable F := hBoundInt.mono' hFmeas.aestronglyMeasurable (ae_of_all _ hMajorant)
  have hNearVal : (∫ z, near z) = γ*C := by
    simp only [near, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hγ.le,
      sub_zero, smul_eq_mul]
  have hFarVal : (∫ z, far z) = A*(cauchyPDFReal 0 (scale+scale) x + cauchyPDFReal 0 (scale+scale) x) := by
    dsimp [far]
    rw [integral_const_mul, integral_add hPlus.1 hMinus.1, hPlus.2, hMinus.2]
  have hTailVal : (∫ z, tail z) = T*γ⁻¹ := by
    simp only [tail, cauchyRightTailWeight, integral_const_mul, integral_indicator measurableSet_Ioi,
      integral_cauchyJumpWeight_Ioi hγ]
  have hp2 : cauchyPDFReal 0 (scale+scale) x ≤ 2*p x := by
    have H := cauchyPDFReal_zero_le_scale_ratio hs (le_add_of_nonneg_right hs.le) x
    rw [NNReal.coe_add, add_div, div_self hγ.ne'] at H
    norm_num at H
    exact H
  have hAbs : |∫ z, F z| ≤ ∫ z, bound z :=
    (norm_integral_le_integral_norm F).trans (integral_mono hFInt.norm hBoundInt hMajorant)
  rw [truncatedCauchySymmetricGenerator, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (density : ℝ)),
    ← integral_indicator measurableSet_Ioc]
  change (density : ℝ)*|∫ z, F z| ≤ _
  calc
    _ ≤ (density : ℝ)*∫ z, bound z := mul_le_mul_of_nonneg_left hAbs (by positivity)
    _ = (density : ℝ)*(γ*C +
        A*(cauchyPDFReal 0 (scale+scale) x + cauchyPDFReal 0 (scale+scale) x)+T*γ⁻¹) := by
      have hNF : Integrable (fun z => near z+far z) := hNearInt.add hFarInt
      dsimp only [bound]
      rw [integral_add hNF hTailInt, integral_add hNearInt hFarInt,
        hNearVal, hFarVal, hTailVal]
    _ ≤ (density : ℝ)*(γ*C + A*(2*p x+2*p x)+T*γ⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hp2 hp2) hA)) le_rfl
    _ = _ := by
      dsimp [C, A, T, γ, p]
      field_simp [hγ.ne']
      ring

end LevyProbe
