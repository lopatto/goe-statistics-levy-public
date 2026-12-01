module

public import Gaussian.ShiftVeryHighVerticalCutoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Outside the bulk horizontal interval, the original integrated covariance uses only height bounds. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

private theorem exists_horizontalExteriorHeightMajorant
    {R C D : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (K : ℂ → ℂ)
    (hLow : ∀ x y : ℝ, y ≠ 0 → ‖K ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C/|y|)
    (hHigh : ∀ x y : ℝ, Real.sqrt R ≤ |y| → ‖K ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ D/|y|^2) :
    ∃ m : ℝ → ℝ, Integrable m ∧ (∀ y, 0 ≤ m y) ∧
      (∀ x y : ℝ, y ≠ 0 → |y| * |scaledShiftCutoff R y| * ‖K ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ m y) ∧
      (∫ y, m y) = 2*(C*Real.sqrt R+D*Real.log (2*R/Real.sqrt R)) := by
  let b := Real.sqrt R
  let lo := (Icc 0 b).indicator (fun _ : ℝ => C)
  let hi := (Ioc b (2*R)).indicator (fun y : ℝ => D*y⁻¹)
  let n (y : ℝ) := lo y+hi y
  let m (y : ℝ) := n y+n (-y)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hb : 0 < b := Real.sqrt_pos.mpr hR₀
  have hbR : b ≤ R := by
    change Real.sqrt R ≤ R
    rw [Real.sqrt_le_left hR₀.le]
    nlinarith only [hR,mul_nonneg hR₀.le (sub_nonneg.mpr hR)]
  have hbTop : b ≤ 2*R := hbR.trans (by linarith only [hR])
  have hLo : Integrable lo := (integrable_indicator_iff measurableSet_Icc).mpr
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
  have hInv : ContinuousOn (fun y : ℝ => y⁻¹) (uIcc b (2*R)) := by
    rw [uIcc_of_le hbTop]
    exact continuousOn_id.inv₀ fun y hy => (hb.trans_le hy.1).ne'
  have hHi : Integrable hi :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hInv.intervalIntegrable.1.const_mul _)
  have hn : Integrable n := hLo.add hHi
  have hnN : Integrable (fun y => n (-y)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hn
  have hLo₀ (y : ℝ) : 0 ≤ lo y := indicator_nonneg (fun _ _ => hC) y
  have hHi₀ (y : ℝ) : 0 ≤ hi y := indicator_nonneg (fun _ hy =>
    mul_nonneg hD (inv_nonneg.mpr (hb.trans (mem_Ioc.mp hy).1).le)) y
  have hn₀ (y : ℝ) : 0 ≤ n y := add_nonneg (hLo₀ _) (hHi₀ _)
  have hAbs (y : ℝ) : n |y| ≤ m y := by
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      exact le_add_of_nonneg_right (hn₀ _)
    · rw [abs_of_neg hy]
      exact le_add_of_nonneg_left (hn₀ _)
  refine ⟨m,hn.add hnN,fun y => add_nonneg (hn₀ _) (hn₀ _),?_,?_⟩
  · intro x y hy
    apply le_trans _ (hAbs y)
    have hy₀ := abs_pos.mpr hy
    have hχ : |scaledShiftCutoff R y| ≤ 1 := by
      rw [abs_of_nonneg (scaledShiftCutoff_mem_Icc R y).1]
      exact (scaledShiftCutoff_mem_Icc R y).2
    have hχDrop : |y| * |scaledShiftCutoff R y| * ‖K ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
        |y| * ‖K ((x:ℂ)+(y:ℂ)*Complex.I)‖ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hy₀.le hχ) (norm_nonneg _)
    by_cases hTop : |y| ≤ 2*R
    · apply hχDrop.trans
      by_cases hSmall : |y| ≤ b
      · have hAt : lo |y| = C := indicator_of_mem (show |y| ∈ Icc (0:ℝ) b from ⟨hy₀.le,hSmall⟩) _
        have hRaw := mul_le_mul_of_nonneg_left (hLow x y hy) hy₀.le
        have hEq : |y| * (C/|y|) = C := by field_simp [hy₀.ne']
        exact (hRaw.trans_eq hEq).trans (hAt.symm.le.trans (le_add_of_nonneg_right (hHi₀ _)))
      · have hAbove := lt_of_not_ge hSmall
        have hAt : hi |y| = D*(|y|)⁻¹ := indicator_of_mem (show |y| ∈ Ioc b (2*R) from ⟨hAbove,hTop⟩) _
        have hRaw := mul_le_mul_of_nonneg_left (hHigh x y hAbove.le) hy₀.le
        have hEq : |y| * (D/|y|^2) = D*(|y|)⁻¹ := by field_simp [hy₀.ne']
        exact (hRaw.trans_eq hEq).trans (hAt.symm.le.trans (le_add_of_nonneg_left (hLo₀ _)))
    · rw [scaledShiftCutoff_eq_zero hR₀ (le_of_not_ge hTop),abs_zero,mul_zero,zero_mul]
      exact hn₀ _
  · have hEven := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding n
    have hLoVal : (∫ y, lo y) = C*b := by
      rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,sub_zero,max_eq_left hb.le,smul_eq_mul]
      ring
    have hHiVal : (∫ y, hi y) = D*Real.log (2*R/b) := by
      rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hbTop,
        intervalIntegral.integral_const_mul,integral_inv_of_pos hb (hb.trans_le hbTop)]
    change (∫ y, n y+n (-y)) = _
    rw [integral_add hn hnN,show (∫ y, n (-y)) = ∫ y, n y from hEven]
    change (∫ y, lo y+hi y)+(∫ y, lo y+hi y) = _
    rw [integral_add hLo hHi,hLoVal,hHiVal]
    ring

/-- The two-height bound for the original horizontal cutoff contribution.
Only the exterior second-derivative mass enters. Both signs and all
retained heights are included in the same estimate. -/
theorem norm_integral_horizontalExterior_le
    {R ℓ C D : ℝ} (hR : 1 ≤ R) (hℓ : 0 < ℓ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hF : Integrable (deriv (deriv f)))
    {S : Set ℝ} (hS : MeasurableSet S)
    (K : ℂ → ℂ) (hK : Measurable K)
    (hLow : ∀ x y : ℝ, y ≠ 0 → ‖K ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C/|y|)
    (hHigh : ∀ x y : ℝ, Real.sqrt R ≤ |y| → ‖K ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ D/|y|^2) :
    let E := S ×ˢ {y : ℝ | ℓ ≤ |y|}
    let F (p : ℝ × ℝ) := Complex.I*(p.2:ℂ)*Complex.ofReal (deriv (deriv f) p.1)*
      (scaledShiftCutoff R p.2:ℂ)*K ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
    IntegrableOn F E ∧
      ‖∫ p in E, F p‖ ≤ (∫ x in S, |deriv (deriv f) x|)*
        (2*(C*Real.sqrt R+D*Real.log (2*R/Real.sqrt R))) := by
  intro E F
  obtain ⟨m,hm,hm₀,hMaj,hMass⟩ := exists_horizontalExteriorHeightMajorant hR hC hD K hLow hHigh
  let a (x : ℝ) := S.indicator (fun u => |deriv (deriv f) u|) x
  have ha : Integrable a := hF.abs.indicator hS
  have hE : MeasurableSet E := hS.prod (measurableSet_le measurable_const continuous_abs.measurable)
  have hP : Integrable (fun p : ℝ × ℝ => a p.1*m p.2) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact ha.mul_prod hm
  have hDff : Continuous (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2.continuous_deriv_one
  have hXY (p : ℝ × ℝ) : ‖E.indicator F p‖ ≤ a p.1*m p.2 := by
    by_cases hp : p ∈ E
    · rw [indicator_of_mem hp]
      have hx : p.1 ∈ S := hp.1
      have hy : p.2 ≠ 0 := abs_pos.mp (hℓ.trans_le hp.2)
      rw [show a p.1 = |deriv (deriv f) p.1| from indicator_of_mem hx _]
      change ‖Complex.I*(p.2:ℂ)*Complex.ofReal (deriv (deriv f) p.1)*
        (scaledShiftCutoff R p.2:ℂ)*K ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖ ≤ _
      simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ = |deriv (deriv f) p.1| *
            (|p.2| * |scaledShiftCutoff R p.2| * ‖K ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hMaj _ _ hy) (abs_nonneg _)
    · rw [indicator_of_notMem hp,norm_zero]
      exact mul_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) _) (hm₀ _)
  have hFMeas : Measurable F := by
    have hX := Complex.continuous_ofReal.measurable.comp (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
    have hY := Complex.continuous_ofReal.measurable.comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
    have hf₂ : Measurable (fun p : ℝ × ℝ => Complex.ofReal (deriv (deriv f) p.1)) :=
      Complex.continuous_ofReal.measurable.comp (hDff.measurable.comp measurable_fst)
    have hCut : Measurable (fun p : ℝ × ℝ => (scaledShiftCutoff R p.2:ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
      ((contDiff_scaledShiftCutoff R).continuous.measurable.comp measurable_snd)
    exact (((measurable_const.mul hY).mul hf₂).mul hCut).mul (hK.comp (hX.add (hY.mul measurable_const)))
  have hInt : Integrable (E.indicator F) := hP.mono'
    (hFMeas.indicator hE).aestronglyMeasurable (ae_of_all _ hXY)
  refine ⟨(integrable_indicator_iff hE).mp hInt,?_⟩
  rw [← integral_indicator hE]
  refine (norm_integral_le_of_norm_le hP (ae_of_all _ hXY)).trans_eq ?_
  rw [Measure.volume_eq_prod ℝ ℝ,integral_prod_mul,hMass,integral_indicator hS]

end LevyProbe
