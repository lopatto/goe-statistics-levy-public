module

public import Gaussian.ShiftHighHorizontalContour
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both signs of the high horizontal area give the same logarithmic bound. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

private theorem shiftHighHorizontal_rectangle
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : Continuous χ)
    {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v)
    (hY : ∀ y ∈ Icc u v, y ≠ 0) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0}) :
    let W := shiftHighHorizontalIntegrand f χ F
    IntegrableOn W (Icc a b ×ˢ Icc u v) ∧
      (∫ p in Icc a b ×ˢ Icc u v, W p) = ∫ y in u..v, ∫ x in a..b, W (x,y) := by
  intro W
  let D := Icc a b ×ˢ Icc u v
  let z (p : ℝ × ℝ) : ℂ := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hzC : Continuous z := (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2
  have hK : ContinuousOn (F ∘ z) D :=
    hF.continuousOn.comp hzC.continuousOn (fun p hp => by simpa [z,Complex.mul_im] using hY p.2 hp.2)
  have hW : ContinuousOn W D := by
    unfold W shiftHighHorizontalIntegrand
    exact (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp (hf'.continuous_deriv_one.comp continuous_fst))).mul
      (Complex.continuous_ofReal.comp (hχ.comp continuous_snd))).continuousOn.mul hK
  have hI : IntegrableOn W (Icc a b ×ˢ Icc u v) := hW.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine ⟨hI,?_⟩
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hI
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,integral_prod_symm _ hI,
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le huv]
  exact integral_congr_ae (ae_of_all _ fun y => by
    change (∫ x in Icc a b,W (x,y)) = ∫ x in a..b, W (x,y)
    rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab])

/-- With the high part of the covariance holomorphic, its derivative
bound controls the exact horizontal area on the two high half-strips.
The support of the altitude cutoff supplies the upper limit (2R). -/
theorem norm_integral_shiftHighHorizontal_high_area_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχc : Continuous χ)
    {a b h R B K : ℝ} (hab : a ≤ b) (hh : 0 < h) (hH : h ≤ 2*R)
    (hχ : ∀ y, |χ y| ≤ 1) (hCut : ∀ y, 2*R ≤ |y| → χ y = 0)
    (ha : deriv f a = 0) (hb : deriv f b = 0) (hK : 0 ≤ K)
    (hL : (∫ x in a..b, |deriv f x|) ≤ B)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0})
    (hPoint : ∀ x ∈ [[a,b]], ∀ y : ℝ, h ≤ |y| →
      ‖deriv F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ K/y^2) :
    ‖∫ p in Icc a b ×ˢ {y : ℝ | h ≤ |y|}, shiftHighHorizontalIntegrand f χ F p‖ ≤
      2*B*K*Real.log (2*R/h) := by
  let H := 2*R
  let D₀ := Icc a b ×ˢ {y : ℝ | h ≤ |y|}
  let DPos := Icc a b ×ˢ Icc h H
  let DNeg := Icc a b ×ˢ Icc (-H) (-h)
  let W := shiftHighHorizontalIntegrand f χ F
  have hZPos (y : ℝ) (hy : y ∈ Icc h H) : y ≠ 0 := (hh.trans_le hy.1).ne'
  have hZNeg (y : ℝ) (hy : y ∈ Icc (-H) (-h)) : y ≠ 0 :=
    (hy.2.trans_lt (neg_lt_zero.mpr hh)).ne
  have hD₀ : MeasurableSet D₀ := measurableSet_Icc.prod
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hDisj : Disjoint DPos DNeg := Set.disjoint_left.mpr fun p hp hq => by
    have h₁ : h ≤ p.2 := hp.2.1
    have h₂ : p.2 ≤ -h := hq.2.2
    linarith only [hh,h₁,h₂]
  have hSub : DPos ∪ DNeg ⊆ D₀ := by
    rintro p (hp|hp)
    · exact ⟨hp.1,hp.2.1.trans (le_abs_self _)⟩
    · have hp' : p.2 ≤ -h := hp.2.2
      exact ⟨hp.1,(by simpa only [neg_neg] using neg_le_neg hp' : h ≤ -p.2).trans (neg_le_abs _)⟩
  have hCutEq : (∫ p in D₀,W p) = ∫ p in DPos ∪ DNeg,W p := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD₀ hSub
    intro p hp
    have hp₁ : p.1 ∈ Icc a b := hp.1.1
    have hp₂ : h ≤ |p.2| := hp.1.2
    have hGap : H < |p.2| := by
      by_contra! hBound
      apply hp.2
      by_cases hp₀ : 0 ≤ p.2
      · rw [abs_of_nonneg hp₀] at hp₂ hBound
        exact Or.inl ⟨hp₁,hp₂,hBound⟩
      · rw [abs_of_neg (lt_of_not_ge hp₀)] at hp₂ hBound
        exact Or.inr ⟨hp₁,(neg_le.mp hBound),(le_neg.mpr hp₂)⟩
    simp [W,shiftHighHorizontalIntegrand,hCut p.2 hGap.le]
  obtain ⟨hIPos,hEqPos⟩ := shiftHighHorizontal_rectangle hf hχc hab hH hZPos hF
  obtain ⟨hINeg,hEqNeg⟩ := shiftHighHorizontal_rectangle hf hχc hab (neg_le_neg hH) hZNeg hF
  have hMNeg : MeasurableSet DNeg := measurableSet_Icc.prod measurableSet_Icc
  have hPos (y : ℝ) (hy : y ∈ [[h,H]]) : h ≤ y := by rw [uIcc_of_le hH] at hy; exact hy.1
  have hNeg (y : ℝ) (hy : y ∈ [[-H,-h]]) : y ≤ -h := by rw [uIcc_of_le (neg_le_neg hH)] at hy; exact hy.2
  have hAPos : (∫ y in h..H, (|y|)⁻¹) = Real.log (H/h) := by
    rw [← integral_inv_of_pos hh (hh.trans_le hH)]
    exact intervalIntegral.integral_congr (fun y hy => by rw [abs_of_pos (hh.trans_le (hPos y hy))])
  have hANeg : (∫ y in (-H)..(-h), (|y|)⁻¹) = Real.log (H/h) := by
    have hRev := intervalIntegral.integral_comp_neg (a:=h) (b:=H) (f:=fun y : ℝ => (|y|)⁻¹)
    simp only [abs_neg] at hRev
    exact hRev.symm.trans hAPos
  have hNormPos := norm_integral_shiftHighHorizontal_strip_le hf hχc hab hH
    (fun y hy => (hh.trans_le (hPos y hy)).ne') hχ ha hb hK hL hF
    (fun x hx y hy => hPoint x hx y ((hPos y hy).trans (le_abs_self _)))
  have hNormNeg := norm_integral_shiftHighHorizontal_strip_le hf hχc hab (neg_le_neg hH)
    (fun y hy => ((hNeg y hy).trans_lt (neg_lt_zero.mpr hh)).ne) hχ ha hb hK hL hF
    (fun x hx y hy => hPoint x hx y ((by simpa only [neg_neg] using neg_le_neg (hNeg y hy) : h ≤ -y).trans (neg_le_abs _)))
  change ‖∫ p in D₀,W p‖ ≤ _
  rw [hCutEq,setIntegral_union hDisj hMNeg hIPos hINeg,hEqPos,hEqNeg]
  rw [hAPos] at hNormPos
  rw [hANeg] at hNormNeg
  exact (norm_add_le _ _).trans ((add_le_add hNormPos hNormNeg).trans_eq (by unfold H; ring))

end LevyProbe
