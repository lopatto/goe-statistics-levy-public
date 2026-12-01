module

public import Gaussian.DeformedShiftT1ContourBalance
public import Gaussian.DeformedShiftT2PairedHeightComposition
public import Gaussian.ShiftHelfferSignedArea
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both applications of the local contour estimate use the same
positive height budget. The signed integral keeps all four sectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate ContDiff Interval

namespace LevyProbe

private theorem norm_integral_helfferDbarTwice_positive_height_budget
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b ℓ q h B : ℝ} (hab : a ≤ b) (hℓ : 0 < ℓ) (hℓq : ℓ ≤ q) (hqh : q ≤ h)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hFlat : ∀ y ∈ [[ℓ,h]], χ y = 1) (hFlat' : ∀ y ∈ [[ℓ,h]], deriv χ y = 0)
    (hL₁ : (∫ x in a..b, |deriv f x|) ≤ B)
    (hL₂ : (∫ x in a..b, |deriv (deriv f) x|) ≤ B/q)
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[ℓ,h]], (x:ℂ)+(y:ℂ)*Complex.I ∈ U)
    {E : ℝ → ℝ} (hEC : ContinuousOn E (Icc ℓ h)) (hE₀ : ∀ y ∈ Icc ℓ h, 0 ≤ E y)
    (hPoint : ∀ x ∈ [[a,b]], ∀ y ∈ Icc ℓ h, ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ E y) :
    ‖helfferDbarTwiceRectangleIntegral f χ a b ℓ h F‖ ≤ deformedShiftT2PairedHeightBudget B ℓ q h E := by
  have hℓh := hℓq.trans hqh
  have hq := hℓ.trans_le hℓq
  have hh := hq.trans_le hqh
  let L := ∫ y in ℓ..q, y*E y
  let H := (∫ y in q..h, E y)+q*E q+h*E h
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg hℓq fun y hy =>
    mul_nonneg (hℓ.le.trans hy.1) (hE₀ y ⟨hy.1,hy.2.trans hqh⟩)
  have hH : 0 ≤ H := add_nonneg (add_nonneg
    (intervalIntegral.integral_nonneg hqh fun y hy => hE₀ y ⟨hℓq.trans hy.1,hy.2⟩)
    (mul_nonneg hq.le (hE₀ q ⟨hℓq,hqh⟩))) (mul_nonneg hh.le (hE₀ h ⟨hℓh,le_rfl⟩))
  have hEC' : ContinuousOn E [[ℓ,h]] := by rwa [uIcc_of_le hℓh]
  have hP x hx y (hy : y ∈ [[ℓ,h]]) := hPoint x hx y (by rwa [uIcc_of_le hℓh] at hy)
  calc
    _ ≤ (∫ x in a..b, |deriv (deriv f) x|)*L+(∫ x in a..b, |deriv f x|)*H :=
      norm_integral_interval_helfferDbarTwice_mul_split_le_on hf hχ hab hℓ hℓq hqh ha hb
        hFlat hFlat' hU hRect hF hEC' hP
    _ ≤ (B/q)*L+B*H := add_le_add (mul_le_mul_of_nonneg_right hL₂ hL) (mul_le_mul_of_nonneg_right hL₁ hH)
    _ = _ := by unfold L H deformedShiftT2PairedHeightBudget; ring

/-- An absolute-height bound controls both signed rectangles for any
holomorphic kernel on those rectangles. -/
theorem norm_integral_helfferDbarTwice_twoSign_height_budget
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ) (hEven : Function.Even χ)
    {a b ℓ q h B : ℝ} (hab : a ≤ b) (hℓ : 0 < ℓ) (hℓq : ℓ ≤ q) (hqh : q ≤ h)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hFlat : ∀ y ∈ [[ℓ,h]], χ y = 1) (hFlat' : ∀ y ∈ [[ℓ,h]], deriv χ y = 0)
    (hL₁ : (∫ x in a..b, |deriv f x|) ≤ B)
    (hL₂ : (∫ x in a..b, |deriv (deriv f) x|) ≤ B/q)
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    (hRect : ∀ x ∈ [[a,b]], ∀ y : ℝ, |y| ∈ Icc ℓ h → (x:ℂ)+(y:ℂ)*Complex.I ∈ U)
    {E : ℝ → ℝ} (hEC : ContinuousOn E (Icc ℓ h)) (hE₀ : ∀ y ∈ Icc ℓ h, 0 ≤ E y)
    (hPoint : ∀ x ∈ [[a,b]], ∀ y : ℝ, |y| ∈ Icc ℓ h → ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ E |y|) :
    ‖helfferDbarTwiceTwoSignIntegral f χ a b ℓ h F‖ ≤ 2*deformedShiftT2PairedHeightBudget B ℓ q h E := by
  have hℓh := hℓq.trans hqh
  let G : ℂ → ℂ := conj ∘ F ∘ conj
  let V := conj ⁻¹' U
  have hV : IsOpen V := Complex.continuous_conj.isOpen_preimage U hU
  have hG : DifferentiableOn ℂ G V := by
    intro z hz
    exact (differentiableAt_conj_conj_iff.2 ((hF (conj z) hz).differentiableAt (hU.mem_nhds hz))).differentiableWithinAt
  have hC (x y : ℝ) : conj ((x:ℂ)+(y:ℂ)*Complex.I) = (x:ℂ)+((-y:ℝ):ℂ)*Complex.I := by
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  have hMem {y : ℝ} (hy : y ∈ Icc ℓ h) : |y| ∈ Icc ℓ h := by
    simpa only [abs_of_pos (hℓ.trans_le hy.1)] using hy
  have hP₁ (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ Icc ℓ h) :
      ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ E y := by
    simpa only [abs_of_pos (hℓ.trans_le hy.1)] using hPoint x hx y (hMem hy)
  have hP₂ (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ Icc ℓ h) :
      ‖G ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ E y := by
    have h := hPoint x hx (-y) (by simpa only [abs_neg] using hMem hy)
    simpa only [G,Function.comp_apply,hC,Complex.norm_conj,abs_neg,abs_of_pos (hℓ.trans_le hy.1)] using h
  have hUpper := norm_integral_helfferDbarTwice_positive_height_budget hf hχ hab hℓ hℓq hqh ha hb
    hFlat hFlat' hL₁ hL₂ hU hF (fun x hx y hy => hRect x hx y (hMem (by rwa [uIcc_of_le hℓh] at hy)))
    hEC hE₀ hP₁
  have hLower := norm_integral_helfferDbarTwice_positive_height_budget hf hχ hab hℓ hℓq hqh ha hb
    hFlat hFlat' hL₁ hL₂ hV hG (fun x hx y hy => by
      rw [uIcc_of_le hℓh] at hy
      change conj ((x:ℂ)+(y:ℂ)*Complex.I) ∈ U
      rw [hC]
      exact hRect x hx (-y) (by simpa only [abs_neg] using hMem hy)) hEC hE₀ hP₂
  unfold helfferDbarTwiceTwoSignIntegral
  rw [helfferDbarTwiceRectangleIntegral_lower_eq_conj_upper (f:=f) hEven hab hℓ hℓh (G:=G)
    (fun z _ => (Complex.conj_conj (F (conj z))).symm)]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj]
  exact (add_le_add hUpper hLower).trans_eq (by ring)

/-- The inner height budget varies continuously with the outer height. -/
theorem continuousOn_deformedShiftT2PairedHeightBudget_parametric
    {B ℓ q h : ℝ} (hℓq : ℓ ≤ q) (hqh : q ≤ h)
    {E : ℝ → ℝ → ℝ} (hE : ContinuousOn (fun p : ℝ × ℝ => E p.1 p.2) (Icc ℓ h ×ˢ Icc ℓ h)) :
    ContinuousOn (fun y => deformedShiftT2PairedHeightBudget B ℓ q h (E y)) (Icc ℓ h) := by
  let T (x : ℝ) := max ℓ (min h x)
  have hT : Continuous T := continuous_const.max (continuous_const.min continuous_id)
  have hℓh := hℓq.trans hqh
  have hTM (x : ℝ) : T x ∈ Icc ℓ h := ⟨le_max_left _ _,max_le hℓh (min_le_left _ _)⟩
  have hTE {x : ℝ} (hx : x ∈ Icc ℓ h) : T x = x := by unfold T; rw [min_eq_right hx.2,max_eq_right hx.1]
  have hC : Continuous (fun p : ℝ × ℝ => E (T p.1) (T p.2)) :=
    continuousOn_univ.1 (hE.comp ((hT.comp continuous_fst).prodMk (hT.comp continuous_snd)).continuousOn
      (fun p _ => ⟨hTM p.1,hTM p.2⟩))
  have hLo : Continuous (fun y => ∫ v in Icc ℓ q, v*E (T y) (T v)) :=
    continuous_parametric_integral_of_continuous (continuous_snd.mul hC) isCompact_Icc
  have hHi : Continuous (fun y => ∫ v in Icc q h, E (T y) (T v)) :=
    continuous_parametric_integral_of_continuous hC isCompact_Icc
  have hEnd (v : ℝ) : Continuous (fun y => E (T y) (T v)) := hC.comp (continuous_id.prodMk continuous_const)
  let G (y : ℝ) := (B/q)*(∫ v in Icc ℓ q, v*E (T y) (T v))+B*(∫ v in Icc q h, E (T y) (T v))+
    B*(q*E (T y) (T q)+h*E (T y) (T h))
  have hG : Continuous G := ((hLo.const_mul _).add (hHi.const_mul _)).add
    ((((hEnd q).const_mul _).add ((hEnd h).const_mul _)).const_mul _)
  refine hG.continuousOn.congr ?_
  intro y hy
  unfold G deformedShiftT2PairedHeightBudget
  dsimp only
  have hLo' : (∫ v in ℓ..q, v*E y v) = ∫ v in Icc ℓ q, v*E y (T v) := by
    rw [intervalIntegral.integral_of_le hℓq,← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun v hv => by rw [hTE ⟨hv.1,hv.2.trans hqh⟩]
  have hHi' : (∫ v in q..h, E y v) = ∫ v in Icc q h, E y (T v) := by
    rw [intervalIntegral.integral_of_le hqh,← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun v hv => by rw [hTE ⟨hℓq.trans hv.1,hv.2⟩]
  rw [hTE hy,hTE ⟨hℓq,hqh⟩,hTE ⟨hℓh,le_rfl⟩,hLo',hHi']

/-- The actual signed double integral obeys the iterated height
budget. The factor four accounts for both independent height signs. -/
theorem norm_deformedShiftVarianceContourAreaPair_le_nested_height_budget
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ) (hEven : Function.Even χ)
    {a b ℓ q h B : ℝ} (hab : a ≤ b) (hℓ : 0 < ℓ) (hℓq : ℓ ≤ q) (hqh : q ≤ h) (hB : 0 ≤ B)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hFlat : ∀ y ∈ [[ℓ,h]], χ y = 1) (hFlat' : ∀ y ∈ [[ℓ,h]], deriv χ y = 0)
    (hL₁ : (∫ x in a..b, |deriv f x|) ≤ B)
    (hL₂ : (∫ x in a..b, |deriv (deriv f) x|) ≤ B/q)
    {U : Set ℂ} (hU : IsOpen U)
    (hRect : ∀ x ∈ [[a,b]], ∀ y : ℝ, |y| ∈ Icc ℓ h → (x:ℂ)+(y:ℂ)*Complex.I ∈ U)
    {F : ℂ → ℂ → ℂ} (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ {v : ℂ | v.im ≠ 0}))
    {E : ℝ → ℝ → ℝ} (hEC : ContinuousOn (fun p : ℝ × ℝ => E p.1 p.2) (Icc ℓ h ×ˢ Icc ℓ h))
    (hE₀ : ∀ y ∈ Icc ℓ h, ∀ v ∈ Icc ℓ h, 0 ≤ E y v)
    (hPoint : ∀ x ∈ [[a,b]], ∀ y : ℝ, |y| ∈ Icc ℓ h →
      ∀ x' ∈ [[a,b]], ∀ v : ℝ, |v| ∈ Icc ℓ h →
        ‖F ((x:ℂ)+(y:ℂ)*Complex.I) ((x':ℂ)+(v:ℂ)*Complex.I)‖ ≤ E |y| |v|) :
    let D := Icc a b ×ˢ {y : ℝ | ℓ ≤ |y| ∧ |y| ≤ h}
    let J := deformedShiftT2PairedHeightBudget B ℓ q h
    ‖deformedShiftVarianceContourAreaPair f f χ D D F‖ ≤ 4*J (fun y => J (E y)) := by
  intro D J
  let V : Set ℂ := {v | v.im ≠ 0}
  have hV : IsOpen V := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hWin (x y : ℝ) (hy : |y| ∈ Icc ℓ h) : (x:ℂ)+(y:ℂ)*Complex.I ∈ V := by
    simpa [V,Complex.mul_im] using abs_pos.mp (hℓ.trans_le hy.1)
  let G (z : ℂ) := helfferDbarTwiceTwoSignIntegral f χ a b ℓ h (F z)
  have hG : DifferentiableOn ℂ G U := differentiableOn_helfferDbarTwiceTwoSignIntegral_of_joint hU hf hχ hab hℓ
    (hℓq.trans hqh) hF
  have hE₁ (y : ℝ) (hy : y ∈ Icc ℓ h) : ContinuousOn (E y) (Icc ℓ h) :=
    hEC.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hv => ⟨hy,hv⟩)
  have hJ₀ (y : ℝ) (hy : y ∈ Icc ℓ h) : 0 ≤ J (E y) := by
    unfold J deformedShiftT2PairedHeightBudget
    have hq := hℓ.trans_le hℓq
    have hh := hq.trans_le hqh
    have hLo : 0 ≤ ∫ v in ℓ..q, v*E y v := intervalIntegral.integral_nonneg hℓq fun v hv =>
      mul_nonneg (hℓ.le.trans hv.1) (hE₀ y hy v ⟨hv.1,hv.2.trans hqh⟩)
    have hHi : 0 ≤ ∫ v in q..h, E y v := intervalIntegral.integral_nonneg hqh fun v hv =>
      hE₀ y hy v ⟨hℓq.trans hv.1,hv.2⟩
    have hQ := hE₀ y hy q ⟨hℓq,hqh⟩
    have hH := hE₀ y hy h ⟨hℓq.trans hqh,le_rfl⟩
    positivity
  have hGB (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : |y| ∈ Icc ℓ h) :
      ‖G ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ 2*J (E |y|) := by
    let z := (x:ℂ)+(y:ℂ)*Complex.I
    have hz := hRect x hx y hy
    have hfz : DifferentiableOn ℂ (F z) V :=
      hF.comp ((differentiable_const (c:=z) : Differentiable ℂ (fun _ : ℂ => z)).prodMk differentiable_id).differentiableOn
        (fun _ hv => ⟨hz,hv⟩)
    exact norm_integral_helfferDbarTwice_twoSign_height_budget hf hχ hEven hab hℓ hℓq hqh ha hb
      hFlat hFlat' hL₁ hL₂ hV hfz (fun x _ y hy => hWin x y hy) (hE₁ |y| hy) (hE₀ |y| hy)
      (hPoint x hx y hy)
  have hJc := continuousOn_deformedShiftT2PairedHeightBudget_parametric (B:=B) hℓq hqh hEC
  have hNest := norm_integral_helfferDbarTwice_twoSign_height_budget hf hχ hEven hab hℓ hℓq hqh ha hb
    hFlat hFlat' hL₁ hL₂ hU hG hRect (hJc.const_mul 2)
    (fun y hy => mul_nonneg (by norm_num) (hJ₀ y hy)) hGB
  have hScale : J (fun y => 2*J (E y)) = 2*J (fun y => J (E y)) :=
    deformedShiftT2PairedHeightBudget_const_mul hℓq hqh hJc
  change ‖helfferDbarTwiceTwoSignIntegral f χ a b ℓ h G‖ ≤ 2*J (fun y => 2*J (E y)) at hNest
  rw [hScale] at hNest
  rw [helfferDbarTwiceTwoSignIntegral_nested_eq_areaPair hf hf hχ hab hℓ (hℓq.trans hqh) hU hF
    (fun p hp => hRect p.1 (by rw [uIcc_of_le hab]; exact hp.1) p.2 hp.2)] at hNest
  exact hNest.trans_eq (by ring)

end LevyProbe
