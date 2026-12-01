module

public import Gaussian.ShiftHelfferFullAreaPartition
public import Gaussian.ShiftHighHorizontalContour
public import Gaussian.ShiftVeryHighVerticalCutoff
public import Gaussian.GOEShiftComplexLoop
import Mathlib.Tactic.Ring

/-! Exact original horizontal and vertical terms of the centered covariance area. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

private theorem integrableOn_shiftHelffer_retained_parts
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ) {ell : ℝ} (hEll : 0 < ell)
    {Z : ℂ → ℂ} (hZ : ContinuousOn Z {z : ℂ | z.im ≠ 0}) :
    let retained := {p : ℝ × ℝ | ell ≤ |p.2|}
    let horizontal := shiftHighHorizontalIntegrand f χ Z
    let vertical (p : ℝ × ℝ) := helfferDbarTwiceVertical f χ p.1 p.2*Z ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
    IntegrableOn horizontal retained ∧ IntegrableOn vertical retained := by
  intro retained horizontal vertical
  let Y := {y : ℝ | ell ≤ |y|}
  let K := tsupport f ×ˢ (tsupport χ ∩ Y)
  have hY : IsClosed Y := isClosed_le continuous_const continuous_abs
  have hKC : IsCompact K := hfS.prod (hχS.inter_right hY)
  have hRetM : MeasurableSet retained := (isClosed_le continuous_const (continuous_abs.comp continuous_snd)).measurableSet
  let z (p : ℝ × ℝ) : ℂ := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hz : Continuous z := (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hZK : ContinuousOn (fun p => Z (z p)) K := hZ.comp hz.continuousOn (fun p hp => by
    have h : p.2 ≠ 0 := abs_pos.mp (hEll.trans_le hp.2.2)
    simpa [z,Complex.mul_im] using h)
  have hf₁ : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2
  have hf₂ : Continuous (deriv (deriv f)) := hf₁.continuous_deriv_one
  have hχ₁ : Continuous (deriv χ) := hχ.continuous_deriv_one
  have hHC : Continuous (fun p : ℝ × ℝ => Complex.I*(p.2:ℂ)*Complex.ofReal (deriv (deriv f) p.1)*(χ p.2:ℂ)) := by
    fun_prop
  have hVC : Continuous (fun p : ℝ × ℝ => helfferDbarTwiceVertical f χ p.1 p.2) := by
    unfold helfferDbarTwiceVertical
    have hf₀ := hf.continuous
    have hf₁' := hf₁.continuous
    fun_prop
  have hHoriz : ContinuousOn horizontal K := hHC.continuousOn.mul hZK
  have hVert : ContinuousOn vertical K := hVC.continuousOn.mul hZK
  have hOff (p : ℝ × ℝ) (hp : p ∈ retained \ K) :
      horizontal p = 0 ∧ vertical p = 0 := by
    by_cases hF : p.1 ∈ tsupport f
    · have hχ : p.2 ∉ tsupport χ := fun h' => hp.2 ⟨hF,h',hp.1⟩
      have h₀ : χ p.2 = 0 := image_eq_zero_of_notMem_tsupport hχ
      have h₁ : deriv χ p.2 = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hχ (tsupport_deriv_subset hm))
      simp [horizontal,vertical,shiftHighHorizontalIntegrand,helfferDbarTwiceVertical,h₀,h₁]
    · have h₀ : f p.1 = 0 := image_eq_zero_of_notMem_tsupport hF
      have h₁ : deriv f p.1 = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hF (tsupport_deriv_subset hm))
      have h₂ : deriv (deriv f) p.1 = 0 := image_eq_zero_of_notMem_tsupport
        (fun hm => hF (tsupport_deriv_subset (tsupport_deriv_subset hm)))
      simp [horizontal,vertical,shiftHighHorizontalIntegrand,helfferDbarTwiceVertical,h₀,h₁,h₂]
  exact ⟨(hHoriz.integrableOn_compact hKC).of_forall_sdiff_eq_zero hRetM (fun p hp => (hOff p hp).1),
    (hVert.integrableOn_compact hKC).of_forall_sdiff_eq_zero hRetM (fun p hp => (hOff p hp).2)⟩

/-- In the original centered covariance area, retain the exact
near-axis integrand and split the retained area into the measured
horizontal and vertical terms. -/
theorem integral_shiftHelffer_covariance_full_area_eq_parts
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ]
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hFlat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (hEven : ∀ y, χ (-y) = χ y)
    {a b ell h : ℝ} (hEll : 0 < ell) (hEllh : ell ≤ h)
    {W : UpperEntries n → ℂ} (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M) :
    let Z := shiftComplexResolventCovariance μ W
    let F (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2*shiftResolventCovariance μ W p.1 p.2
    let X := shiftHighHorizontalIntegrand f χ Z
    let Y (p : ℝ × ℝ) := helfferDbarTwiceVertical f χ p.1 p.2*Z ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
    let low := {p : ℝ × ℝ | |p.2| ≤ ell}
    let retained := {p : ℝ × ℝ | ell ≤ |p.2|}
    let central := Icc a b ×ˢ {y : ℝ | ell ≤ |y| ∧ |y| ≤ h}
    let high := Icc a b ×ˢ {y : ℝ | h ≤ |y|}
    let exterior := (Iic a ∪ Ici b) ×ˢ {y : ℝ | ell ≤ |y|}
    (∫ p,F p) = (∫ p in low,F p)+(∫ p in central,X p)+(∫ p in high,X p)+
      (∫ p in exterior,X p)+(∫ p in retained,Y p) := by
  intro Z F X Y low retained central high exterior
  have hF : Integrable F := (integral_helfferDbarTwice_mul_shiftResolventCovariance hf hχ hfS hχS
    he hFlat hEven hW hM hWM).1
  have hZ : DifferentiableOn ℂ Z {z : ℂ | z.im ≠ 0} := differentiableOn_shiftComplexResolventCovariance hW hM hWM
  obtain ⟨hX,hY⟩ := integrableOn_shiftHelffer_retained_parts hf hχ hfS hχS hEll hZ.continuousOn
  refine integral_shiftHelffer_full_area_eq_closed_strips_with_retained_split hEllh hF hX hY ?_
  intro p hp
  have hy : p.2 ≠ 0 := abs_pos.mp (hEll.trans_le hp)
  have hCoord : Z ((p.1:ℂ)+(p.2:ℂ)*Complex.I) = shiftResolventCovariance μ W p.1 p.2 :=
    shiftComplexResolventCovariance_eq_height hW hM hWM p.1 hy
  unfold F X Y shiftHighHorizontalIntegrand
  rw [← hCoord,helfferDbarTwice_eq_horizontal_add_vertical]
  ring

end LevyProbe
