module

public import Gaussian.ShiftJointHolomorphicCompactIntegral
public import Gaussian.DeformedShiftVarianceContourRectangleIBP
import Mathlib.MeasureTheory.Integral.Prod

/-! The exact inner Helffer–Sjöstrand integral is holomorphic in the outer variable. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

/-- A fixed rectangle of inner spectral parameters gives a holomorphic
outer function. The equality with the nested interval integrals is
on the actual rectangle, including its two height boundaries. -/
theorem differentiableOn_integral_interval_helfferDbarTwice_mul_of_joint
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b ell h : ℝ} (hab : a ≤ b) (hEllh : ell ≤ h)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], (x:ℂ)+(y:ℂ)*Complex.I ∈ V)
    {F : ℂ → ℂ → ℂ} (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ V)) :
    DifferentiableOn ℂ (fun z => ∫ y in ell..h, ∫ x in a..b,
      helfferDbarTwice f χ x y*F z ((x:ℂ)+(y:ℂ)*Complex.I)) U := by
  let rect : Set (ℝ × ℝ) := Icc a b ×ˢ Icc ell h
  let g (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let K := g '' rect
  let W (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  let μ := volume.restrict rect
  have hRectC : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  have hRectM : MeasurableSet rect := measurableSet_Icc.prod measurableSet_Icc
  have hg : Continuous g := (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hK : IsCompact K := hRectC.image hg
  have hKn : K.Nonempty :=
    ⟨g (a,ell),⟨(a,ell),⟨left_mem_Icc.mpr hab,left_mem_Icc.mpr hEllh⟩,rfl⟩⟩
  have hKV : K ⊆ V := by
    rintro v ⟨p,hp,rfl⟩
    exact hRect p.1 (by rw [uIcc_of_le hab]; exact hp.1) p.2
      (by rw [uIcc_of_le hEllh]; exact hp.2)
  have hW : Continuous W := continuous_uncurry_helfferDbarTwice hf hχ
  have hWI : Integrable W μ := hW.continuousOn.integrableOn_compact hRectC
  have hSupp : ∀ᵐ p ∂μ, g p ∈ K := (ae_restrict_mem hRectM).mono fun p hp => ⟨p,hp,rfl⟩
  have hD := differentiableOn_integral_mul_of_joint_compact hU hV hK hKn hKV hF hg.measurable hSupp hWI
  apply hD.congr
  intro z hz
  have hCont : ContinuousOn (fun p => F z (g p)) rect :=
    hF.continuousOn.comp (continuous_const.prodMk hg).continuousOn (fun p hp => ⟨hz,hKV ⟨p,hp,rfl⟩⟩)
  have hI : IntegrableOn (fun p => W p*F z (g p)) rect :=
    (hW.continuousOn.mul hCont).integrableOn_compact hRectC
  symm
  change (∫ p in rect,W p*F z (g p)) = ∫ y in ell..h, ∫ x in a..b, W (x,y)*F z (g (x,y))
  unfold rect at hI ⊢
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hI
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,integral_prod_symm _ hI,
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hEllh]
  exact integral_congr_ae (ae_of_all _ fun y => by
    change (∫ x in Icc a b,W (x,y)*F z (g (x,y))) = ∫ x in a..b, W (x,y)*F z (g (x,y))
    rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab])

/-- Both nonreal inner contours can be added before applying the
outer holomorphic contour estimate. -/
theorem differentiableOn_integral_interval_helfferDbarTwice_mul_two_signs_of_joint
    {U : Set ℂ} (hU : IsOpen U) {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b ell h : ℝ} (hab : a ≤ b) (hEll : 0 < ell) (hEllh : ell ≤ h)
    {F : ℂ → ℂ → ℂ}
    (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ {v : ℂ | v.im ≠ 0})) :
    DifferentiableOn ℂ (fun z =>
      (∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*F z ((x:ℂ)+(y:ℂ)*Complex.I))+
      (∫ y in (-h)..(-ell), ∫ x in a..b, helfferDbarTwice f χ x y*F z ((x:ℂ)+(y:ℂ)*Complex.I))) U := by
  let V : Set ℂ := {v | v.im ≠ 0}
  have hV : IsOpen V := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hup : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], (x:ℂ)+(y:ℂ)*Complex.I ∈ V := by
    intro x _ y hy
    rw [uIcc_of_le hEllh] at hy
    simpa [V,Complex.mul_im] using (hEll.trans_le hy.1).ne'
  have hd : -h ≤ -ell := neg_le_neg hEllh
  have hlo : ∀ x ∈ [[a,b]], ∀ y ∈ [[-h,-ell]], (x:ℂ)+(y:ℂ)*Complex.I ∈ V := by
    intro x _ y hy
    rw [uIcc_of_le hd] at hy
    simpa [V,Complex.mul_im] using (hy.2.trans_lt (neg_lt_zero.mpr hEll)).ne
  exact (differentiableOn_integral_interval_helfferDbarTwice_mul_of_joint hU hV hf hχ hab hEllh hup hF).add
    (differentiableOn_integral_interval_helfferDbarTwice_mul_of_joint hU hV hf hχ hab hd hlo hF)

end LevyProbe
