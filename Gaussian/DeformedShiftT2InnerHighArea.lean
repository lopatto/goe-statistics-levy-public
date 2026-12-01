module

public import Gaussian.ShiftHighHorizontalArea
public import Gaussian.ShiftVeryHighVerticalCutoff

/-! The outgoing high-height inner area separates into horizontal
integration by parts and the derivative of the distant altitude cutoff. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Function
open scoped Interval Topology

namespace LevyProbe

set_option maxHeartbeats 550000 in
theorem exists_norm_integral_deformedShiftT2_inner_high_le :
    ∃ D > (0:ℝ), ∀ {f : ℝ → ℝ}, ContDiff ℝ 2 f → Integrable f → Integrable (deriv f) →
      ∀ {a b h R B C K : ℝ}, a ≤ b → 0 < h → h < R → 0 ≤ B → 0 ≤ C → 0 ≤ K →
      deriv f a=0 → deriv f b=0 → (∀ x ∉ Icc a b, deriv (deriv f) x=0) →
      (∫ x, |f x|) ≤ B*R → (∫ x, |deriv f x|) ≤ B →
      ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F {z | z.im ≠ 0} →
      (∀ x y : ℝ, R ≤ |y| → ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C*|y|^(-(3/2:ℝ))) →
      (∀ x y : ℝ, h ≤ |y| → ‖deriv F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ K/y^2) →
      let χ := scaledShiftCutoff R
      let S : Set (ℝ × ℝ) := {p | h ≤ |p.2|}
      let G := fun p : ℝ × ℝ =>
        helfferDbarTwice f χ p.1 p.2*F ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
      IntegrableOn G S →
      ‖∫ p in S, G p‖ ≤ 2*B*K*Real.log (2*R/h)+D*B*C*R^(-(1/2:ℝ)) := by
  obtain ⟨D,hD,hVert⟩ := exists_norm_integral_helfferDbarTwiceVertical_scaledCutoff_le
  refine ⟨D,hD,?_⟩
  intro f hf hfI hDfI a b h R B C K hab hh hhR hB hC hK ha hb hSupp hLf hLd F hF hVal hDer χ S G hGI
  classical
  let Z : Set ℂ := {z | z.im ≠ 0}
  let F₀ := Z.piecewise F (fun _ => 0)
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let U := shiftHighHorizontalIntegrand f χ F
  let V (p : ℝ × ℝ) := helfferDbarTwiceVertical f χ p.1 p.2*F₀ (z p)
  have hR : 0 < R := hh.trans hhR
  have hZ : MeasurableSet Z := (isOpen_ne_fun Complex.continuous_im continuous_const).measurableSet
  have hF₀ : Measurable F₀ := hF.continuousOn.measurable_piecewise continuous_const.continuousOn hZ
  have hIm (p : ℝ × ℝ) : (z p).im = p.2 := by simp [z,Complex.mul_im]
  have hEq (p : ℝ × ℝ) (hp : p.2 ≠ 0) : F₀ (z p) = F (z p) :=
    piecewise_eq_of_mem _ _ _ (by change (z p).im ≠ 0; rwa [hIm])
  have hS : MeasurableSet S := (isClosed_le continuous_const (continuous_abs.comp continuous_snd)).measurableSet
  have hN (p : ℝ × ℝ) (hp : p ∈ S) : p.2 ≠ 0 := abs_pos.mp (hh.trans_le hp)
  have hVF : ∀ x y : ℝ, R ≤ |y| → ‖F₀ ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C*|y|^(-(3/2:ℝ)) := by
    intro x y hp
    rw [hEq (x,y) (abs_pos.mp (hR.trans_le hp))]
    exact hVal x y hp
  obtain ⟨hVI,hVNorm⟩ := hVert hR (by norm_num : (1:ℝ) ≤ 3/2) hB hC
    (hf.of_le (by norm_num)) hfI hDfI hLf hLd F₀ hF₀ hVF
  have hVI' : Integrable V := hVI
  have hEqG (p : ℝ × ℝ) (hp : p ∈ S) : G p = U p+V p := by
    have hEq' := hEq p (hN p hp)
    change helfferDbarTwice f χ p.1 p.2*F (z p) = _
    rw [helfferDbarTwice_eq_horizontal_add_vertical,add_mul]
    unfold U shiftHighHorizontalIntegrand V
    rw [hEq']
  have hUI : IntegrableOn U S := by
    apply (hGI.sub hVI'.integrableOn).congr
    filter_upwards [ae_restrict_mem hS] with p hp
    change G p-V p=U p
    rw [hEqG p hp,add_sub_cancel_right]
  have hVInt : (∫ p in S, V p) = ∫ p, V p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have hY : |p.2| < R := (lt_of_not_ge hp).trans hhR
    have hZero : deriv χ p.2=0 := (eventuallyEq_one_scaledShiftCutoff hR hY).deriv_eq.trans (deriv_const _ _)
    simp [V,helfferDbarTwiceVertical,hZero]
  have hURes : (∫ p in S, U p) = ∫ p in Icc a b ×ˢ {y : ℝ | h ≤ |y|}, U p := by
    have hSub : Icc a b ×ˢ {y : ℝ | h ≤ |y|} ⊆ S := fun p hp => hp.2
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hSub
    intro p hp
    have hX : p.1 ∉ Icc a b := fun hx => hp.2 ⟨hx,hp.1⟩
    simp [U,shiftHighHorizontalIntegrand,hSupp p.1 hX]
  have hL : (∫ x in a..b, |deriv f x|) ≤ B := by
    rw [intervalIntegral.integral_of_le hab]
    exact (setIntegral_le_integral hDfI.abs (ae_of_all _ fun _ => abs_nonneg _)).trans hLd
  have hUUp := norm_integral_shiftHighHorizontal_high_area_le hf (contDiff_scaledShiftCutoff R).continuous
    hab hh (by linarith only [hhR,hR])
    (fun y => by rw [abs_of_nonneg (scaledShiftCutoff_mem_Icc R y).1]; exact (scaledShiftCutoff_mem_Icc R y).2)
    (fun y hy => scaledShiftCutoff_eq_zero hR hy) ha hb hK hL hF (fun x _ y hy => hDer x y hy)
  have hUUp' : ‖∫ p in S, U p‖ ≤ 2*B*K*Real.log (2*R/h) := hURes ▸ hUUp
  have hVUp : ‖∫ p in S, V p‖ ≤ D*B*C*R^(-(1/2:ℝ)) := by
    rw [hVInt]
    simpa only [show (1:ℝ)-3/2=-(1/2:ℝ) by norm_num] using hVNorm
  have hInt : (∫ p in S, G p) = (∫ p in S, U p)+(∫ p in S,V p) :=
    (setIntegral_congr_fun hS hEqG).trans (integral_add hUI hVI'.integrableOn)
  rw [hInt]
  exact (norm_add_le _ _).trans (add_le_add hUUp' hVUp)

end LevyProbe
