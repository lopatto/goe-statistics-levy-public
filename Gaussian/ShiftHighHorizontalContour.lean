module

public import Gaussian.ShiftHelfferHolomorphicStrip
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The high horizontal Helffer term gains a derivative on its holomorphic kernel. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

/-- The horizontal part of the high Helffer–Sjöstrand integrand. -/
def shiftHighHorizontalIntegrand (f χ : ℝ → ℝ) (F : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.I*(p.2:ℂ)*Complex.ofReal (deriv (deriv f) p.1)*(χ p.2:ℂ)*F ((p.1:ℂ)+(p.2:ℂ)*Complex.I)

private theorem norm_integral_shiftHighHorizontal_slice_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a b y B K : ℝ} (hab : a ≤ b) (hy : y ≠ 0)
    (ha : deriv f a = 0) (hb : deriv f b = 0) (hχ : |χ y| ≤ 1)
    (hK : 0 ≤ K) (hL : (∫ x in a..b, |deriv f x|) ≤ B)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0})
    (hPoint : ∀ x ∈ [[a,b]], ‖deriv F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ K/y^2) :
    ‖∫ x in a..b, shiftHighHorizontalIntegrand f χ F (x,y)‖ ≤ B*K*(|y|)⁻¹ := by
  let S : Set ℂ := {z | z.im ≠ 0}
  have hS : IsOpen S := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  let z (x : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I
  let G (x : ℝ) := F (z x)
  let G' (x : ℝ) := deriv F (z x)
  let p (x : ℝ) := Complex.ofReal (deriv f x)
  let p' (x : ℝ) := Complex.ofReal (deriv (deriv f) x)
  let c := Complex.I*(y:ℂ)*(χ y:ℂ)
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2
  have hPC : Continuous p := Complex.continuous_ofReal.comp hf'.continuous
  have hPc : Continuous p' := Complex.continuous_ofReal.comp hf'.continuous_deriv_one
  have hz (x : ℝ) : z x ∈ S := by simpa [z,S,Complex.mul_im] using hy
  have hzC : Continuous z := Complex.continuous_ofReal.add continuous_const
  have hG'C : Continuous G' := (hF.analyticOnNhd hS).deriv.continuousOn.comp_continuous hzC hz
  have hD (x : ℝ) : HasDerivAt G (G' x) x := by
    have hX := ((hF (z x) (hz x)).differentiableAt (hS.mem_nhds (hz x))).hasDerivAt
    have hC : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
    have h := (hX.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
      (hC.add_const ((y:ℂ)*Complex.I))
    simpa only [G,G',z,Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,one_mul] using h
  have hP (x : ℝ) : HasDerivAt p (p' x) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((hf'.differentiable (by norm_num) x).hasDerivAt)
  have hIP := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=a) (b:=b)
    (u:=p) (v:=G) (fun x _ => hP x) (fun x _ => hD x)
    (hPc.intervalIntegrable a b) (hG'C.intervalIntegrable a b)
  rw [show p a = 0 by simp [p,ha],show p b = 0 by simp [p,hb],zero_mul,zero_mul,sub_self,zero_sub] at hIP
  have hEq : (∫ x in a..b, shiftHighHorizontalIntegrand f χ F (x,y)) =
      -(c*(∫ x in a..b,p x*G' x)) := by
    calc
      _ = ∫ x in a..b,c*(p' x*G x) := by
        apply intervalIntegral.integral_congr
        intro x _
        unfold shiftHighHorizontalIntegrand c p' G z
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,hIP,mul_neg,neg_neg]
  have hInt : ‖∫ x in a..b,p x*G' x‖ ≤ B*(K/y^2) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    have hDom : (∫ x in a..b, ‖p x*G' x‖) ≤ ∫ x in a..b, |deriv f x| * (K/y^2) :=
      intervalIntegral.integral_mono_on hab ((hPC.mul hG'C).norm.intervalIntegrable a b)
        ((hf'.continuous.abs.mul continuous_const).intervalIntegrable a b) fun x hx => by
          simp only [norm_mul,p,Complex.norm_real,Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hPoint x (by rwa [uIcc_of_le hab])) (abs_nonneg _)
    rw [intervalIntegral.integral_mul_const] at hDom
    exact hDom.trans (mul_le_mul_of_nonneg_right hL (by positivity))
  have hc : ‖c‖ ≤ |y| := by
    unfold c
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hχ
  rw [hEq,norm_neg,norm_mul]
  refine (mul_le_mul hc hInt (norm_nonneg _) (abs_nonneg _)).trans_eq ?_
  have hy₀ : |y| ≠ 0 := abs_ne_zero.mpr hy
  rw [← sq_abs y]
  field_simp [hy₀]

/-- On a high signed strip, horizontal integration by parts reduces the
height envelope to the integral of the reciprocal of the absolute height. -/
theorem norm_integral_shiftHighHorizontal_strip_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχc : Continuous χ)
    {a b u v B K : ℝ} (hab : a ≤ b) (huv : u ≤ v)
    (hNonreal : ∀ y ∈ [[u,v]], y ≠ 0) (hχ : ∀ y, |χ y| ≤ 1)
    (ha : deriv f a = 0) (hb : deriv f b = 0) (hK : 0 ≤ K)
    (hL : (∫ x in a..b, |deriv f x|) ≤ B)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0})
    (hPoint : ∀ x ∈ [[a,b]], ∀ y ∈ [[u,v]], ‖deriv F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ K/y^2) :
    ‖∫ y in u..v, ∫ x in a..b, shiftHighHorizontalIntegrand f χ F (x,y)‖ ≤
      B*K*(∫ y in u..v,(|y|)⁻¹) := by
  let z (p : ℝ × ℝ) : ℂ := (p.2:ℂ)+(p.1:ℂ)*Complex.I
  have hzC : Continuous z := (Complex.continuous_ofReal.comp continuous_snd).add
    ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2
  have hFC : ContinuousOn (F ∘ z) ([[u,v]] ×ˢ [[a,b]]) :=
    hF.continuousOn.comp hzC.continuousOn (fun p hp => by simpa [z,Complex.mul_im] using hNonreal p.1 hp.1)
  have hW : ContinuousOn (fun p : ℝ × ℝ => shiftHighHorizontalIntegrand f χ F (p.2,p.1))
      ([[u,v]] ×ˢ [[a,b]]) := by
    unfold shiftHighHorizontalIntegrand
    exact (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp (hf'.continuous_deriv_one.comp continuous_snd))).mul
      (Complex.continuous_ofReal.comp (hχc.comp continuous_fst))).continuousOn.mul hFC
  have hI := intervalIntegrable_integral_of_continuousOn_rectangle
    (F := fun y x => shiftHighHorizontalIntegrand f χ F (x,y)) hab hW
  have hInv : ContinuousOn (fun y : ℝ => (|y|)⁻¹) [[u,v]] :=
    continuous_abs.continuousOn.inv₀ (fun y hy => abs_ne_zero.mpr (hNonreal y hy))
  refine (intervalIntegral.norm_integral_le_integral_norm huv).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on huv hI.norm (hInv.const_mul (B*K)).intervalIntegrable (fun y hy => by
    have hy' : y ∈ [[u,v]] := by rw [uIcc_of_le huv]; exact hy
    exact norm_integral_shiftHighHorizontal_slice_le hf hab (hNonreal y hy') ha hb (hχ y) hK hL
      hF (fun x hx => hPoint x hx y hy'))

end LevyProbe
