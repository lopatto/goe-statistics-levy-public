module

public import Gaussian.DeformedShiftT2NearAxisPaired
public import Gaussian.DeformedShiftT2CentralRectangle

/-! The original near-axis integrated covariance estimate is stated
on the same central area as the retained outgoing estimate. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped Interval

namespace LevyProbe

theorem norm_integral_deformedShiftT2NearAxisSolved_central_area_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hEven : Function.Even χ) (hD : Integrable (deriv (deriv f))) (s : ℝ)
    {ε h q A B c₀ C M : ℝ}
    (hq : 0 ≤ q) (hε : 0 < ε) (hεt : ε ≤ t) (hTh : t ≤ h)
    (hA : 0 < A) (hB : 0 ≤ B) (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : deriv f (-q)=0) (hb : deriv f q=0)
    (hFlatNear : ∀ y, |y| ≤ ε → χ y=1 ∧ deriv χ y=0)
    (hFlat : ∀ y ∈ Icc ε h, χ y=1) (hFlat' : ∀ y ∈ Icc ε h, deriv χ y=0)
    (hL : (∫ x in (-q)..q, |deriv f x|) ≤ B)
    (hStab : ∀ z : ℂ, z.re ∈ Icc (-q) q → |z.im| ∈ Icc ε h →
      c₀ ≤ ‖1-deformedShiftExpectedSchurResponse u t z‖)
    (hWard : ∀ z : ℂ, z.re ∈ Icc (-q) q → |z.im| ∈ Icc ε h →
      (∑ i : Fin n, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2)/(n:ℝ) ≤
        C/(|z.im| + t/(2*A)))
    (hMoment : ∀ z : ℂ, z.re ∈ Icc (-q) q → |z.im| ∈ Icc ε h → ∀ i : Fin n,
      (∫ w, ‖deformedShiftSchurDenominator w i z.re z.im-
        deformedShiftMeanSchurDenominator u i t z‖ ∂gaussianFrom u t) ≤
          M*(t/Real.sqrt ((n:ℝ)*|z.im|)+Real.sqrt (t/(n:ℝ)))) :
    let F := deformedShiftT2NearAxisSolved u t f χ ε s
    let S := deformedShiftVarianceContourCentralRegion q ε h
    ‖∫ p in S, helfferDbarTwice f χ p.1 p.2*F ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖ ≤
      (16*C*M/c₀)*B*ε*(∫ x, |deriv (deriv f) x|)*Real.sqrt ((n:ℝ)*t)*
        (10*A+4+Real.log (h/t)) := by
  intro F S
  let Z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hZ : Continuous Z := by unfold Z; fun_prop
  have hT := continuous_uncurry_helfferDbarTwice hf hχ
  have hMeas : Measurable (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp hf).2.2.continuous_deriv_one.measurable
  have hFD := differentiableOn_deformedShiftT2NearAxisSolved u hu ht.le hf.continuous.measurable
    hMeas hD hε.le hFlatNear s
  have hCon : ContinuousOn (fun p => helfferDbarTwice f χ p.1 p.2*F (Z p)) S :=
    hT.continuousOn.mul (hFD.continuousOn.comp hZ.continuousOn (fun p hp => by
      have hx : p.1 ∈ Icc (-q) q := hp.1
      have hy : |p.2| ∈ Icc ε h := hp.2
      have hzR : (Z p).re=p.1 := by simp [Z,Complex.mul_re]
      have hzI : (Z p).im=p.2 := by simp [Z,Complex.mul_im]
      exact ⟨by rw [hzI]; exact abs_pos.mp (hε.trans_le hy.1),
        norm_pos_iff.mp (hc₀.trans_le (hStab (Z p) (by rwa [hzR]) (by rwa [hzI])))⟩))
  have hεh := hεt.trans hTh
  have hq' : -q ≤ q := by linarith only [hq]
  have hX {z : ℂ} (hz : z.re ∈ [[-q,q]]) : z.re ∈ Icc (-q) q := by rwa [uIcc_of_le hq'] at hz
  have hY {y : ℝ} (hy : y ∈ [[ε,h]]) : y ∈ Icc ε h := by rwa [uIcc_of_le hεh] at hy
  rw [integral_deformedShiftVarianceContourCentralRegion_eq_paired_interval hq hε hεh hCon]
  exact norm_integral_deformedShiftT2NearAxisSolved_paired_contour_le hn u hu ht hf hχ hEven hD s
    hq' hε hεt hTh hA hB hc₀ hC hM ha hb hFlatNear (fun y hy => hFlat y (hY hy))
    (fun y hy => hFlat' y (hY hy)) hL
    (fun z hz hy => hStab z (hX hz) (hY hy)) (fun z hz hy => hWard z (hX hz) (hY hy))
    (fun z hz hy i => hMoment z (hX hz) (hY hy) i)

end LevyProbe
