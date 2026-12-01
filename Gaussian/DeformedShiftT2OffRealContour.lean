module

public import Gaussian.DeformedShiftT2OffRealHolomorphic
public import Gaussian.DeformedShiftT2OuterPairedContour

/-! A uniform inner site envelope, the expected Ward sum, and outer
holomorphy yield the exact signed height integral without a small-height loss. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace LevyProbe

theorem norm_deformedShiftT2OffRealSolved_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) (t : ℝ) (f : ℝ → ℝ) (s : ℝ)
    (A : ℝ × ℝ → ℂ) (D : Set (ℝ × ℝ)) (z : ℂ)
    {E L C c₀ : ℝ} (hE : 0 ≤ E) (hL : 0 < L) (hC : 0 ≤ C) (hc₀ : 0 < c₀)
    (hStab : c₀ ≤ ‖1-deformedShiftExpectedSchurResponse u t z‖)
    (hWard : (∑ i : Fin n, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2)/(n:ℝ) ≤ C/L)
    (hSite : ∀ i : Fin n, ‖deformedShiftT2OffRealSite u t f i s A D z‖ ≤ E) :
    ‖deformedShiftT2OffRealSolved u t f s A D z‖ ≤ (n:ℝ)*C*E/(c₀*L) := by
  let N := (n:ℝ)
  let Q := 1-deformedShiftExpectedSchurResponse u t z
  let P (i : Fin n) := deformedShiftT2OffRealSite u t f i s A D z
  let H (i : Fin n) := deformedShiftMeanSchurDenominator u i t z
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hQ : 0 < ‖Q‖ := hc₀.trans_le hStab
  have hW : (∑ i, ‖(H i)⁻¹‖^2) ≤ (C/L)*N := (div_le_iff₀ hN).mp hWard
  change ‖(∑ i, P i/(H i)^2)/Q‖ ≤ _
  rw [norm_div]
  calc
    _ ≤ (∑ i, ‖P i/(H i)^2‖)/‖Q‖ :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hQ.le
    _ ≤ (∑ i, E*‖(H i)⁻¹‖^2)/‖Q‖ := by
      apply div_le_div_of_nonneg_right _ hQ.le
      apply Finset.sum_le_sum
      intro i _
      rw [div_eq_mul_inv,norm_mul,← inv_pow,norm_pow]
      exact mul_le_mul_of_nonneg_right (hSite i) (sq_nonneg _)
    _ = (E*(∑ i, ‖(H i)⁻¹‖^2))/‖Q‖ := by rw [Finset.mul_sum]
    _ ≤ (E*((C/L)*N))/c₀ :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hW hE) hc₀ hStab
    _ = _ := by unfold N; ring

set_option maxHeartbeats 650000 in
theorem norm_integral_deformedShiftT2OffRealSolved_paired_contour_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hEven : Function.Even χ) (s : ℝ) {A : ℝ × ℝ → ℂ} (hAd : Measurable A)
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hNonreal : ∀ p ∈ D, p.2 ≠ 0) (hE : IntegrableOn (fun p => 2*‖A p‖/|p.2|) D)
    {ell h a b A₀ B c₀ C M : ℝ}
    (hab : a ≤ b) (hEll : 0 < ell) (hEllT : ell ≤ t) (hTh : t ≤ h)
    (hA : 0 < A₀) (hB : 0 ≤ B) (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : deriv f a=0) (hb : deriv f b=0)
    (hFlat : ∀ y ∈ [[ell,h]], χ y=1) (hFlat' : ∀ y ∈ [[ell,h]], deriv χ y=0)
    (hL : (∫ x in a..b, |deriv f x|) ≤ B)
    (hStab : ∀ z : ℂ, z.re ∈ [[a,b]] → |z.im| ∈ [[ell,h]] →
      c₀ ≤ ‖1-deformedShiftExpectedSchurResponse u t z‖)
    (hWard : ∀ z : ℂ, z.re ∈ [[a,b]] → |z.im| ∈ [[ell,h]] →
      (∑ i : Fin n, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2)/(n:ℝ) ≤
        C/(|z.im| + t/(2*A₀)))
    (hSite : ∀ z : ℂ, z.re ∈ [[a,b]] → |z.im| ∈ [[ell,h]] → ∀ i : Fin n,
      ‖deformedShiftT2OffRealSite u t f i s A D z‖ ≤
        M*(t/Real.sqrt ((n:ℝ)*|z.im|)+Real.sqrt (t/(n:ℝ)))) :
    let F := deformedShiftT2OffRealSolved u t f s A D
    let z (x y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    ‖(∫ y in ell..h, ∫ x in a..b, helfferDbarTwice f χ x y*F (z x y))+
      (∫ y in (-h)..(-ell), ∫ x in a..b, helfferDbarTwice f χ x y*F (z x y))‖ ≤
      (2*C*M/c₀)*B*Real.sqrt ((n:ℝ)*t)*(10*A₀+4+Real.log (h/t)) := by
  intro F z
  let S := {w : ℂ | w.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t w ≠ 0}
  let N := (n:ℝ)
  let K := N*C*M/c₀
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hK : 0 ≤ K := by unfold K; positivity
  have hS : IsOpen S := isOpen_deformedShiftSchurStability_nonzero u hu ht.le
  have hY (y : ℝ) (hy : y ∈ [[ell,h]]) : 0 < y := by
    rw [uIcc_of_le (hEllT.trans hTh)] at hy
    exact hEll.trans_le hy.1
  have hX (x y : ℝ) : (z x y).re=x := by simp [z,Complex.mul_re]
  have hIm (x y : ℝ) : (z x y).im=y := by simp [z,Complex.mul_im]
  have hF := differentiableOn_deformedShiftT2OffRealSolved u hu ht.le hf.continuous.measurable s
    hAd hD hNonreal hE
  have hBoth (w : ℂ) (hx : w.re ∈ [[a,b]]) (hy : |w.im| ∈ [[ell,h]]) :
      w ∈ S ∧ ‖F w‖ ≤ K*deformedShiftT2OuterHeightEnvelope N t A₀ |w.im| := by
    have hw := hY _ hy
    have hSt := hStab w hx hy
    refine ⟨⟨abs_pos.mp hw,norm_pos_iff.mp (hc₀.trans_le hSt)⟩,?_⟩
    have h := norm_deformedShiftT2OffRealSolved_le hn u t f s A D w
      (by positivity) (by positivity : 0 < |w.im| + t/(2*A₀)) hC hc₀ hSt
      (hWard w hx hy) (hSite w hx hy)
    refine h.trans_eq ?_
    unfold K deformedShiftT2OuterHeightEnvelope N
    rw [div_mul_eq_div_div]
    ring
  have hPos (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[ell,h]]) :
      z x y ∈ S ∧ ‖F (z x y)‖ ≤ K*deformedShiftT2OuterHeightEnvelope N t A₀ y := by
    have hEq : |(z x y).im|=y := by rw [hIm,abs_of_pos (hY y hy)]
    simpa only [hEq] using hBoth (z x y) (by rwa [hX]) (by rwa [hEq])
  have hNeg (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[ell,h]]) :
      z x (-y) ∈ S ∧ ‖F (z x (-y))‖ ≤ K*deformedShiftT2OuterHeightEnvelope N t A₀ y := by
    have hEq : |(z x (-y)).im|=y := by rw [hIm,abs_neg,abs_of_pos (hY y hy)]
    simpa only [hEq] using hBoth (z x (-y)) (by rwa [hX]) (by rwa [hEq])
  have hUpper := norm_integral_deformedShiftT2_outer_positive_contour_le (F:=F) hf hχ hab hEll hEllT hTh
    hN ht hA hK hB ha hb hFlat hFlat' hL hS (fun x hx y hy => (hPos x hx y hy).1) hF
    (fun x hx y hy => (hPos x hx y hy).2)
  have hLower := norm_integral_deformedShiftT2_outer_negative_contour_le (F:=F) hf hχ hEven hab hEll hEllT hTh
    hN ht hA hK hB ha hb hFlat hFlat' hL hS (fun x hx y hy => (hNeg x hx y hy).1) hF
    (fun x hx y hy => (hNeg x hx y hy).2)
  refine (norm_add_le _ _).trans ((add_le_add hUpper hLower).trans_eq ?_)
  have hRoot : N*Real.sqrt (t/N)=Real.sqrt (N*t) := by
    rw [Real.sqrt_div ht.le,Real.sqrt_mul hN.le]
    field_simp [(Real.sqrt_pos.mpr hN).ne']
    exact (Real.sq_sqrt hN.le).symm
  calc
    _ = (2*C*M/c₀)*B*(N*Real.sqrt (t/N))*(10*A₀+4+Real.log (h/t)) := by unfold K; ring
    _ = _ := by rw [hRoot]

end LevyProbe
