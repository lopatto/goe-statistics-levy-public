module

public import Gaussian.CharacteristicSlope

/-! Finite scalar residual stability without differentiating through a random spectral law. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

private theorem nonzero_realPole_of_im_pos {w : ℂ} (hw : 0 < w.im) (d : ℝ) :
    (d : ℂ)-w ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [Complex.sub_im,Complex.ofReal_im,zero_sub,Complex.zero_im,neg_eq_zero] at him
  exact hw.ne' him

private theorem inversePole_quadratic_remainder {a ω : ℂ} (ha : a ≠ 0) (hw : a-ω ≠ 0) :
    (a-ω)⁻¹-a⁻¹-ω*(a⁻¹)^2 = ω^2*(a-ω)⁻¹*(a⁻¹)^2 := by
  field_simp [ha,hw]
  ring

private theorem norm_realPole_inv_le_inv_im {w : ℂ} (hw : 0 < w.im) (d : ℝ) :
    ‖((d : ℂ)-w)⁻¹‖ ≤ w.im⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hw ?_
  have h := Complex.abs_im_le_norm ((d : ℂ)-w)
  rwa [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hw] at h

/-- The empirical Stieltjes increment has an exact quadratic remainder,
uniform over perturbations less than half the physical height. -/
theorem norm_stieltjesVector_remainder_le {J : Type*} [Fintype J] [Nonempty J]
    (d : J → ℝ) {s : ℝ} (hs : 0 < s) {w ω : ℂ} (hw : 0 < w.im)
    (hClose : ‖ω‖ ≤ w.im/2) (hMass : characteristicMass d s w ≤ 1) :
    let K := (Fintype.card J : ℂ)⁻¹ * ∑ j, (inversePole d w j)^2
    ‖stieltjesVector d (w+ω)-stieltjesVector d w-ω*K‖ ≤
      2*‖ω‖^2/(s*w.im) := by
  intro K
  let N := (Fintype.card J : ℝ)
  let R (j : J) := inversePole d (w+ω) j - inversePole d w j - ω*(inversePole d w j)^2
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hnC : (Fintype.card J : ℂ) = (N : ℂ) := by unfold N; norm_cast
  have hShift : w.im/2 ≤ (w+ω).im := by
    rw [Complex.add_im]
    have h := (neg_le_abs ω.im).trans ((Complex.abs_im_le_norm ω).trans hClose)
    linarith only [h]
  have hwi : 0 < (w+ω).im := (half_pos hw).trans_le hShift
  have hPole (j : J) : ‖inversePole d (w+ω) j‖ ≤ 2/w.im := by
    have h := norm_realPole_inv_le_inv_im hwi (d j)
    refine h.trans ((inv_anti₀ (half_pos hw) hShift).trans_eq ?_)
    rw [inv_div]
  have hTerm (j : J) : ‖R j‖ ≤ (2*‖ω‖^2/w.im)*Complex.normSq (inversePole d w j) := by
    have h := inversePole_quadratic_remainder (ω := ω)
      (nonzero_realPole_of_im_pos hw (d j))
      (show ((d j : ℂ)-w)-ω ≠ 0 from by
        rw [sub_sub]; exact nonzero_realPole_of_im_pos hwi (d j))
    rw [show ((d j : ℂ)-w)-ω = (d j : ℂ)-(w+ω) by ring] at h
    have hEq : R j = ω^2*(inversePole d (w+ω) j)*(inversePole d w j)^2 := h
    rw [hEq,norm_mul,norm_mul,norm_pow,norm_pow,Complex.sq_norm (inversePole d w j)]
    have hScale := mul_le_mul_of_nonneg_left (hPole j) (sq_nonneg ‖ω‖)
    rw [show 2*‖ω‖^2/w.im = ‖ω‖^2*(2/w.im) by ring]
    exact mul_le_mul_of_nonneg_right hScale (Complex.normSq_nonneg _)
  have hR : stieltjesVector d (w+ω)-stieltjesVector d w-ω*K =
      (Fintype.card J : ℂ)⁻¹ * ∑ j, R j := by
    unfold stieltjesVector K R inversePole
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  rw [hR,norm_mul,norm_inv,hnC,Complex.norm_of_nonneg hN.le]
  calc
    _ ≤ N⁻¹*(∑ j, ‖R j‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN.le)
    _ ≤ N⁻¹*∑ j, (2*‖ω‖^2/w.im)*Complex.normSq (inversePole d w j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hTerm j) (inv_nonneg.mpr hN.le)
    _ = (2*‖ω‖^2/(s*w.im))*characteristicMass d s w := by
      unfold characteristicMass
      rw [← Finset.mul_sum]
      change _ = (2*‖ω‖^2/(s*w.im))*(s/N*∑ j, Complex.normSq (inversePole d w j))
      field_simp [hN.ne',hs.ne',hw.ne']
    _ ≤ _ := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hMass (by positivity)

/-- A real lower bound on the characteristic slope turns the scalar residual
into an error bound throughout a common neighborhood of the physical solution. -/
theorem norm_sub_le_stieltjesResidual_of_slope {J : Type*} [Fintype J] [Nonempty J]
    (d : J → ℝ) {s : ℝ} (hs : 0 < s) {z w m₀ m : ℂ}
    (hw : 0 < w.im) (hW : w = z+(s : ℂ)*m₀) (hFix : stieltjesVector d w = m₀)
    (hMass : characteristicMass d s w ≤ 1)
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hHeight : c*s ≤ w.im) (hSlope : b ≤ (characteristicSlope d s w).re)
    (hNear : ‖m-m₀‖ ≤ min (c/2) (b*c/4)) :
    ‖m-m₀‖ ≤ (2/b)*‖m-stieltjesVector d (z+(s : ℂ)*m)‖ := by
  let δ := m-m₀
  let ω := (s : ℂ)*δ
  let A := characteristicSlope d s w
  let K := (Fintype.card J : ℂ)⁻¹ * ∑ j, (inversePole d w j)^2
  let R := stieltjesVector d (w+ω)-stieltjesVector d w-ω*K
  let B := m-stieltjesVector d (z+(s : ℂ)*m)
  have hω : ‖ω‖ = s*‖δ‖ := by unfold ω; rw [norm_mul,Complex.norm_of_nonneg hs.le]
  have hNear₁ : ‖δ‖ ≤ c/2 := hNear.trans (min_le_left _ _)
  have hNear₂ : ‖δ‖ ≤ b*c/4 := hNear.trans (min_le_right _ _)
  have hClose : ‖ω‖ ≤ w.im/2 := by
    rw [hω]
    have h := mul_le_mul_of_nonneg_left hNear₁ hs.le
    nlinarith only [h,hHeight]
  have hR : ‖R‖ ≤ (b/2)*‖δ‖ := by
    refine (norm_stieltjesVector_remainder_le d hs hw hClose hMass).trans ?_
    rw [hω]
    calc
      _ = (2*‖δ‖^2)*(s/w.im) := by field_simp [hs.ne',hw.ne']
      _ ≤ (2*‖δ‖^2)*c⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← one_div,div_le_div_iff₀ hw hc]
        simpa only [one_mul,mul_one,mul_comm] using hHeight
      _ = (2/c)*(‖δ‖*‖δ‖) := by ring
      _ ≤ (2/c)*((b*c/4)*‖δ‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNear₂ (norm_nonneg _)) (by positivity)
      _ = _ := by field_simp [hc.ne']; ring
  have hAK : A = 1-(s : ℂ)*K := by
    unfold A characteristicSlope K
    rw [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv]
    ring
  have hEq : A*δ = B+R := by
    rw [hAK]
    unfold B R
    rw [show w+ω = z+(s : ℂ)*m from by rw [hW]; unfold ω δ; ring, hFix]
    unfold ω δ
    ring
  have hNorm : b*‖δ‖ ≤ ‖A*δ‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hSlope.trans (Complex.re_le_norm _)) (norm_nonneg _)
  have hLinear : b*‖δ‖ ≤ ‖B‖+(b/2)*‖δ‖ := by
    rw [hEq] at hNorm
    exact hNorm.trans ((norm_add_le _ _).trans (add_le_add le_rfl hR))
  change ‖δ‖ ≤ (2/b)*‖B‖
  rw [show (2/b)*‖B‖ = ‖B‖/(b/2) by ring]
  apply (le_div_iff₀ (half_pos hb)).mpr
  linarith only [hLinear]

end LevyProbe
