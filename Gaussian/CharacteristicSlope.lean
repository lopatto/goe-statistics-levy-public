module

public import Gaussian.ClosedCharacteristic

/-! Quantitative stability of the finite Gaussian characteristic. -/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace LevyProbe

/-- The linear coefficient of the finite-diagonal scalar residual. -/
def characteristicSlope {J : Type*} [Fintype J] (d : J → ℝ) (s : ℝ) (w : ℂ) : ℂ :=
  1 - ((s/(Fintype.card J : ℝ) : ℝ) : ℂ) * ∑ j, (inversePole d w j)^2

private theorem normSq_realPole (d : ℝ) (w : ℂ) :
    Complex.normSq ((d : ℂ)-w) = (d-w.re)^2+w.im^2 := by
  rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

private theorem inversePole_im_eq {J : Type*} [Fintype J] (d : J → ℝ) (w : ℂ) (j : J) :
    (inversePole d w j).im = w.im*Complex.normSq (inversePole d w j) := by
  simp only [inversePole,Complex.inv_im,Complex.sub_im,Complex.ofReal_im,zero_sub,neg_neg,
    Complex.normSq_inv,div_eq_mul_inv]

/-- The favorable real part is an exact sum of positive quartic pole terms
and the linear mass defect. -/
theorem re_characteristicSlope_eq {J : Type*} [Fintype J] (d : J → ℝ) (s : ℝ) (w : ℂ) :
    (characteristicSlope d s w).re =
      1-characteristicMass d s w +
        (2*s*w.im^2/(Fintype.card J : ℝ))*∑ j, (Complex.normSq (inversePole d w j))^2 := by
  have hTerm (j : J) : ((inversePole d w j)^2).re = Complex.normSq (inversePole d w j) -
      2*w.im^2*(Complex.normSq (inversePole d w j))^2 := by
    calc
      _ = Complex.normSq (inversePole d w j) - 2*((inversePole d w j).im)^2 := by
        rw [pow_two,Complex.mul_re,Complex.normSq_apply]
        ring
      _ = _ := by rw [inversePole_im_eq]; ring
  rw [characteristicSlope,Complex.sub_re,Complex.one_re,Complex.re_ofReal_mul,Complex.re_sum]
  simp_rw [hTerm]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold characteristicMass
  ring

private theorem stieltjesVector_im_eq_poisson {J : Type*} [Fintype J] (d : J → ℝ) (w : ℂ) :
    (stieltjesVector d w).im = (∑ j, w.im/((d j-w.re)^2+w.im^2))/(Fintype.card J : ℝ) := by
  simp only [stieltjesVector_im,normSq_realPole,div_eq_inv_mul]

private theorem poisson_far_le {u v L : ℝ} (hv : 0 < v) (hL : 0 < L) (hu : L*v ≤ |u|) :
    v/(u^2+v^2) ≤ (2/L)*(L*v/(u^2+(L*v)^2)) := by
  have h1 : 0 < u^2+v^2 := by positivity
  have h2 : 0 < u^2+(L*v)^2 := by positivity
  have huSq : (L*v)^2 ≤ u^2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (mul_nonneg hL.le hv.le) hu _
  rw [show (2/L)*(L*v/(u^2+(L*v)^2)) = 2*v/(u^2+(L*v)^2) by field_simp [hL.ne']]
  apply (div_le_div_iff₀ h1 h2).mpr
  have h := mul_le_mul_of_nonneg_left huSq hv.le
  nlinarith only [h,mul_nonneg hv.le (sq_nonneg v)]

private theorem poisson_near_le_fourth {u v L : ℝ} (hv : 0 < v) (hu : |u| ≤ L*v) :
    v/(u^2+v^2) ≤ (1+L^2)*v^3*(u^2+v^2)⁻¹^2 := by
  have hD : 0 < u^2+v^2 := by positivity
  have hN : u^2 ≤ (L*v)^2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  have h : u^2+v^2 ≤ (1+L^2)*v^2 := by nlinarith only [hN]
  rw [inv_pow,← div_eq_mul_inv]
  apply (div_le_div_iff₀ hD (pow_pos hD _)).mpr
  have hh := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ v*(u^2+v^2))
  linarith only [show v*(u^2+v^2)^2 ≤ ((1+L^2)*v^3)*(u^2+v^2) from by
    calc
      _ = (u^2+v^2)*(v*(u^2+v^2)) := by ring
      _ ≤ ((1+L^2)*v^2)*(v*(u^2+v^2)) := hh
      _ = _ := by ring]

/-- A positive Poisson trace and a larger-height upper trace imply a lower
quartic mass. The scale comparison is uniform in the finite empirical measure. -/
theorem characteristicPoleFourth_lower {J : Type*} [Fintype J] [Nonempty J]
    (d : J → ℝ) {w : ℂ} (hw : 0 < w.im) {c K L : ℝ} (hL : 0 < L)
    (hLow : c ≤ (stieltjesVector d w).im)
    (hHigh : (stieltjesVector d ((w.re : ℂ)+(L*w.im : ℝ)*Complex.I)).im ≤ K)
    (hTail : 2*K/L ≤ c/2) :
    c/2 ≤ (1+L^2)*w.im^3/(Fintype.card J : ℝ)*
      ∑ j, (Complex.normSq (inversePole d w j))^2 := by
  classical
  let N := (Fintype.card J : ℝ)
  let v := w.im
  let u (j : J) := d j-w.re
  let P (j : J) := v/((u j)^2+v^2)
  let Q (j : J) := L*v/((u j)^2+(L*v)^2)
  let H (j : J) := ((u j)^2+v^2)⁻¹^2
  let near (j : J) : Prop := |u j| ≤ L*v
  let S := Finset.univ.filter near
  let T := Finset.univ.filter (fun j => ¬ near j)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hLow' : c*N ≤ ∑ j, P j := by
    rw [stieltjesVector_im_eq_poisson] at hLow
    exact (le_div_iff₀ hN).mp hLow
  have hHigh' : (∑ j, Q j) ≤ K*N := by
    rw [stieltjesVector_im_eq_poisson] at hHigh
    have hρ : ((w.re : ℂ)+(L*w.im : ℝ)*Complex.I).re = w.re := by simp [Complex.mul_re]
    have hι : ((w.re : ℂ)+(L*w.im : ℝ)*Complex.I).im = L*w.im := by simp [Complex.mul_im]
    rw [hρ,hι] at hHigh
    exact (div_le_iff₀ hN).mp hHigh
  have hSplit : (∑ j, P j) = (∑ j ∈ S, P j)+(∑ j ∈ T, P j) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ near P).symm
  have hFar : (∑ j ∈ T, P j) ≤ (c/2)*N := by
    calc
      _ ≤ ∑ j ∈ T, (2/L)*Q j := Finset.sum_le_sum fun j hj => by
        have h := (Finset.mem_filter.mp hj).2
        exact poisson_far_le hw hL (le_of_lt (not_le.mp h))
      _ = (2/L)*∑ j ∈ T, Q j := by rw [Finset.mul_sum]
      _ ≤ (2/L)*∑ j, Q j := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
      _ ≤ (2/L)*(K*N) := mul_le_mul_of_nonneg_left hHigh' (by positivity)
      _ ≤ _ := by
        calc
          _ = (2*K/L)*N := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hTail hN.le
  have hNear : (c/2)*N ≤ ∑ j ∈ S, P j := by
    rw [hSplit] at hLow'
    linarith only [hLow',hFar]
  have hFourth :
      (c/2)*N ≤ (1+L^2)*v^3*∑ j, H j := by
    refine hNear.trans ?_
    calc
      _ ≤ ∑ j ∈ S, (1+L^2)*v^3*H j := Finset.sum_le_sum fun j hj =>
        poisson_near_le_fourth hw (Finset.mem_filter.mp hj).2
      _ = (1+L^2)*v^3*∑ j ∈ S, H j := by rw [Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _ => sq_nonneg _)
  have hID (j : J) : H j = (Complex.normSq (inversePole d w j))^2 := by
    unfold H u v inversePole
    rw [Complex.normSq_inv,normSq_realPole]
  simp_rw [hID] at hFourth
  calc
    _ ≤ ((1+L^2)*v^3*∑ j, (Complex.normSq (inversePole d w j))^2)/N :=
      (le_div_iff₀ hN).mpr hFourth
    _ = _ := by ring

/-- The real part of the finite characteristic slope stays uniformly positive
when the starting empirical transform is regular on the two height scales. -/
theorem re_characteristicSlope_pos_of_poisson_bounds {J : Type*} [Fintype J] [Nonempty J]
    (d : J → ℝ) {s : ℝ} (hs : 0 < s) {w z : ℂ} (hw : 0 < w.im) (hz : 0 ≤ z.im)
    (hChar : characteristic d s w = z) {c K L : ℝ} (hc : 0 < c) (hK : 0 < K) (hL : 0 < L)
    (hLow : c ≤ (stieltjesVector d w).im) (hUp : (stieltjesVector d w).im ≤ K)
    (hHigh : (stieltjesVector d ((w.re : ℂ)+(L*w.im : ℝ)*Complex.I)).im ≤ K)
    (hTail : 2*K/L ≤ c/2) :
    min 1 (c/(K*(1+L^2))) ≤ (characteristicSlope d s w).re := by
  let N := (Fintype.card J : ℝ)
  let a := c/(1+L^2)
  let b := min 1 (c/(K*(1+L^2)))
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hMass : 1-characteristicMass d s w = z.im/w.im := by
    apply (eq_div_iff hw.ne').2
    have h := characteristic_im d s w
    rw [hChar] at h
    linarith only [h]
  have hv : w.im ≤ z.im+s*K := by
    have h := congrArg Complex.im hChar
    rw [characteristic,Complex.sub_im,Complex.im_ofReal_mul] at h
    linarith only [h,mul_le_mul_of_nonneg_left hUp hs.le]
  have hFourth := characteristicPoleFourth_lower d hw hL hLow hHigh hTail
  have hQuarter : s*a/w.im ≤ (2*s*w.im^2/N)*∑ j, (Complex.normSq (inversePole d w j))^2 := by
    let B := ∑ j, (Complex.normSq (inversePole d w j))^2
    let k := 2*s/((1+L^2)*w.im)
    have hk : 0 ≤ k := by positivity
    have hDen : (1+L^2 : ℝ) ≠ 0 := by positivity
    calc
      _ = k*(c/2) := by unfold k a; field_simp [hw.ne',hDen]
      _ ≤ k*((1+L^2)*w.im^3/N*B) := mul_le_mul_of_nonneg_left hFourth hk
      _ = _ := by
        unfold k
        field_simp [hw.ne',hN.ne',hDen]
        ring
  have hb : 0 ≤ b := le_min zero_le_one (by positivity)
  have hb₁ : b ≤ 1 := min_le_left ..
  have hbK : b*K ≤ a := by
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (c/(K*(1+L^2)))) hK.le
    refine h.trans_eq ?_
    unfold a
    field_simp [hK.ne',show (1+L^2 : ℝ) ≠ 0 by positivity]
  have hScale : b*w.im ≤ z.im+s*a := by
    calc
      _ ≤ b*(z.im+s*K) := mul_le_mul_of_nonneg_left hv hb
      _ = b*z.im+s*(b*K) := by ring
      _ ≤ _ := add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb₁ hz)
        (mul_le_mul_of_nonneg_left hbK hs.le)
  rw [re_characteristicSlope_eq,hMass]
  change b ≤ z.im/w.im+(2*s*w.im^2/N)*∑ j, (Complex.normSq (inversePole d w j))^2
  calc
    _ ≤ (z.im+s*a)/w.im := (le_div_iff₀ hw).mpr hScale
    _ = z.im/w.im+s*a/w.im := add_div ..
    _ ≤ _ := add_le_add le_rfl hQuarter

end LevyProbe
