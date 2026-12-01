module

public import Limiting.AngularParameterBounds
import Mathlib.Analysis.Calculus.MeanValue

/-! Hölder continuity of the weighted angular derivative in the complex coefficient. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

/-- The real affine path between two complex coefficients. -/
def angularCoefficientSegment (x y : ℂ) (t : ℝ) : ℂ :=
  x + (t : ℂ) * (y - x)

@[simp] theorem angularCoefficientSegment_zero (x y : ℂ) :
    angularCoefficientSegment x y 0 = x := by simp [angularCoefficientSegment]

@[simp] theorem angularCoefficientSegment_one (x y : ℂ) :
    angularCoefficientSegment x y 1 = y := by simp [angularCoefficientSegment]

theorem hasDerivAt_angularCoefficientSegment (x y : ℂ) (t : ℝ) :
    HasDerivAt (angularCoefficientSegment x y) (y - x) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).mul_const (y - x)).const_add x
  change HasDerivAt (fun a : ℝ => x + (a : ℂ) * (y - x)) (y - x) t
  simpa only [id_eq, Complex.ofReal_one, one_mul] using h

theorem le_re_angularCoefficientSegment {a : ℝ} {x y : ℂ} (hx : a ≤ x.re) (hy : a ≤ y.re)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : a ≤ (angularCoefficientSegment x y t).re := by
  unfold angularCoefficientSegment
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx), mul_nonneg ht.1 (sub_nonneg.mpr hy)]

private theorem norm_angularCoefficientSegment_lower (x y : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    max ‖x‖ ‖y‖ - ‖y - x‖ ≤ ‖angularCoefficientSegment x y t‖ := by
  let Z := angularCoefficientSegment x y t
  let d := ‖y - x‖
  have hx : ‖Z - x‖ = t * d := by
    unfold Z angularCoefficientSegment
    rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg ht.1]
  have hy : ‖Z - y‖ = (1 - t) * d := by
    have h : Z - y = -((1 - t : ℝ) : ℂ) * (y - x) := by
      unfold Z angularCoefficientSegment
      push_cast
      ring
    rw [h, norm_mul, norm_neg, Complex.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  have hDx : ‖Z - x‖ ≤ d := hx.trans_le (mul_le_of_le_one_left (norm_nonneg _) ht.2)
  have hDy : ‖Z - y‖ ≤ d := hy.trans_le (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1]))
  have hLeft : ‖x‖ ≤ ‖Z‖ + d := by
    calc
      _ = ‖Z + -(Z - x)‖ := by congr 1; ring
      _ ≤ ‖Z‖ + ‖-(Z - x)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_neg]; exact add_le_add_right hDx _
  have hRight : ‖y‖ ≤ ‖Z‖ + d := by
    calc
      _ = ‖Z + -(Z - y)‖ := by congr 1; ring
      _ ≤ ‖Z‖ + ‖-(Z - y)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_neg]; exact add_le_add_right hDy _
  exact sub_le_iff_le_add.mpr (max_le hLeft hRight)

private theorem rpow_div_eq_mul_rpow_neg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : ℝ) :
    (a / b) ^ e = a ^ e * b ^ (-e) := by
  rw [Real.div_rpow ha hb, Real.rpow_neg hb, div_eq_mul_inv]

/-- The exact weighted derivative is uniformly Hölder in the closed right half-plane, with
the larger coefficient modulus accounting for the homogeneous scaling. -/
theorem norm_angularWeightedPowerDerivative_sub_le {p s : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hsP : s < p)
    {x y : ℂ} (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ‖angularWeightedPowerDerivative p (1 - p + s) x a -
      angularWeightedPowerDerivative p (1 - p + s) y a‖ ≤
      8 * p * max ‖x‖ ‖y‖ ^ (p - s) * ‖x - y‖ ^ s := by
  let r := 1 - p + s
  let q := angularCenterWeight a
  let M := max ‖x‖ ‖y‖
  let d := ‖y - x‖
  let W (z : ℂ) := angularWeightedPowerDerivative p r z a
  have hr : 0 < r := by dsimp [r]; linarith
  have hrp : r + p - 1 = s := by dsimp [r]; ring
  have hrp₂ : r + p - 2 = s - 1 := by dsimp [r]; ring
  have hq : 0 ≤ q := abs_nonneg _
  have hq₁ : q ≤ 1 := angularCenterWeight_le_one ha
  rw [norm_sub_rev x y]
  change ‖W x - W y‖ ≤ 8 * p * M ^ (p - s) * d ^ s
  by_cases hd₀ : d = 0
  · have he : y = x := sub_eq_zero.mp (norm_eq_zero.mp hd₀)
    simp [he, hd₀, Real.zero_rpow hs.ne']
  have hd : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd₀)
  have hM : 0 < M := by
    by_contra! h
    have hX : x = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans h)
    have hY : y = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans h)
    exact hd₀ (by simp [d, hX, hY])
  have hW (z : ℂ) (hz : ‖z‖ ≤ M) : ‖W z‖ ≤ (2 * p * M ^ p) * q ^ s := by
    have h := norm_angularWeightedPowerDerivative_le hp hp₁ hr (by rwa [hrp]) z ha
    rw [hrp] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq _))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz hp.le) (by positivity)
  have hSize : ‖W x - W y‖ ≤ 4 * p * M ^ p * q ^ s := by
    have h := (norm_sub_le _ _).trans (add_le_add (hW x (le_max_left _ _)) (hW y (le_max_right _ _)))
    exact h.trans_eq (by ring)
  by_cases hLarge : M ≤ 2 * d
  · have hQ : q ^ s ≤ 1 := (Real.rpow_le_rpow hq hq₁ hs.le).trans_eq (Real.one_rpow _)
    have hTwo : (2 : ℝ) ^ s ≤ 2 := by
      calc
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = _ := Real.rpow_one _
    have hMpow := Real.rpow_le_rpow hM.le hLarge hs.le
    rw [Real.mul_rpow (by norm_num) hd.le] at hMpow
    have hS : M ^ s ≤ 2 * d ^ s :=
      hMpow.trans (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hd.le _))
    have hMsplit : M ^ p = M ^ (p - s) * M ^ s := by
      rw [← Real.rpow_add hM, sub_add_cancel]
    calc
      _ ≤ 4 * p * M ^ p * q ^ s := hSize
      _ ≤ 4 * p * M ^ p := mul_le_of_le_one_right (by positivity) hQ
      _ ≤ _ := by
        rw [hMsplit, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by ring)
  have hSmall : d < M / 2 := by linarith [lt_of_not_ge hLarge]
  by_cases hNear : q ≤ d / M
  · have hQ := Real.rpow_le_rpow hq hNear hs.le
    calc
      _ ≤ 4 * p * M ^ p * q ^ s := hSize
      _ ≤ 4 * p * M ^ p * (d / M) ^ s := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = 4 * p * M ^ (p - s) * d ^ s := by
        rw [rpow_div_eq_mul_rpow_neg hd.le hM.le]
        calc
          _ = 4 * p * (M ^ p * M ^ (-s)) * d ^ s := by ring
          _ = _ := by rw [← Real.rpow_add hM, ← sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show 4 * p ≤ 8 * p by linarith) (Real.rpow_nonneg hM.le _))
        (Real.rpow_nonneg hd.le _)
  have hFar : d / M < q := lt_of_not_ge hNear
  have hqPos : 0 < q := (div_pos hd hM).trans hFar
  let Z := angularCoefficientSegment x y
  let f (t : ℝ) := W (Z t)
  let V (t : ℝ) := angularWeightedParameterDerivative p r (Z t) a (y - x)
  have hBelow (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : M / 2 ≤ ‖Z t‖ := by
    have h := norm_angularCoefficientSegment_lower x y ht
    dsimp only [Z, M, d] at hSmall ⊢
    linarith
  have hNZ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Z t ≠ 0 :=
    norm_pos_iff.mp ((half_pos hM).trans_le (hBelow t ht))
  have hDiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (V t) t := by
    have hRe := le_re_angularCoefficientSegment hx hy ht
    have hPair := norm_angularPairing_normalizedAngularDirection_ge (Z t) hq₁
    have hA : angularPairing (Z t) (normalizedAngularDirection a) ≠ 0 :=
      norm_pos_iff.mp ((mul_pos (norm_pos_iff.mpr (hNZ t ht)) hqPos).trans_le hPair)
    have hSlit := slitPlane_of_re_nonneg_of_ne_zero
      (by simpa only [re_angularPairing_normalizedAngularDirection] using hRe) hA
    exact hasDerivAt_angularWeightedPowerDerivative_parameter (hasDerivAt_angularCoefficientSegment x y t) hSlit
  have hTwo : (2 : ℝ) ^ (-(p - 1)) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := Real.rpow_one _
  have hHalf : (M / 2) ^ (p - 1) ≤ 2 * M ^ (p - 1) := by
    rw [rpow_div_eq_mul_rpow_neg hM.le (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hTwo (Real.rpow_nonneg hM.le _)).trans_eq (mul_comm _ _)
  have hQpow : q ^ (s - 1) ≤ (d / M) ^ (s - 1) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hd hM) hFar.le (by linarith)
  have hBound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖V t‖ ≤ 8 * p * M ^ (p - s) * d ^ s := by
    have ht' := Ico_subset_Icc_self ht
    have h := norm_angularWeightedParameterDerivative_le_centerPower (r := r) hp hp₁ (hNZ t ht') (y - x) ha hqPos
    rw [hrp₂] at h
    refine h.trans ?_
    change 4 * p * d * ‖Z t‖ ^ (p - 1) * q ^ (s - 1) ≤ _
    have hPow := (Real.rpow_le_rpow_of_nonpos (half_pos hM) (hBelow t ht') (by linarith : p - 1 ≤ 0)).trans hHalf
    calc
      _ ≤ 4 * p * d * (2 * M ^ (p - 1)) * (d / M) ^ (s - 1) := by
        gcongr
      _ = _ := by
        rw [rpow_div_eq_mul_rpow_neg hd.le hM.le]
        have hD : d * d ^ (s - 1) = d ^ s := by
          calc
            _ = d ^ (1 : ℝ) * d ^ (s - 1) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hd]; congr 1; ring
        calc
          _ = 8 * p * (M ^ (p - 1) * M ^ (-(s - 1))) * (d * d ^ (s - 1)) := by ring
          _ = _ := by rw [hD, ← Real.rpow_add hM, show p - 1 + -(s - 1) = p - s by ring]
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hDiff t ht).hasDerivWithinAt) hBound
  simpa only [f, Z, angularCoefficientSegment_zero, angularCoefficientSegment_one, norm_sub_rev (W x)] using h

end LevyProbe
