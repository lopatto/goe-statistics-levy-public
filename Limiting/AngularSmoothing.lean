module

public import Limiting.AngularProfileRegularity
import Mathlib.Analysis.Calculus.MeanValue

/-! Quantitative smoothing of the angular test on a shifted right-half-plane disk. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

private theorem norm_angularCoefficientSegment_le_two {x y : ℂ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖angularCoefficientSegment x y t‖ ≤ 2 := by
  have h : angularCoefficientSegment x y t = ((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y := by
    unfold angularCoefficientSegment
    push_cast
    ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht.2), Complex.norm_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)).trans_eq (by ring)

private theorem re_le_norm_normalized_pair {ε : ℝ} {z : ℂ} {x : ℝ} (hε : ε ≤ z.re) :
    ε ≤ ‖angularPairing z (normalizedAngularDirection x)‖ :=
  hε.trans ((re_angularPairing_normalizedAngularDirection z x).ge.trans (Complex.re_le_norm _))

/-- The mixed weighted derivative is bounded uniformly after a positive real shift. -/
theorem norm_angularWeightedParameterDerivative_le_shift {p s ε : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hs : 0 < s) (hsP : s < p) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {z : ℂ} (hZ : ε ≤ z.re) (hNorm : ‖z‖ ≤ 2) (d : ℂ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖angularWeightedParameterDerivative p (1 - p + s) z x d‖ ≤
      6 * p * ‖d‖ * ε ^ (s - 1) := by
  let r := 1 - p + s
  let a := ‖angularPairing z (normalizedAngularDirection x)‖
  let m := ‖z‖
  let q := angularCenterWeight x
  have hr : 0 < r := by dsimp [r]; linarith
  have hr₁ : r ≤ 1 := by dsimp [r]; linarith
  have hq : 0 ≤ q := abs_nonneg _
  have ha : ε ≤ a := re_le_norm_normalized_pair hZ
  have ha₀ : 0 < a := hε.trans_le ha
  have hm : 0 < m := hε.trans_le (hZ.trans (Complex.re_le_norm _))
  have hq₁ : q ^ r ≤ 1 :=
    (Real.rpow_le_rpow hq (angularCenterWeight_le_one hx) hr.le).trans_eq (Real.one_rpow _)
  have hFirst : q ^ r * a ^ (p - 1) ≤ ε ^ (s - 1) := by
    calc
      _ ≤ a ^ (p - 1) := mul_le_of_le_one_left (Real.rpow_nonneg ha₀.le _) hq₁
      _ ≤ ε ^ (p - 1) := Real.rpow_le_rpow_of_nonpos hε ha (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith)
  have hMixed : q ^ r * m * a ^ (p - 2) ≤ 2 * ε ^ (s - 1) := by
    have hL : m * q ≤ a := norm_angularPairing_normalizedAngularDirection_ge z (angularCenterWeight_le_one hx)
    have hP := Real.rpow_le_rpow (mul_nonneg hm.le hq) hL hr.le
    have hM : m ^ (1 - r) ≤ 2 := by
      calc
        _ ≤ (2 : ℝ) ^ (1 - r) := Real.rpow_le_rpow hm.le hNorm (sub_nonneg.mpr hr₁)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = _ := Real.rpow_one _
    calc
      _ = m ^ (1 - r) * (m * q) ^ r * a ^ (p - 2) := by
        rw [Real.mul_rpow hm.le hq, ← mul_assoc, ← Real.rpow_add hm, sub_add_cancel, Real.rpow_one]
        ring
      _ ≤ m ^ (1 - r) * a ^ r * a ^ (p - 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hm.le _))
          (Real.rpow_nonneg ha₀.le _)
      _ = m ^ (1 - r) * a ^ (s - 1) := by
        rw [mul_assoc, ← Real.rpow_add ha₀, show r + (p - 2) = s - 1 by dsimp [r]; ring]
      _ ≤ _ := mul_le_mul hM (Real.rpow_le_rpow_of_nonpos hε ha (by linarith))
        (Real.rpow_nonneg ha₀.le _) (by norm_num)
  have h := norm_angularWeightedParameterDerivative_le (r := r) hp.le hp₁.le z d hx
  refine h.trans ?_
  change 2 * p * q ^ r * ‖d‖ * (a ^ (p - 1) + (1 - p) * m * a ^ (p - 2)) ≤ _
  have hPos : 0 ≤ ε ^ (s - 1) := Real.rpow_nonneg hε.le _
  calc
    _ = (2 * p * ‖d‖) * (q ^ r * a ^ (p - 1) + (1 - p) * (q ^ r * m * a ^ (p - 2))) := by ring
    _ ≤ (2 * p * ‖d‖) * (ε ^ (s - 1) + (1 - p) * (2 * ε ^ (s - 1))) :=
      mul_le_mul_of_nonneg_left (add_le_add hFirst (mul_le_mul_of_nonneg_left hMixed (by linarith))) (by positivity)
    _ ≤ (2 * p * ‖d‖) * (ε ^ (s - 1) + 2 * ε ^ (s - 1)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_left (by positivity : 0 ≤ 2 * ε ^ (s - 1))
        (show 1 - p ≤ 1 by linarith)) _) (by positivity)
    _ = _ := by ring

/-- On the shifted disk, the full angular test is Lipschitz at the required `λ^(s-1)` scale. -/
theorem norm_angularWeightedProfilePair_sub_le_shift {p s ε : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hs : 0 < s) (hsP : s < p) (hε : 0 < ε) (hε₁ : ε ≤ 1) (x y : AngularHalfPlane)
    (hx : ε ≤ (x : ℂ).re) (hy : ε ≤ (y : ℂ).re) (hNx : ‖(x : ℂ)‖ ≤ 2) (hNy : ‖(y : ℂ)‖ ≤ 2) :
    ‖angularWeightedProfilePair hp hp₁ (r := 1 - p + s) (by linarith) (by linarith) x -
      angularWeightedProfilePair hp hp₁ (r := 1 - p + s) (by linarith) (by linarith) y‖ ≤
      6 * p * ε ^ (s - 1) * ‖(x : ℂ) - (y : ℂ)‖ := by
  let r := 1 - p + s
  let P := angularWeightedProfilePair (r := r) hp hp₁ (by dsimp [r]; linarith) (by dsimp [r]; linarith)
  let Z := angularCoefficientSegment (x : ℂ) (y : ℂ)
  let d := (y : ℂ) - (x : ℂ)
  have hZre (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ε ≤ (Z t).re := le_re_angularCoefficientSegment hx hy ht
  have hZnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖Z t‖ ≤ 2 := norm_angularCoefficientSegment_le_two hNx hNy ht
  have hP (a t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      angularPairing (Z t) (normalizedAngularDirection a) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (hε.trans_le
      (by simpa only [re_angularPairing_normalizedAngularDirection] using hZre t ht)))
  have hDer (t : ℝ) : HasDerivAt Z d t := hasDerivAt_angularCoefficientSegment _ _ _
  let C := 6 * p * ε ^ (s - 1) * ‖d‖
  have hC : 0 ≤ C := by unfold C; positivity
  have hEq : ‖(x : ℂ) - (y : ℂ)‖ = ‖d‖ := norm_sub_rev _ _
  rw [hEq]
  change max ‖(P x).1 - (P y).1‖ ‖(P x).2 - (P y).2‖ ≤ C
  apply max_le
  · refine (ContinuousMap.norm_le _ hC).2 ?_
    intro u
    have hBound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
        ‖angularValueParameterDerivative p (Z t) (u : ℝ) d‖ ≤ C := by
      have h := norm_angularValueParameterDerivative_le p (Z t) d u.property
      rw [abs_of_pos hp] at h
      have ha : ε ≤ ‖angularPairing (Z t) (normalizedAngularDirection (u : ℝ))‖ :=
        re_le_norm_normalized_pair (hZre t (Ico_subset_Icc_self ht))
      have hPow := (Real.rpow_le_rpow_of_nonpos hε ha (by linarith : p - 1 ≤ 0)).trans
        (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (show s - 1 ≤ p - 1 by linarith))
      refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hp.le) (norm_nonneg _)).trans ?_)
      unfold C
      gcongr
      linarith
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (hasDerivAt_angularPowerProfile_parameter (hDer t) (hP u t ht)).hasDerivWithinAt) hBound
    rw [norm_sub_rev] at h
    change ‖angularPowerProfile p (x : ℂ) (u : ℝ) - angularPowerProfile p (y : ℂ) (u : ℝ)‖ ≤ C
    simpa only [Z, angularCoefficientSegment_zero, angularCoefficientSegment_one] using h
  · refine (ContinuousMap.norm_le _ hC).2 ?_
    intro u
    have hBound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
        ‖angularWeightedParameterDerivative p r (Z t) (u : ℝ) d‖ ≤ C := by
      have ht' := Ico_subset_Icc_self ht
      exact (norm_angularWeightedParameterDerivative_le_shift hp hp₁ hs hsP hε hε₁ (hZre t ht')
        (hZnorm t ht') d u.property).trans_eq (by unfold C; ring)
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (hasDerivAt_angularWeightedPowerDerivative_parameter (hDer t) (hP u t ht)).hasDerivWithinAt) hBound
    rw [norm_sub_rev] at h
    change ‖angularWeightedPowerDerivative p r (x : ℂ) (u : ℝ) -
      angularWeightedPowerDerivative p r (y : ℂ) (u : ℝ)‖ ≤ C
    simpa only [Z, angularCoefficientSegment_zero, angularCoefficientSegment_one] using h

end LevyProbe
