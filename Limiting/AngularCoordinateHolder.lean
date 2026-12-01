module

public import Limiting.AngularWeightedBasics
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Uniform Hölder regularity in the angular coordinate. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

private def angularWeightDerivative (r x : ℝ) : ℝ :=
  2 * r * (SignType.sign (2 * x - 1) : ℝ) * angularCenterWeight x ^ (r - 1)

private theorem hasDerivAt_angularCenterWeight_rpow (r : ℝ) {x : ℝ}
    (hq : 0 < angularCenterWeight x) :
    HasDerivAt (fun t => angularCenterWeight t ^ r) (angularWeightDerivative r x) x := by
  have hx : 2 * x - 1 ≠ 0 := by
    intro h
    have hq₀ : angularCenterWeight x = 0 := by simp [angularCenterWeight, h]
    exact hq.ne' hq₀
  have hLine := ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 1
  have hAbs := (hasDerivAt_abs hx).comp x hLine
  have h0 : HasDerivAt angularCenterWeight ((SignType.sign (2 * x - 1) : ℝ) * 2) x := by
    change HasDerivAt (fun t : ℝ => |2 * t - 1|) _ x
    simpa only [Function.comp_def, id_eq, mul_one] using hAbs
  have h := h0.rpow_const (p := r) (Or.inl hq.ne')
  apply h.congr_deriv
  unfold angularWeightDerivative
  ring

private theorem norm_angularWeightDerivative_le {r x : ℝ} (hr : 0 ≤ r)
    (hq : 0 < angularCenterWeight x) :
    ‖angularWeightDerivative r x‖ ≤ 2 * r * angularCenterWeight x ^ (r - 1) := by
  have hx : 2 * x - 1 ≠ 0 := by
    intro h
    have hq₀ : angularCenterWeight x = 0 := by simp [angularCenterWeight, h]
    exact hq.ne' hq₀
  have hS : |(SignType.sign (2 * x - 1) : ℝ)| = 1 := by
    rcases hx.lt_or_gt with h | h <;> simp [h]
  have hQ : 0 ≤ angularCenterWeight x ^ (r - 1) := Real.rpow_nonneg hq.le _
  simp only [angularWeightDerivative, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num),
    abs_of_nonneg hr, abs_of_nonneg hQ, hS, mul_one, le_refl]

private def angularWeightedCoordinateDerivative (p r : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  let c := (((2 * p * z.im : ℝ) : ℂ) * Complex.I)
  (angularWeightDerivative r x : ℂ) * (c * angularPowerProfile (p - 1) z x) +
    ((angularCenterWeight x ^ r : ℝ) : ℂ) * (c * angularPowerDerivative (p - 1) z x)

private theorem hasDerivAt_angularWeightedPowerDerivative_coordinate {p r : ℝ} {z : ℂ}
    (hz : 0 ≤ z.re) {x : ℝ} (hq : 0 < angularCenterWeight x)
    (hA : angularPairing z (normalizedAngularDirection x) ≠ 0) :
    HasDerivAt (angularWeightedPowerDerivative p r z)
      (angularWeightedCoordinateDerivative p r z x) x := by
  have hW := (hasDerivAt_angularCenterWeight_rpow r hq).ofReal_comp
  have hP := hasDerivAt_angularPowerProfile (p := p - 1) hz hA
  have hCap := hP.const_mul (((2 * p * z.im : ℝ) : ℂ) * Complex.I)
  have h := hW.mul hCap
  apply h.congr_deriv
  unfold angularWeightedCoordinateDerivative
  ring

private theorem norm_angularPowerDerivative_le (p : ℝ) (z : ℂ) (x : ℝ) :
    ‖angularPowerDerivative p z x‖ ≤
      2 * |p| * ‖z‖ * ‖angularPairing z (normalizedAngularDirection x)‖ ^ (p - 1) := by
  unfold angularPowerDerivative
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num), Complex.norm_cpow_real]
  gcongr
  exact Complex.abs_im_le_norm _

private theorem norm_angularWeightedCoordinateDerivative_le {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) {z : ℂ} (hz : z ≠ 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hq : 0 < angularCenterWeight x) :
    ‖angularWeightedCoordinateDerivative p r z x‖ ≤
      8 * p * ‖z‖ ^ p * angularCenterWeight x ^ (r + p - 2) := by
  let q := angularCenterWeight x
  let m := ‖z‖
  let A := angularPairing z (normalizedAngularDirection x)
  let c : ℂ := ((2 * p * z.im : ℝ) : ℂ) * Complex.I
  have hm : 0 < m := norm_pos_iff.mpr hz
  have hq₀ : 0 < q := hq
  have hn := norm_angularPairing_normalizedAngularDirection_ge z (angularCenterWeight_le_one hx)
  have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hm hq₀) hn (show p - 1 ≤ 0 by linarith)
  have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos hm hq₀) hn (show p - 2 ≤ 0 by linarith)
  have hC : ‖c‖ ≤ 2 * p * m := by
    unfold c
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num), abs_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (by positivity)
  have hW := norm_angularWeightDerivative_le hr hq
  have hWD : ‖(angularWeightDerivative r x : ℂ)‖ ≤ 2 * r * q ^ (r - 1) := by simpa using hW
  have hQ : 0 ≤ q ^ r := Real.rpow_nonneg hq₀.le _
  have hValue : ‖angularPowerProfile (p - 1) z x‖ ≤ (m * q) ^ (p - 1) := by
    unfold angularPowerProfile
    rw [Complex.norm_cpow_real]
    exact h1
  have hDeriv : ‖angularPowerDerivative (p - 1) z x‖ ≤ 2 * (1 - p) * m * (m * q) ^ (p - 2) := by
    have h := norm_angularPowerDerivative_le (p - 1) z x
    rw [abs_of_nonpos (sub_nonpos.mpr hp₁.le), neg_sub, show p - 1 - 1 = p - 2 by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  change ‖(angularWeightDerivative r x : ℂ) * (c * angularPowerProfile (p - 1) z x) +
    ((q ^ r : ℝ) : ℂ) * (c * angularPowerDerivative (p - 1) z x)‖ ≤ _
  have hTerm₁ : ‖(angularWeightDerivative r x : ℂ) * (c * angularPowerProfile (p - 1) z x)‖ ≤
      (2 * r * q ^ (r - 1)) * ((2 * p * m) * (m * q) ^ (p - 1)) := by
    simp only [norm_mul]
    gcongr
  have hTerm₂ : ‖((q ^ r : ℝ) : ℂ) * (c * angularPowerDerivative (p - 1) z x)‖ ≤
      q ^ r * ((2 * p * m) * (2 * (1 - p) * m * (m * q) ^ (p - 2))) := by
    simp only [norm_mul, Complex.norm_of_nonneg hQ]
    gcongr
  calc
    _ ≤ (2 * r * q ^ (r - 1)) * ((2 * p * m) * (m * q) ^ (p - 1)) +
        q ^ r * ((2 * p * m) * (2 * (1 - p) * m * (m * q) ^ (p - 2))) :=
      (norm_add_le _ _).trans (add_le_add hTerm₁ hTerm₂)
    _ = (4 * p * (r + (1 - p))) * m ^ p * q ^ (r + p - 2) := by
      rw [Real.mul_rpow hm.le hq₀.le, Real.mul_rpow hm.le hq₀.le]
      have hMp : m * m ^ (p - 1) = m ^ p := by
        calc
          _ = m ^ (1 : ℝ) * m ^ (p - 1) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hm]; congr 1; ring
      have hMpp : m * m * m ^ (p - 2) = m ^ p := by
        calc
          _ = m ^ (2 : ℝ) * m ^ (p - 2) := by rw [Real.rpow_two]; ring
          _ = _ := by rw [← Real.rpow_add hm]; congr 1; ring
      have hQa : q ^ (r - 1) * q ^ (p - 1) = q ^ (r + p - 2) := by
        rw [← Real.rpow_add hq₀]
        congr 1
        ring
      have hQb : q ^ r * q ^ (p - 2) = q ^ (r + p - 2) := by
        rw [← Real.rpow_add hq₀]
        congr 1
        ring
      calc
        _ = 4 * p * r * (m * m ^ (p - 1)) * (q ^ (r - 1) * q ^ (p - 1)) +
            4 * p * (1 - p) * (m * m * m ^ (p - 2)) * (q ^ r * q ^ (p - 2)) := by ring
        _ = _ := by rw [hMp, hMpp, hQa, hQb]; ring
    _ ≤ _ := by
      have hR : r + (1 - p) ≤ 2 := by linarith
      have hCoeff : 4 * p * (r + (1 - p)) ≤ 8 * p :=
        (mul_le_mul_of_nonneg_left hR (by positivity)).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hm.le _))
        (Real.rpow_nonneg hq₀.le _)

private theorem abs_angularCenterWeight_sub_le (x y : ℝ) :
    |angularCenterWeight x - angularCenterWeight y| ≤ 2 * |x - y| := by
  unfold angularCenterWeight
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
  rw [show 2 * x - 1 - (2 * y - 1) = 2 * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]

/-- The weighted derivative is uniformly (s)-Hölder in the normalized angular coordinate. -/
theorem norm_angularWeightedPowerDerivative_sub_angle_le {p s : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hs : 0 < s) (hsP : s < p) {z : ℂ} (hz : 0 ≤ z.re)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖angularWeightedPowerDerivative p (1 - p + s) z x -
      angularWeightedPowerDerivative p (1 - p + s) z y‖ ≤
      20 * p * ‖z‖ ^ p * |x - y| ^ s := by
  wlog hxy : x ≤ y generalizing x y
  · rw [norm_sub_rev, abs_sub_comm]
    exact this hy hx (le_of_not_ge hxy)
  let r := 1 - p + s
  let d := y - x
  let W := angularWeightedPowerDerivative p r z
  have hr : 0 < r := by dsimp [r]; linarith
  have hr₁ : r ≤ 1 := by dsimp [r]; linarith
  have hs₁ : s < 1 := hsP.trans hp₁
  have hrp : r + p - 1 = s := by dsimp [r]; ring
  have hrp₂ : r + p - 2 = s - 1 := by dsimp [r]; ring
  have hNorm : 0 ≤ ‖z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  change ‖W x - W y‖ ≤ 20 * p * ‖z‖ ^ p * d ^ s
  rcases hxy.lt_or_eq with hxy | hxy
  · have hd : 0 < d := sub_pos.mpr hxy
    by_cases hz₀ : z = 0
    · simp [W, angularWeightedPowerDerivative, angularPowerDerivative, hz₀, Real.zero_rpow hp.ne']
    by_cases hNear : angularCenterWeight x ≤ 3 * d
    · have hY : angularCenterWeight y ≤ 5 * d := by
        have h := le_abs_self (angularCenterWeight y - angularCenterWeight x)
        have h' := abs_angularCenterWeight_sub_le y x
        rw [abs_of_pos hd] at h'
        linarith
      have hX : angularCenterWeight x ≤ 5 * d := by linarith
      have h5 : (5 : ℝ) ^ s ≤ 5 := by
        calc
          _ ≤ (5 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs₁.le
          _ = _ := Real.rpow_one _
      have hPoint (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (hqv : angularCenterWeight v ≤ 5 * d) :
          ‖W v‖ ≤ 10 * p * ‖z‖ ^ p * d ^ s := by
        have w := norm_angularWeightedPowerDerivative_le hp hp₁ hr (by rwa [hrp]) z hv
        rw [hrp] at w
        have hQ := Real.rpow_le_rpow (show 0 ≤ angularCenterWeight v from abs_nonneg _) hqv hs.le
        rw [Real.mul_rpow (by norm_num) hd.le] at hQ
        have hQ' := hQ.trans (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hd.le _))
        exact w.trans ((mul_le_mul_of_nonneg_left hQ' (by positivity)).trans_eq (by ring))
      exact ((norm_sub_le _ _).trans (add_le_add (hPoint x hx hX) (hPoint y hy hY))).trans_eq (by ring)
    have hFar (t : ℝ) (ht : t ∈ Icc x y) : d < angularCenterWeight t := by
      have h := abs_angularCenterWeight_sub_le x t
      rw [abs_sub_comm x t, abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
      have h' := le_abs_self (angularCenterWeight x - angularCenterWeight t)
      linarith [ht.2, lt_of_not_ge hNear]
    have hD (t : ℝ) (ht : t ∈ Icc x y) :
        HasDerivAt W (angularWeightedCoordinateDerivative p r z t) t := by
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
      have hq := hd.trans (hFar t ht)
      have hPair := norm_angularPairing_normalizedAngularDirection_ge z (angularCenterWeight_le_one ht')
      have hA := norm_pos_iff.mp ((mul_pos (norm_pos_iff.mpr hz₀) hq).trans_le hPair)
      exact hasDerivAt_angularWeightedPowerDerivative_coordinate hz hq hA
    have hB (t : ℝ) (ht : t ∈ Ico x y) :
        ‖angularWeightedCoordinateDerivative p r z t‖ ≤ 8 * p * ‖z‖ ^ p * d ^ (s - 1) := by
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.le.trans hy.2⟩
      have hQ := hFar t (Ico_subset_Icc_self ht)
      have h := norm_angularWeightedCoordinateDerivative_le hp hp₁ hr.le hr₁ hz₀ ht' (hd.trans hQ)
      rw [hrp₂] at h
      exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd hQ.le (by linarith)) (by positivity))
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (hD t ht).hasDerivWithinAt) hB y ⟨hxy.le, le_rfl⟩
    rw [norm_sub_rev] at h
    have hPower : d ^ (s - 1) * d = d ^ s := by
      calc
        _ = d ^ (s - 1) * d ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hd, sub_add_cancel]
    calc
      _ ≤ (8 * p * ‖z‖ ^ p * d ^ (s - 1)) * d := h
      _ = 8 * p * ‖z‖ ^ p * d ^ s := by rw [mul_assoc, hPower]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 8 * p ≤ 20 * p by linarith) hNorm) (Real.rpow_nonneg hd.le s)
  · rw [hxy]
    simp [d, hxy, Real.zero_rpow hs.ne']

end LevyProbe
