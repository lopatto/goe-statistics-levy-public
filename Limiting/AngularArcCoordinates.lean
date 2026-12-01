module

public import Limiting.AngularWeightedSpace
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Homogeneous normalization of the first-quadrant unit arc and its weighted partial derivatives. -/

@[expose] public section

noncomputable section

open Set
open scoped ComplexConjugate Real

namespace LevyProbe

/-- The closed first-quadrant unit arc. -/
abbrev AngularUnitArc := {u : ℂ // 0 ≤ u.re ∧ 0 ≤ u.im ∧ ‖u‖ = 1}

/-- The positive scaling that takes the normalized segment point to a point of the unit arc. -/
def angularArcScale (u : ℂ) : ℝ := u.re + u.im

theorem angularArcScale_bounds (u : AngularUnitArc) :
    1 ≤ angularArcScale (u : ℂ) ∧ angularArcScale (u : ℂ) ≤ 2 := by
  obtain ⟨hr, hi, hn⟩ := u.property
  constructor
  · have h := norm_add_le ((u : ℂ).re : ℂ) (((u : ℂ).im : ℂ) * Complex.I)
    rw [Complex.re_add_im, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hr,
      Complex.norm_of_nonneg hi, hn] at h
    exact h
  · have hR := Complex.re_le_norm (u : ℂ)
    have hI := Complex.im_le_norm (u : ℂ)
    unfold angularArcScale
    linarith

/-- Project the unit arc to its normalized first-quadrant segment. -/
def angularArcToSegment (u : AngularUnitArc) : AngularSegment := by
  have h : 0 < angularArcScale (u : ℂ) := zero_lt_one.trans_le (angularArcScale_bounds u).1
  refine ⟨(u : ℂ).re / angularArcScale (u : ℂ), div_nonneg u.property.1 h.le, ?_⟩
  apply (div_le_iff₀ h).2
  unfold angularArcScale
  linarith [u.property.2.1]

theorem angularArc_eq_scaled_normalized (u : AngularUnitArc) :
    (u : ℂ) = (angularArcScale (u : ℂ) : ℂ) * normalizedAngularDirection (angularArcToSegment u) := by
  have h : 0 < angularArcScale (u : ℂ) := zero_lt_one.trans_le (angularArcScale_bounds u).1
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    change (u : ℂ).re = angularArcScale (u : ℂ) * ((u : ℂ).re / angularArcScale (u : ℂ))
    field_simp
  · rw [Complex.im_ofReal_mul]
    change (u : ℂ).im = angularArcScale (u : ℂ) * (1 - (u : ℂ).re / angularArcScale (u : ℂ))
    field_simp
    unfold angularArcScale
    ring

theorem angularCenterWeight_fromArc (u : AngularUnitArc) :
    |(u : ℂ).re - (u : ℂ).im| =
      angularArcScale (u : ℂ) * angularCenterWeight (angularArcToSegment u) := by
  let S := angularArcScale (u : ℂ)
  let x := (angularArcToSegment u : ℝ)
  have hS : 0 < S := zero_lt_one.trans_le (angularArcScale_bounds u).1
  have hMult : (u : ℂ).re - (u : ℂ).im = S * (2 * x - 1) := by
    change _ = S * (2 * ((u : ℂ).re / S) - 1)
    field_simp
    unfold S angularArcScale
    ring
  change |(u : ℂ).re - (u : ℂ).im| = S * |2 * x - 1|
  rw [hMult, abs_mul, abs_of_pos hS]

/-- Radial homogeneity transfers the value from the normalized segment to the arc. -/
theorem angularPower_arc_value (p : ℝ) (z : ℂ) (u : AngularUnitArc) :
    angularPairing z (u : ℂ) ^ (p : ℂ) =
      ((angularArcScale (u : ℂ) ^ p : ℝ) : ℂ) * angularPowerProfile p z (angularArcToSegment u) := by
  calc
    _ = angularPairing z ((angularArcScale (u : ℂ) : ℂ) *
        normalizedAngularDirection (angularArcToSegment u)) ^ (p : ℂ) :=
      congrArg (fun t => angularPairing z t ^ (p : ℂ)) (angularArc_eq_scaled_normalized u)
    _ = _ := by
      rw [angularPairing_real_mul_right,
        cpow_nonneg_real_mul (zero_le_one.trans (angularArcScale_bounds u).1)]
      rfl

/-- The weighted real-direction partial derivative on the unit arc expressed in segment coordinates. -/
theorem angularPower_arc_partial_real {p r : ℝ} (z : ℂ) (u : AngularUnitArc)
    (hPair : angularPairing z (normalizedAngularDirection (angularArcToSegment u)) ≠ 0) :
    ((|(u : ℂ).re - (u : ℂ).im| ^ r : ℝ) : ℂ) *
      ((p : ℂ) * z * angularPairing z (u : ℂ) ^ ((p - 1 : ℝ) : ℂ)) =
      ((angularArcScale (u : ℂ) ^ (r + p - 1) : ℝ) : ℂ) *
        ((p : ℂ) * ((angularCenterWeight (angularArcToSegment u) ^ r : ℝ) : ℂ) *
            angularPowerProfile p z (angularArcToSegment u) +
          ((1 - (angularArcToSegment u : ℝ) : ℝ) : ℂ) *
            angularWeightedPowerDerivative p r z (angularArcToSegment u)) := by
  let S := angularArcScale (u : ℂ)
  let x := (angularArcToSegment u : ℝ)
  let q := angularCenterWeight x
  let A := angularPairing z (normalizedAngularDirection x)
  have hS : 0 < S := zero_lt_one.trans_le (angularArcScale_bounds u).1
  have hq : 0 ≤ q := abs_nonneg _
  have hA : A ≠ 0 := hPair
  have hScale : angularPairing z (u : ℂ) = (S : ℂ) * A := by
    rw [angularArc_eq_scaled_normalized u, angularPairing_real_mul_right]
  have hRpow : S ^ r * S ^ (p - 1) = S ^ (r + p - 1) := by
    rw [← Real.rpow_add hS]
    congr 1
    ring
  have hP : A ^ (p : ℂ) = A * A ^ ((p - 1 : ℝ) : ℂ) := by
    calc
      _ = A ^ ((1 : ℂ) + ((p - 1 : ℝ) : ℂ)) := by congr 1; push_cast; ring
      _ = _ := by rw [Complex.cpow_add _ _ hA, Complex.cpow_one]
  have hLin : A + ((1 - x : ℝ) : ℂ) * (((2 * z.im : ℝ) : ℂ) * Complex.I) = z := by
    rw [show A = _ from angularPairing_normalizedAngularDirection z x]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [angularCenterWeight_fromArc, hScale, cpow_nonneg_real_mul hS.le, Real.mul_rpow hS.le hq,
    Complex.ofReal_mul]
  change (((S ^ r : ℝ) : ℂ) * ((q ^ r : ℝ) : ℂ)) *
      ((p : ℂ) * z * (((S ^ (p - 1) : ℝ) : ℂ) * A ^ ((p - 1 : ℝ) : ℂ))) =
      ((S ^ (r + p - 1) : ℝ) : ℂ) * ((p : ℂ) * ((q ^ r : ℝ) : ℂ) * A ^ (p : ℂ) +
        ((1 - x : ℝ) : ℂ) * (((q ^ r : ℝ) : ℂ) *
          (((2 * p * z.im : ℝ) : ℂ) * Complex.I * A ^ ((p - 1 : ℝ) : ℂ))))
  rw [hP, ← hRpow, Complex.ofReal_mul]
  push_cast at hLin ⊢
  linear_combination -(((S ^ r : ℝ) : ℂ) * ((S ^ (p - 1) : ℝ) : ℂ) *
    ((q ^ r : ℝ) : ℂ) * (p : ℂ) * A ^ ((p : ℂ) - 1)) * hLin

/-- The weighted imaginary-direction partial derivative keeps the negative tangential sign. -/
theorem angularPower_arc_partial_imag {p r : ℝ} (z : ℂ) (u : AngularUnitArc)
    (hPair : angularPairing z (normalizedAngularDirection (angularArcToSegment u)) ≠ 0) :
    ((|(u : ℂ).re - (u : ℂ).im| ^ r : ℝ) : ℂ) *
      ((p : ℂ) * (conj z) * angularPairing z (u : ℂ) ^ ((p - 1 : ℝ) : ℂ)) =
      ((angularArcScale (u : ℂ) ^ (r + p - 1) : ℝ) : ℂ) *
        ((p : ℂ) * ((angularCenterWeight (angularArcToSegment u) ^ r : ℝ) : ℂ) *
            angularPowerProfile p z (angularArcToSegment u) -
          (((angularArcToSegment u : ℝ) : ℂ) *
            angularWeightedPowerDerivative p r z (angularArcToSegment u))) := by
  let S := angularArcScale (u : ℂ)
  let x := (angularArcToSegment u : ℝ)
  let q := angularCenterWeight x
  let A := angularPairing z (normalizedAngularDirection x)
  have hS : 0 < S := zero_lt_one.trans_le (angularArcScale_bounds u).1
  have hq : 0 ≤ q := abs_nonneg _
  have hA : A ≠ 0 := hPair
  have hScale : angularPairing z (u : ℂ) = (S : ℂ) * A := by
    rw [angularArc_eq_scaled_normalized u, angularPairing_real_mul_right]
  have hRpow : S ^ r * S ^ (p - 1) = S ^ (r + p - 1) := by
    rw [← Real.rpow_add hS]
    congr 1
    ring
  have hP : A ^ (p : ℂ) = A * A ^ ((p - 1 : ℝ) : ℂ) := by
    calc
      _ = A ^ ((1 : ℂ) + ((p - 1 : ℝ) : ℂ)) := by congr 1; push_cast; ring
      _ = _ := by rw [Complex.cpow_add _ _ hA, Complex.cpow_one]
  have hLin : A - (x : ℂ) * (((2 * z.im : ℝ) : ℂ) * Complex.I) = conj z := by
    rw [show A = _ from angularPairing_normalizedAngularDirection z x]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [angularCenterWeight_fromArc, hScale, cpow_nonneg_real_mul hS.le, Real.mul_rpow hS.le hq,
    Complex.ofReal_mul]
  change (((S ^ r : ℝ) : ℂ) * ((q ^ r : ℝ) : ℂ)) *
      ((p : ℂ) * conj z * (((S ^ (p - 1) : ℝ) : ℂ) * A ^ ((p - 1 : ℝ) : ℂ))) =
      ((S ^ (r + p - 1) : ℝ) : ℂ) * ((p : ℂ) * ((q ^ r : ℝ) : ℂ) * A ^ (p : ℂ) -
        (x : ℂ) * (((q ^ r : ℝ) : ℂ) *
          (((2 * p * z.im : ℝ) : ℂ) * Complex.I * A ^ ((p - 1 : ℝ) : ℂ))))
  rw [hP, ← hRpow, Complex.ofReal_mul]
  push_cast at hLin ⊢
  linear_combination -(((S ^ r : ℝ) : ℂ) * ((S ^ (p - 1) : ℝ) : ℂ) *
    ((q ^ r : ℝ) : ℂ) * (p : ℂ) * A ^ ((p : ℂ) - 1)) * hLin

/-- Radial normalization of the segment into the unit arc. -/
def angularSegmentToArc (x : AngularSegment) : AngularUnitArc := by
  let u := normalizedAngularDirection (x : ℝ)
  have hU : u ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    have hIm := congrArg Complex.im h
    change (x : ℝ) = 0 at hRe
    change 1 - (x : ℝ) = 0 at hIm
    linarith
  have h := norm_pos_iff.mpr hU
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) * u, ?_, ?_, ?_⟩
  · rw [Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr h.le) x.property.1
  · rw [Complex.im_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr h.le) (sub_nonneg.mpr x.property.2)
  · rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']

@[simp] theorem angularArcToSegment_angularSegmentToArc (x : AngularSegment) :
    angularArcToSegment (angularSegmentToArc x) = x := by
  let u := normalizedAngularDirection (x : ℝ)
  let c := ‖u‖⁻¹
  have hC : 0 < c := by
    apply inv_pos.mpr
    apply norm_pos_iff.mpr
    intro h
    have hRe := congrArg Complex.re h
    have hIm := congrArg Complex.im h
    change (x : ℝ) = 0 at hRe
    change 1 - (x : ℝ) = 0 at hIm
    linarith
  apply Subtype.ext
  change (((c : ℂ) * u).re / angularArcScale ((c : ℂ) * u) : ℝ) = (x : ℝ)
  unfold angularArcScale
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← mul_add]
  change c * (x : ℝ) / (c * ((x : ℝ) + (1 - (x : ℝ)))) = (x : ℝ)
  rw [show (x : ℝ) + (1 - (x : ℝ)) = 1 by ring, mul_one, mul_div_cancel_left₀ _ hC.ne']

/-- The arc values and the two weighted partial derivatives reconstructed from a normalized
value and tangential derivative profile. -/
def angularArcProfileComponents (p r : ℝ) (F : AngularProfilePair) (u : AngularUnitArc) : ℂ × ℂ × ℂ :=
  let S := angularArcScale (u : ℂ)
  let x := angularArcToSegment u
  let Q := ((angularCenterWeight (x : ℝ) ^ r : ℝ) : ℂ)
  let a := F.1 x
  let b := F.2 x
  let D := ((S ^ (r + p - 1) : ℝ) : ℂ)
  (((S ^ p : ℝ) : ℂ) * a, D * ((p : ℂ) * Q * a + ((1 - (x : ℝ) : ℝ) : ℂ) * b),
    D * ((p : ℂ) * Q * a - ((x : ℝ) : ℂ) * b))

private theorem rpow_angularArcScale_bounds (u : AngularUnitArc) {s : ℝ}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    1 ≤ angularArcScale (u : ℂ) ^ s ∧ angularArcScale (u : ℂ) ^ s ≤ 2 := by
  obtain ⟨h₁, h₂⟩ := angularArcScale_bounds u
  constructor
  · simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one h₁ hs
  · calc
      _ ≤ (2 : ℝ) ^ s := Real.rpow_le_rpow (zero_le_one.trans h₁) h₂ hs
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs₁
      _ = _ := Real.rpow_one _

theorem rpow_angularArcScale_twoSided (u : AngularUnitArc) {s : ℝ}
    (hs : -1 ≤ s) (hs₁ : s ≤ 1) :
    1/2 ≤ angularArcScale (u : ℂ) ^ s ∧ angularArcScale (u : ℂ) ^ s ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := angularArcScale_bounds u
  have h₀ : 0 < angularArcScale (u : ℂ) := zero_lt_one.trans_le h₁
  constructor
  · calc
      _ ≤ (angularArcScale (u : ℂ))⁻¹ := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le h₀ h₂
      _ = angularArcScale (u : ℂ) ^ (-1:ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h₁ hs
  · exact (Real.rpow_le_rpow_of_exponent_le h₁ hs₁).trans (by simpa only [Real.rpow_one] using h₂)

/-- The segment norm controls all three manuscript components with fixed numerical factors. -/
theorem norm_angularArcProfileComponents_le_of_exponent {p r : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hr : 0 ≤ r)
    (hs : -1 ≤ r + p - 1) (hs₁ : r + p - 1 ≤ 1) (F : AngularProfilePair) (u : AngularUnitArc) :
    ‖angularArcProfileComponents p r F u‖ ≤ 4 * ‖F‖ := by
  let x := angularArcToSegment u
  let Q := angularCenterWeight (x : ℝ) ^ r
  let A := angularArcScale (u : ℂ) ^ p
  let D := angularArcScale (u : ℂ) ^ (r + p - 1)
  let M := ‖F‖
  have hM : 0 ≤ M := norm_nonneg _
  have hA : 0 ≤ A := zero_le_one.trans (rpow_angularArcScale_bounds u hp hp₁).1
  have hD : 0 ≤ D := Real.rpow_nonneg (zero_le_one.trans (angularArcScale_bounds u).1) _
  have hQbase : 0 ≤ angularCenterWeight (x : ℝ) := abs_nonneg _
  have hQ : 0 ≤ Q := Real.rpow_nonneg hQbase _
  have hQ₁ : Q ≤ 1 :=
    (Real.rpow_le_rpow hQbase (angularCenterWeight_le_one x.property) hr).trans_eq (Real.one_rpow _)
  have hVal : ‖F.1 x‖ ≤ M := (F.1.norm_coe_le_norm x).trans (le_max_left _ _)
  have hDer : ‖F.2 x‖ ≤ M := (F.2.norm_coe_le_norm x).trans (le_max_right _ _)
  have hPQ : ‖(p : ℂ) * (Q : ℂ) * F.1 x‖ ≤ M := by
    simp only [norm_mul, Complex.norm_of_nonneg hp, Complex.norm_of_nonneg hQ]
    exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hp hQ₁).trans hp₁) (norm_nonneg _)).trans (by simpa using hVal)
  have hB (y : ℝ) (hy : 0 ≤ y) (hy₁ : y ≤ 1) : ‖(y : ℂ) * F.2 x‖ ≤ M := by
    rw [norm_mul, Complex.norm_of_nonneg hy]
    exact (mul_le_of_le_one_left (norm_nonneg _) hy₁).trans hDer
  have hR : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.property.2
  have hR₁ : 1 - (x : ℝ) ≤ 1 := by linarith [x.property.1]
  change max ‖(A : ℂ) * F.1 x‖ (max ‖(D : ℂ) * ((p : ℂ) * (Q : ℂ) * F.1 x +
      ((1 - (x : ℝ) : ℝ) : ℂ) * F.2 x)‖ ‖(D : ℂ) *
        ((p : ℂ) * (Q : ℂ) * F.1 x - ((x : ℝ) : ℂ) * F.2 x)‖) ≤ 4 * M
  simp only [max_le_iff, norm_mul, Complex.norm_of_nonneg hA, Complex.norm_of_nonneg hD]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 2 * M := mul_le_mul (rpow_angularArcScale_bounds u hp hp₁).2 hVal (norm_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  · have h := (norm_add_le ((p : ℂ) * (Q : ℂ) * F.1 x) (((1 - (x : ℝ) : ℝ) : ℂ) * F.2 x)).trans
      (add_le_add hPQ (hB _ hR hR₁))
    exact (mul_le_mul (rpow_angularArcScale_twoSided u hs hs₁).2 h (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  · have h := (norm_sub_le ((p : ℂ) * (Q : ℂ) * F.1 x) (((x : ℝ) : ℂ) * F.2 x)).trans
      (add_le_add hPQ (hB _ x.property.1 x.property.2))
    exact (mul_le_mul (rpow_angularArcScale_twoSided u hs hs₁).2 h (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem norm_angularArcProfileComponents_le {p r : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hr : 0 ≤ r)
    (hs : 0 ≤ r + p - 1) (hs₁ : r + p - 1 ≤ 1) (F : AngularProfilePair) (u : AngularUnitArc) :
    ‖angularArcProfileComponents p r F u‖ ≤ 4 * ‖F‖ :=
  norm_angularArcProfileComponents_le_of_exponent hp hp₁ hr (by linarith) hs₁ F u

/-- Conversely, a uniform bound on the arc components controls the segment norm. -/
theorem norm_angularProfilePair_le_of_arc_bound_of_scale {p r C a : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (ha : 0 < a) (ha₁ : a ≤ 1)
    (hScale : ∀ u : AngularUnitArc, a ≤ angularArcScale (u:ℂ)^(r+p-1)) {F : AngularProfilePair}
    (hF : ∀ u : AngularUnitArc, ‖angularArcProfileComponents p r F u‖ ≤ C) :
    ‖F‖ ≤ (2/a) * C := by
  change max ‖F.1‖ ‖F.2‖ ≤ (2/a) * C
  have hCa : C ≤ (2/a) * C :=
    le_mul_of_one_le_left hC ((le_div_iff₀ ha).2 (by linarith))
  apply max_le
  · refine (ContinuousMap.norm_le _ (by positivity)).2 ?_
    intro x
    let u := angularSegmentToArc x
    have hx : angularArcToSegment u = x := angularArcToSegment_angularSegmentToArc x
    have hA := (rpow_angularArcScale_bounds u hp hp₁).1
    have h := (le_max_left _ _).trans (hF u)
    change ‖((angularArcScale (u : ℂ) ^ p : ℝ) : ℂ) * F.1 (angularArcToSegment u)‖ ≤ C at h
    rw [hx, norm_mul, Complex.norm_of_nonneg (zero_le_one.trans hA)] at h
    exact ((le_mul_of_one_le_left (norm_nonneg _) hA).trans h).trans hCa
  · refine (ContinuousMap.norm_le _ (by positivity)).2 ?_
    intro x
    let u := angularSegmentToArc x
    let T := angularArcProfileComponents p r F u
    have hx : angularArcToSegment u = x := angularArcToSegment_angularSegmentToArc x
    have hD := hScale u
    have hL : ‖T.2.1‖ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (hF u))
    have hR : ‖T.2.2‖ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (hF u))
    have hEq : T.2.1 - T.2.2 = ((angularArcScale (u : ℂ) ^ (r + p - 1) : ℝ) : ℂ) * F.2 x := by
      unfold T angularArcProfileComponents
      dsimp only
      rw [hx]
      push_cast
      ring
    have h := (norm_sub_le _ _).trans (add_le_add hL hR)
    rw [hEq, norm_mul, Complex.norm_of_nonneg (ha.le.trans hD)] at h
    have h' : a*‖F.2 x‖ ≤ C+C := (mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans h
    have h'' : ‖F.2 x‖ ≤ (C+C)/a := (le_div_iff₀ ha).2 (by simpa only [mul_comm] using h')
    calc
      _ ≤ (C+C)/a := h''
      _ = _ := by ring


theorem norm_angularProfilePair_le_of_arc_bound {p r C : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hs : 0 ≤ r + p - 1) (hs₁ : r + p - 1 ≤ 1) {F : AngularProfilePair}
    (hF : ∀ u : AngularUnitArc, ‖angularArcProfileComponents p r F u‖ ≤ C) :
    ‖F‖ ≤ 2 * C := by
  simpa only [div_one] using norm_angularProfilePair_le_of_arc_bound_of_scale
    hC hp hp₁ zero_lt_one le_rfl (fun u => (rpow_angularArcScale_bounds u hs hs₁).1) hF

theorem norm_angularProfilePair_le_of_arc_bound_of_exponent {p r C : ℝ}
    (hC : 0 ≤ C) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hs : -1 ≤ r + p - 1) (hs₁ : r + p - 1 ≤ 1)
    {F : AngularProfilePair} (hF : ∀ u : AngularUnitArc, ‖angularArcProfileComponents p r F u‖ ≤ C) :
    ‖F‖ ≤ 4 * C := by
  have h := norm_angularProfilePair_le_of_arc_bound_of_scale hC hp hp₁
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (fun u => (rpow_angularArcScale_twoSided u hs hs₁).1) hF
  norm_num at h
  exact h

end LevyProbe
