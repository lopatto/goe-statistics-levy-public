module

public import Limiting.AngularIncrementCoordinates
public import Limiting.AngularInverseTransform
public import Limiting.PolarGammaKernel

/-! The transform of a stable Laplace profile under the compensated polar integral. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- The ray through an angle of the unit arc. -/
def angularRay (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ))

theorem angularRay_re (θ : ℝ) : (angularRay θ).re = Real.cos θ := by
  simp [angularRay, Complex.exp_re]

theorem angularRay_im (θ : ℝ) : (angularRay θ).im = Real.sin θ := by
  simp [angularRay, Complex.exp_im]

private def dampedLaplaceProfile (h : ℂ) (g : ℂ → ℂ) (v : ℂ) : ℂ :=
  Complex.exp (-angularPairing h v - g v)

def angularUpsilonIntegrand (p : ℝ) (z : ℂ) (g : ℂ → ℂ) (u : ℂ) (r θ t : ℝ) : ℂ :=
  let h := -Complex.I * z
  let v := angularRay θ
  let v' := v + (t : ℂ) * reflectAngle u
  ((r ^ (p - 1) * Real.sin (2 * θ) ^ (p - 1) * t ^ (-1 - p) : ℝ) : ℂ) *
    (Complex.exp (-(r : ℂ) * angularPairing h v - ((r ^ p : ℝ) : ℂ) * g v) -
      Complex.exp (-(r : ℂ) * angularPairing h v' - ((r ^ p : ℝ) : ℂ) * g v'))

/-- The angular operator Υ with the exact manuscript coefficient and reflected direction.
The weights are included in the innermost integral by linearity. -/
def angularUpsilonTransform (p : ℝ) (z : ℂ) (g : ℂ → ℂ) (u : ℂ) : ℂ :=
  (((2 : ℝ) ^ (1 - p) * p / Real.Gamma p ^ 2 : ℝ) : ℂ) *
    ∫ θ, ∫ t, ∫ r, angularUpsilonIntegrand p z g u r θ t
      ∂positiveRadialMeasure ∂positiveRadialMeasure ∂firstQuadrantAngleMeasure

private theorem angularInverseKernel_expectation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → ℂ} (hD : Measurable D)
    (h : ℂ) (g : ℂ → ℂ) (hRe : ∀ᵐ x ∂μ, 0 < (h + D x).re)
    (hLap : ∀ v : ℂ, 0 < v.re → 0 < v.im →
      (∫ x, Complex.exp (-(angularPairing (D x) v)) ∂μ) = Complex.exp (-g v))
    {u : ℂ} (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) (p : ℝ) (v : (ℝ × ℝ) × ℝ)
    (hx : 0 < v.1.1) (hy : 0 < v.1.2) (ht : 0 < v.2) :
    (∫ x, angularInverseKernel p (h + D x) u v ∂μ) =
      ((v.1.1 ^ (p - 1) * v.1.2 ^ (p - 1) * v.2 ^ (-1 - p) : ℝ) : ℂ) *
        (dampedLaplaceProfile h g ⟨v.1.1, v.1.2⟩ -
          dampedLaplaceProfile h g ((⟨v.1.1, v.1.2⟩ : ℂ) + (v.2 : ℂ) * reflectAngle u)) := by
  let v₀ : ℂ := ⟨v.1.1, v.1.2⟩
  let v₁ : ℂ := v₀ + (v.2 : ℂ) * reflectAngle u
  have h0re : 0 < v₀.re := hx
  have h0im : 0 < v₀.im := hy
  have h1re : 0 < v₁.re := by
    simp only [v₁, Complex.add_re, Complex.re_ofReal_mul, reflectAngle_re]
    exact add_pos_of_pos_of_nonneg hx (mul_nonneg ht.le hu')
  have h1im : 0 < v₁.im := by
    simp only [v₁, Complex.add_im, Complex.im_ofReal_mul, reflectAngle_im]
    exact add_pos_of_pos_of_nonneg hy (mul_nonneg ht.le hu)
  let F (w : ℂ) (x : Ω) := Complex.exp (-(angularPairing (h + D x) w))
  have hFL (w : ℂ) (hr : 0 < w.re) (hi : 0 < w.im) :
      (∫ x, F w x ∂μ) = dampedLaplaceProfile h g w := by
    unfold F dampedLaplaceProfile
    simp_rw [angularPairing_add_left, neg_add, Complex.exp_add, integral_const_mul]
    rw [hLap w hr hi, ← Complex.exp_add, sub_eq_add_neg]
  have hFI (w : ℂ) (hr : 0 < w.re) (hi : 0 < w.im) : Integrable (F w) μ := by
    have hM : Measurable (F w) := by unfold F angularPairing; fun_prop
    refine (integrable_const (1 : ℝ)).mono' hM.aestronglyMeasurable ?_
    filter_upwards [hRe] with x hW
    change ‖Complex.exp (-(angularPairing (h + D x) w))‖ ≤ 1
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, neg_nonpos]
    exact angularPairing_nonneg_re hW.le hr.le hi.le
  have hSplit (a : ℂ) :
      Complex.exp (-(angularPairing a v₀)) *
      (1 - Complex.exp (-(angularPairing a (reflectAngle u) * (v.2 : ℂ)))) =
        Complex.exp (-(angularPairing a v₀)) - Complex.exp (-(angularPairing a v₁)) := by
    dsimp only [v₁]
    rw [angularPairing_add_right, angularPairing_real_mul_right, neg_add, Complex.exp_add, mul_sub,
      mul_one, mul_comm (v.2 : ℂ)]
  have hKernel (x : Ω) : angularInverseKernel p (h + D x) u v =
      ((v.1.1 ^ (p - 1) * v.1.2 ^ (p - 1) * v.2 ^ (-1 - p) : ℝ) : ℂ) *
        (F v₀ x - F v₁ x) := by
    unfold angularInverseKernel
    rw [mul_assoc, hSplit]
  simp_rw [hKernel, integral_const_mul]
  rw [integral_sub (hFI v₀ h0re h0im) (hFI v₁ h1re h1im), hFL v₀ h0re h0im, hFL v₁ h1re h1im]

private theorem polar_gamma_increment_weight {p r θ t : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 (π / 2)) (ht : 0 < t) :
    r ^ 2 * ((r * Real.cos θ) ^ (p - 1) * (r * Real.sin θ) ^ (p - 1) *
      (r * t) ^ (-1 - p)) =
      (2 : ℝ) ^ (1 - p) * (r ^ (p - 1) * Real.sin (2 * θ) ^ (p - 1) * t ^ (-1 - p)) := by
  have h := gammaWeight_in_polarCoordinates (q := 2 * p) hr hθ.1 hθ.2
  rw [show 2 * p / 2 = p by ring] at h
  let B := (r * Real.cos θ) ^ (p - 1) * (r * Real.sin θ) ^ (p - 1)
  have hR : r * r ^ (2 * p - 1) * r ^ (-1 - p) = r ^ (p - 1) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ (2 * p - 1) * r ^ (-1 - p) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  change r ^ 2 * (B * (r * t) ^ (-1 - p)) = _
  rw [Real.mul_rpow hr.le ht.le]
  calc
    _ = r * (r * B) * (r ^ (-1 - p) * t ^ (-1 - p)) := by ring
    _ = _ := by
      rw [show r * B = _ from h]
      calc
        _ = (2 : ℝ) ^ (1 - p) * ((r * r ^ (2 * p - 1) * r ^ (-1 - p)) *
            Real.sin (2 * θ) ^ (p - 1) * t ^ (-1 - p)) := by ring
        _ = _ := by rw [hR]

private theorem dampedLaplaceProfile_polar {p : ℝ} {g : ℂ → ℂ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ v : ℂ, 0 < v.re → 0 < v.im →
      g ((a : ℂ) * v) = ((a ^ p : ℝ) : ℂ) * g v)
    (h : ℂ) {r : ℝ} (hr : 0 < r) {v : ℂ} (hv : 0 < v.re) (hv' : 0 < v.im) :
    dampedLaplaceProfile h g ((r : ℂ) * v) =
      Complex.exp (-(r : ℂ) * angularPairing h v - ((r ^ p : ℝ) : ℂ) * g v) := by
  rw [dampedLaplaceProfile, angularPairing_real_mul_right, hHom r hr v hv hv', neg_mul]

/-- The manuscript's stablepolar identity. The angular operator is the fractional inverse
moment of a damped random argument with the indicated paired Laplace profile. -/
theorem angularUpsilonTransform_eq_integral_inverseAngle {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → ℂ} (hD : Measurable D)
    {p K : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hK : 0 ≤ K) (z : ℂ) {g : ℂ → ℂ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ v : ℂ, 0 < v.re → 0 < v.im →
      g ((a : ℂ) * v) = ((a ^ p : ℝ) : ℂ) * g v)
    (hLap : ∀ v : ℂ, 0 < v.re → 0 < v.im →
      (∫ x, Complex.exp (-(angularPairing (D x) v)) ∂μ) = Complex.exp (-g v))
    {u : ℂ} (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) (hu₀ : 0 < u.re + u.im)
    (hRe : ∀ᵐ x ∂μ, 0 < (-Complex.I * z + D x).re)
    (hRatio : ∀ᵐ x ∂μ, ‖-Complex.I * z + D x‖ ≤ K * (-Complex.I * z + D x).re)
    (hInv : Integrable (fun x => (-Complex.I * z + D x).re ^ (-p)) μ) :
    angularUpsilonTransform p z g u =
      (Real.Gamma (1 - p) : ℂ) *
        ∫ x, angularPairing (-Complex.I * z + D x)⁻¹ u ^ (p : ℂ) ∂μ := by
  let ν := positiveRadialMeasure
  let ξ := firstQuadrantAngleMeasure
  let h := -Complex.I * z
  let W (x : Ω) := h + D x
  let A (x : Ω × ((ℝ × ℝ) × ℝ)) := angularInverseKernel p (W x.1) u x.2
  let F (v : (ℝ × ℝ) × ℝ) := ∫ x, A (x, v) ∂μ
  have hW : Measurable W := by unfold W; fun_prop
  have hMeas : Measurable A := by unfold A angularInverseKernel angularPairing; fun_prop
  have hFM : Measurable F := hMeas.stronglyMeasurable.integral_prod_left'.measurable
  have hFI : Integrable F ((ν.prod ν).prod ν) :=
    (integrable_prod_angularInverseKernel hW hp hp₁ hK hu hu' hRe hRatio hInv).integral_prod_right
  have hExpected := integral_inverseAngle_eq_compensatedLaplace hW hp hp₁ hK hu hu' hu₀ hRe hRatio hInv
  change _ = ∫ v, F v ∂(ν.prod ν).prod ν at hExpected
  have hPoint (r θ t : ℝ) (hr : 0 < r) (hθ : θ ∈ Ioo 0 (π / 2)) (ht : 0 < t) :
      polarScaleIncrement F ((r, θ), t) =
        (((2 : ℝ) ^ (1 - p) : ℝ) : ℂ) * angularUpsilonIntegrand p z g u r θ t := by
    let v := angularRay θ
    let v' := v + (t : ℂ) * reflectAngle u
    have hCos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hSin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hvr : 0 < v.re := by simpa [v, angularRay_re] using hCos
    have hvi : 0 < v.im := by simpa [v, angularRay_im] using hSin
    have hvr' : 0 < v'.re := by
      simp [v']
      exact add_pos_of_pos_of_nonneg hvr (mul_nonneg ht.le hu')
    have hvi' : 0 < v'.im := by
      simp [v']
      exact add_pos_of_pos_of_nonneg hvi (mul_nonneg ht.le hu)
    have hxy : (⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) = (r : ℂ) * v := by
      apply Complex.ext <;> simp [v, angularRay_re, angularRay_im]
    have hxy' : ((⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) +
        ((r * t : ℝ) : ℂ) * reflectAngle u) = (r : ℂ) * v' := by
      rw [hxy]
      dsimp only [v']
      rw [mul_add, Complex.ofReal_mul, mul_assoc]
    have he := angularInverseKernel_expectation hD h g hRe hLap hu hu' p
      ((r * Real.cos θ, r * Real.sin θ), r * t)
      (mul_pos hr hCos) (mul_pos hr hSin) (mul_pos hr ht)
    change (r ^ 2 : ℝ) • (∫ x, angularInverseKernel p (h + D x) u
      ((r * Real.cos θ, r * Real.sin θ), r * t) ∂μ) = _
    rw [he]
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      polar_gamma_increment_weight hr hθ ht, hxy', hxy,
      dampedLaplaceProfile_polar hHom h hr hvr hvi, dampedLaplaceProfile_polar hHom h hr hvr' hvi']
    rw [Complex.ofReal_mul, mul_assoc]
    rfl
  rw [integral_polarScaleIncrement hFM hFI,
    integral_polarIncrement_in_angle_order (integrable_polarScaleIncrement hFM hFI)] at hExpected
  have hRes : (∫ θ, ∫ t, ∫ r, polarScaleIncrement F ((r, θ), t) ∂ν ∂ν ∂ξ) =
      (((2 : ℝ) ^ (1 - p) : ℝ) : ℂ) *
        ∫ θ, ∫ t, ∫ r, angularUpsilonIntegrand p z g u r θ t ∂ν ∂ν ∂ξ := by
    simp only [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := π / 2))] with θ hθ
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
    exact hPoint r θ t hr hθ ht
  rw [hRes] at hExpected
  have hΓ : (Real.Gamma p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hp).ne'
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  unfold angularUpsilonTransform
  push_cast
  calc
    _ = ((p : ℂ) / (Real.Gamma p : ℂ) ^ 2) *
        ((((2 : ℝ) ^ (1 - p) : ℝ) : ℂ) *
          ∫ θ, ∫ t, ∫ r, angularUpsilonIntegrand p z g u r θ t ∂ν ∂ν ∂ξ) := by ring
    _ = _ := by
      rw [← hExpected]
      change _ = (Real.Gamma (1 - p) : ℂ) * ∫ x, angularPairing (W x)⁻¹ u ^ (p : ℂ) ∂μ
      field_simp



/-- `s1zomegammualpha`: the Cartesian compensated kernel for any homogeneous profile. -/
def angularCartesianDifference (p : ℝ) (z : ℂ) (g : ℂ → ℂ) (u : ℂ)
    (v : (ℝ × ℝ) × ℝ) : ℂ :=
  let w : ℂ := ⟨v.1.1,v.1.2⟩
  let h := -Complex.I*z
  ((v.1.1^(p-1)*v.1.2^(p-1)*v.2^(-1-p):ℝ):ℂ)*
    (Complex.exp (-angularPairing h w - g w) -
      Complex.exp (-angularPairing h (w+(v.2:ℂ)*reflectAngle u) - g (w+(v.2:ℂ)*reflectAngle u)))

/-- `s1zomegammualpha`: the polar definition is exactly the Cartesian
compensated integral, whenever that integral is absolutely convergent. -/
theorem angularUpsilonTransform_eq_cartesian {p : ℝ} (z : ℂ) {g : ℂ → ℂ}
    (hHom : ∀ (a : ℝ), 0 < a → ∀ v : ℂ, 0 < v.re → 0 < v.im →
      g ((a:ℂ)*v) = ((a^p:ℝ):ℂ)*g v) {u : ℂ} (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im)
    (hF : Measurable (angularCartesianDifference p z g u))
    (hI : Integrable (angularCartesianDifference p z g u)
      ((positiveRadialMeasure.prod positiveRadialMeasure).prod positiveRadialMeasure)) :
    angularUpsilonTransform p z g u =
      (((p/Real.Gamma p^2:ℝ):ℂ))*∫ v, angularCartesianDifference p z g u v
        ∂(positiveRadialMeasure.prod positiveRadialMeasure).prod positiveRadialMeasure := by
  let ν := positiveRadialMeasure
  let ξ := firstQuadrantAngleMeasure
  let F := angularCartesianDifference p z g u
  let h := -Complex.I*z
  have hPoint (r θ t : ℝ) (hr : 0 < r) (hθ : θ ∈ Ioo 0 (π/2)) (ht : 0 < t) :
      polarScaleIncrement F ((r,θ),t) =
        (((2:ℝ)^(1-p):ℝ):ℂ)*angularUpsilonIntegrand p z g u r θ t := by
    let v := angularRay θ
    let v' := v+(t:ℂ)*reflectAngle u
    have hCos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
    have hSin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
    have hvr : 0 < v.re := by simpa [v,angularRay_re] using hCos
    have hvi : 0 < v.im := by simpa [v,angularRay_im] using hSin
    have hvr' : 0 < v'.re := by
      simp [v']
      exact add_pos_of_pos_of_nonneg hvr (mul_nonneg ht.le hu')
    have hvi' : 0 < v'.im := by
      simp [v']
      exact add_pos_of_pos_of_nonneg hvi (mul_nonneg ht.le hu)
    have hxy : (⟨r*Real.cos θ,r*Real.sin θ⟩:ℂ) = (r:ℂ)*v := by
      apply Complex.ext <;> simp [v,angularRay_re,angularRay_im]
    have hxy' : ((⟨r*Real.cos θ,r*Real.sin θ⟩:ℂ)+((r*t:ℝ):ℂ)*reflectAngle u) = (r:ℂ)*v' := by
      rw [hxy]
      dsimp only [v']
      rw [mul_add,Complex.ofReal_mul,mul_assoc]
    change (r^2:ℝ) • F ((r*Real.cos θ,r*Real.sin θ),r*t) = _
    unfold F angularCartesianDifference
    dsimp only
    change _ • (_ * (dampedLaplaceProfile h g _ - dampedLaplaceProfile h g _)) = _
    rw [Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,polar_gamma_increment_weight hr hθ ht,
      hxy',hxy,dampedLaplaceProfile_polar hHom h hr hvr hvi,
      dampedLaplaceProfile_polar hHom h hr hvr' hvi']
    rw [Complex.ofReal_mul,mul_assoc]
    rfl
  have hCartesian : (∫ v, F v ∂(ν.prod ν).prod ν) =
      (((2:ℝ)^(1-p):ℝ):ℂ)*∫ θ, ∫ t, ∫ r, angularUpsilonIntegrand p z g u r θ t ∂ν ∂ν ∂ξ := by
    rw [integral_polarScaleIncrement hF hI,
      integral_polarIncrement_in_angle_order (integrable_polarScaleIncrement hF hI)]
    simp only [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := π/2))] with θ hθ
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    exact hPoint r θ t hr hθ ht
  change _ = (((p/Real.Gamma p^2:ℝ):ℂ))*(∫ v, F v ∂(ν.prod ν).prod ν)
  rw [hCartesian]
  unfold angularUpsilonTransform
  push_cast
  ring

/-- `s1zomegammualpha`: at the real endpoint the reflected increment changes
only the second Cartesian coordinate, exactly as in the manuscript. -/
theorem angularCartesianDifference_at_one (p : ℝ) (z : ℂ) (g : ℂ → ℂ) (x y v : ℝ) :
    angularCartesianDifference p z g 1 ((x,y),v) =
      ((x^(p-1)*y^(p-1)*v^(-1-p):ℝ):ℂ) *
        (Complex.exp (-angularPairing (-Complex.I*z) ⟨x,y⟩ - g ⟨x,y⟩) -
          Complex.exp (-angularPairing (-Complex.I*z) ⟨x,y+v⟩ - g ⟨x,y+v⟩)) := by
  have hRefl : reflectAngle (1:ℂ) = Complex.I := by simp [reflectAngle]
  have hAdd : (⟨x,y⟩:ℂ)+(v:ℂ)*Complex.I = ⟨x,y+v⟩ := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  simp only [angularCartesianDifference,hRefl,hAdd]

end LevyProbe
