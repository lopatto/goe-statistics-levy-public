module

public import Limiting.AngularInverseTransform
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The value and weighted angular derivative of the homogeneous principal-power profile. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace LevyProbe

/-- A first-quadrant direction with coordinate sum one. -/
def normalizedAngularDirection (x : ℝ) : ℂ := ⟨x, 1 - x⟩

/-- The normalized value profile of the angular power on the segment. -/
def angularPowerProfile (p : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  angularPairing z (normalizedAngularDirection x) ^ (p : ℂ)

theorem angularPairing_normalizedAngularDirection (z : ℂ) (x : ℝ) :
    angularPairing z (normalizedAngularDirection x) =
      (z.re : ℂ) + Complex.I * ((z.im * (2 * x - 1) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [angularPairing_re]
    simp [normalizedAngularDirection]
  · rw [angularPairing_im]
    simp only [normalizedAngularDirection, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im,
      Complex.ofReal_re, zero_add]
    ring

theorem re_angularPairing_normalizedAngularDirection (z : ℂ) (x : ℝ) :
    (angularPairing z (normalizedAngularDirection x)).re = z.re := by
  rw [angularPairing_normalizedAngularDirection]
  simp

theorem im_angularPairing_normalizedAngularDirection (z : ℂ) (x : ℝ) :
    (angularPairing z (normalizedAngularDirection x)).im = z.im * (2 * x - 1) := by
  rw [angularPairing_normalizedAngularDirection]
  simp

theorem continuous_angularPairing_normalizedAngularDirection (z : ℂ) :
    Continuous (fun x => angularPairing z (normalizedAngularDirection x)) := by
  simp_rw [angularPairing_normalizedAngularDirection]
  fun_prop

theorem slitPlane_of_re_nonneg_of_ne_zero {z : ℂ} (hz : 0 ≤ z.re) (h₀ : z ≠ 0) :
    z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  rcases hz.lt_or_eq with hr | hr
  · exact Or.inl hr
  · exact Or.inr (fun hi => h₀ (Complex.ext (by simpa using hr.symm) (by simpa using hi)))

/-- The homogeneous value profile is continuous including the purely imaginary boundary. -/
theorem continuous_angularPowerProfile {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : 0 ≤ z.re) :
    Continuous (angularPowerProfile p z) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (Complex.continuousAt_cpow_const_of_re_pos
    (Or.inl (by simpa only [re_angularPairing_normalizedAngularDirection] using hz))
    (by simpa using hp)).comp (continuous_angularPairing_normalizedAngularDirection z).continuousAt

/-- Centered angular coordinate; its absolute value vanishes at the middle of the segment. -/
def angularCenterWeight (x : ℝ) : ℝ := |2 * x - 1|

theorem angularCenterWeight_le_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    angularCenterWeight x ≤ 1 := by
  unfold angularCenterWeight
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem norm_angularPairing_normalizedAngularDirection_ge (z : ℂ) {x : ℝ}
    (hx : angularCenterWeight x ≤ 1) :
    ‖z‖ * angularCenterWeight x ≤ ‖angularPairing z (normalizedAngularDirection x)‖ := by
  let a := angularCenterWeight x
  let w := angularPairing z (normalizedAngularDirection x)
  have ha : 0 ≤ a := abs_nonneg _
  have hSquare : a ^ 2 = (2 * x - 1) ^ 2 := by unfold a angularCenterWeight; exact sq_abs _
  have hSq : (‖z‖ * a) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [w, re_angularPairing_normalizedAngularDirection, im_angularPairing_normalizedAngularDirection]
    have hOne : 0 ≤ 1 - a ^ 2 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hx)]
    have hEq : z.im * (2 * x - 1) * (z.im * (2 * x - 1)) = z.im ^ 2 * a ^ 2 := by
      rw [hSquare]
      ring
    rw [hEq]
    nlinarith [mul_nonneg (sq_nonneg z.re) hOne]
  exact (sq_le_sq₀ (mul_nonneg (norm_nonneg z) ha) (norm_nonneg w)).mp hSq

/-- The unweighted derivative in the normalized coordinate. -/
def angularPowerDerivative (p : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ((2 * p * z.im : ℝ) : ℂ) * Complex.I *
    angularPairing z (normalizedAngularDirection x) ^ ((p - 1 : ℝ) : ℂ)

/-- The differentiated profile with its singularity compensated by the center weight. -/
def angularWeightedPowerDerivative (p r : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ((angularCenterWeight x ^ r : ℝ) : ℂ) * angularPowerDerivative p z x

/-- Off the possible vanishing point of the pair, the explicit derivative is the real derivative. -/
theorem hasDerivAt_angularPowerProfile {p : ℝ} {z : ℂ} {x : ℝ}
    (hz : 0 ≤ z.re) (hw : angularPairing z (normalizedAngularDirection x) ≠ 0) :
    HasDerivAt (angularPowerProfile p z) (angularPowerDerivative p z x) x := by
  let L (t : ℝ) := (z.re : ℂ) + Complex.I * ((z.im * (2 * t - 1) : ℝ) : ℂ)
  have hL : HasDerivAt L (Complex.I * ((z.im * 2 : ℝ) : ℂ)) x := by
    have h := (((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 1).const_mul z.im
    simpa only [L, id_eq, mul_one] using (h.ofReal_comp.const_mul Complex.I).const_add (z.re : ℂ)
  have hSlit : L x ∈ Complex.slitPlane := by
    rw [show L x = angularPairing z (normalizedAngularDirection x) from
      (angularPairing_normalizedAngularDirection z x).symm]
    exact slitPlane_of_re_nonneg_of_ne_zero (by simpa only [re_angularPairing_normalizedAngularDirection]) hw
  have hP := (Complex.hasStrictDerivAt_cpow_const (c := (p : ℂ)) hSlit).hasDerivAt.complexToReal_fderiv
  have h := hP.comp_hasDerivAt x hL
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul] at h
  have hArg : angularPowerProfile p z = (fun w : ℂ => w ^ (p : ℂ)) ∘ L := by
    funext t
    simp only [angularPowerProfile, L, Function.comp_apply, angularPairing_normalizedAngularDirection]
  rw [hArg]
  apply h.congr_deriv
  unfold angularPowerDerivative
  simp only [L, angularPairing_normalizedAngularDirection]
  push_cast
  ring

/-- The derivative vanishes continuously at the singular center when the weighted exponent is positive. -/
theorem norm_angularWeightedPowerDerivative_le {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : 0 < r) (hs : 0 < r + p - 1) (z : ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖angularWeightedPowerDerivative p r z x‖ ≤
      (2 * p * ‖z‖ ^ p) * angularCenterWeight x ^ (r + p - 1) := by
  by_cases hz : z = 0
  · simp [angularWeightedPowerDerivative, angularPowerDerivative, hz, Real.zero_rpow hp.ne']
  by_cases h₀ : angularCenterWeight x = 0
  · simp [angularWeightedPowerDerivative, h₀, Real.zero_rpow hr.ne', Real.zero_rpow hs.ne']
  let a := angularCenterWeight x
  let w := angularPairing z (normalizedAngularDirection x)
  have ha : 0 < a := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h₀)
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hL := norm_angularPairing_normalizedAngularDirection_ge z (angularCenterWeight_le_one hx)
  have hP := Real.rpow_le_rpow_of_nonpos (mul_pos hn ha) hL (sub_nonpos.mpr hp₁.le)
  have hnp : 0 ≤ p := hp.le
  unfold angularWeightedPowerDerivative angularPowerDerivative
  change ‖((a ^ r : ℝ) : ℂ) * (((2 * p * z.im : ℝ) : ℂ) * Complex.I * w ^ ((p - 1 : ℝ) : ℂ))‖ ≤ _
  simp only [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg ha.le r), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num), abs_of_nonneg hnp,
    Complex.norm_I, mul_one, Complex.norm_cpow_real]
  change a ^ r * (2 * p * |z.im| * ‖w‖ ^ (p - 1)) ≤ 2 * p * ‖z‖ ^ p * a ^ (r + p - 1)
  calc
    _ ≤ a ^ r * (2 * p * ‖z‖ * (‖z‖ * a) ^ (p - 1)) := by
      gcongr
      exact Complex.abs_im_le_norm z
    _ = _ := by
      rw [Real.mul_rpow hn.le ha.le]
      calc
        _ = 2 * p * (‖z‖ * ‖z‖ ^ (p - 1)) * (a ^ r * a ^ (p - 1)) := by ring
        _ = _ := by
          rw [← Real.rpow_add ha, show r + (p - 1) = r + p - 1 by ring]
          have hZ : ‖z‖ * ‖z‖ ^ (p - 1) = ‖z‖ ^ p := by
            calc
              _ = ‖z‖ ^ (1 : ℝ) * ‖z‖ ^ (p - 1) := by rw [Real.rpow_one]
              _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring
          rw [hZ]

end LevyProbe
