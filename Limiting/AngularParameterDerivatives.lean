module

public import Limiting.AngularWeightedBasics
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Differentiation of angular profiles in a real parameter through the complex coefficient. -/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Real

namespace LevyProbe

/-- The dependence of the angular pairing on its first argument is real-linear. -/
def angularPairingCLM (u : ℂ) : ℂ →L[ℝ] ℂ :=
  u.re • ContinuousLinearMap.id ℝ ℂ + u.im • Complex.conjCLE.toContinuousLinearMap

@[simp] theorem angularPairingCLM_apply (u z : ℂ) :
    angularPairingCLM u z = angularPairing z u := by
  change u.re • z + u.im • conj z = _
  simp only [Complex.real_smul, angularPairing]
  ring

/-- Directional derivative of the value profile in the entry coefficient. -/
def angularValueParameterDerivative (p : ℝ) (z : ℂ) (x : ℝ) (d : ℂ) : ℂ :=
  (p : ℂ) * angularPairing z (normalizedAngularDirection x) ^ ((p - 1 : ℝ) : ℂ) *
    angularPairing d (normalizedAngularDirection x)

/-- Directional derivative of the weighted angular derivative in the entry coefficient. -/
def angularWeightedParameterDerivative (p r : ℝ) (z : ℂ) (x : ℝ) (d : ℂ) : ℂ :=
  let A := angularPairing z (normalizedAngularDirection x)
  ((angularCenterWeight x ^ r : ℝ) : ℂ) *
    (((2 * p * d.im : ℝ) : ℂ) * Complex.I * A ^ ((p - 1 : ℝ) : ℂ) +
      ((2 * p * z.im : ℝ) : ℂ) * Complex.I * angularValueParameterDerivative (p - 1) z x d)

theorem hasDerivAt_angularPowerProfile_parameter {p x t : ℝ} {Z : ℝ → ℂ} {d : ℂ}
    (hZ : HasDerivAt Z d t)
    (hA : angularPairing (Z t) (normalizedAngularDirection x) ∈ Complex.slitPlane) :
    HasDerivAt (fun s => angularPowerProfile p (Z s) x)
      (angularValueParameterDerivative p (Z t) x d) t := by
  let u := normalizedAngularDirection x
  have hCLM := (angularPairingCLM u).hasFDerivAt.comp_hasDerivAt t hZ
  have hL : HasDerivAt (fun s => angularPairing (Z s) u) (angularPairing d u) t := by simpa only [Function.comp_def, angularPairingCLM_apply] using hCLM
  have hP := (Complex.hasStrictDerivAt_cpow_const (c := (p : ℂ)) hA).hasDerivAt.complexToReal_fderiv
  have h := hP.comp_hasDerivAt t hL
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul] at h
  change HasDerivAt ((fun a : ℂ => a ^ (p : ℂ)) ∘ fun s => angularPairing (Z s) u) _ t
  apply h.congr_deriv
  simp only [angularValueParameterDerivative, u, Complex.ofReal_sub, Complex.ofReal_one]

theorem hasDerivAt_angularWeightedPowerDerivative_parameter {p r x t : ℝ} {Z : ℝ → ℂ} {d : ℂ}
    (hZ : HasDerivAt Z d t)
    (hA : angularPairing (Z t) (normalizedAngularDirection x) ∈ Complex.slitPlane) :
    HasDerivAt (fun s => angularWeightedPowerDerivative p r (Z s) x)
      (angularWeightedParameterDerivative p r (Z t) x d) t := by
  have hI : HasDerivAt (fun s => (Z s).im) d.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hZ
  have hCoef := ((hI.const_mul (2 * p)).ofReal_comp).mul_const Complex.I
  have hP := hasDerivAt_angularPowerProfile_parameter (p := p - 1) hZ hA
  have h := (hCoef.mul hP).const_mul ((angularCenterWeight x ^ r : ℝ) : ℂ)
  apply h.congr_deriv
  unfold angularWeightedParameterDerivative angularPowerProfile
  ring

end LevyProbe
