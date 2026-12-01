module

public import Gaussian.QuantileInterpolationSlope

/-! Derivatives of the density transported through an inverse label map. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The density of a scaled label law after the inverse change of variables. -/
def inverseTransportDensity (mass : ℝ) (slope inverse : ℝ → ℝ) (E : ℝ) : ℝ :=
  mass/slope (inverse E)

/-- The first derivative, in terms of the forward slope and its derivative. -/
def inverseTransportDensityFirst (mass scale : ℝ) (slope slope' inverse : ℝ → ℝ) (E : ℝ) : ℝ :=
  -(mass*scale)*slope' (inverse E)/(slope (inverse E))^3

/-- The second derivative, in terms of the forward slope and its next two derivatives. -/
def inverseTransportDensitySecond (mass scale : ℝ)
    (slope slope' slope'' inverse : ℝ → ℝ) (E : ℝ) : ℝ :=
  mass*scale^2*(3*(slope' (inverse E))^2-slope (inverse E)*slope'' (inverse E))/
    (slope (inverse E))^5

theorem hasDerivAt_inverseTransportDensity {mass scale E : ℝ}
    {slope slope' inverse : ℝ → ℝ} (h₀ : slope (inverse E) ≠ 0)
    (hI : HasDerivAt inverse (scale/slope (inverse E)) E)
    (hS : HasDerivAt slope (slope' (inverse E)) (inverse E)) :
    HasDerivAt (inverseTransportDensity mass slope inverse)
      (inverseTransportDensityFirst mass scale slope slope' inverse E) E := by
  have h := ((hS.comp E hI).inv h₀).const_mul mass
  convert h using 1
  · funext x
    simp only [inverseTransportDensity,div_eq_mul_inv,Pi.inv_apply,Function.comp_apply]
  unfold inverseTransportDensityFirst
  simp only [Function.comp_apply,Pi.pow_apply]
  field_simp [h₀] <;> ring

theorem hasDerivAt_inverseTransportDensityFirst {mass scale E : ℝ}
    {slope slope' slope'' inverse : ℝ → ℝ} (h₀ : slope (inverse E) ≠ 0)
    (hI : HasDerivAt inverse (scale/slope (inverse E)) E)
    (hS : HasDerivAt slope (slope' (inverse E)) (inverse E))
    (hS' : HasDerivAt slope' (slope'' (inverse E)) (inverse E)) :
    HasDerivAt (inverseTransportDensityFirst mass scale slope slope' inverse)
      (inverseTransportDensitySecond mass scale slope slope' slope'' inverse E) E := by
  have hNum := (hS'.comp E hI).const_mul (-(mass*scale))
  have hDen := (hS.comp E hI).pow 3
  have h := hNum.div hDen (pow_ne_zero 3 h₀)
  convert h using 1
  · funext x
    simp only [inverseTransportDensityFirst,Pi.div_apply,Pi.pow_apply,Function.comp_apply]
  unfold inverseTransportDensitySecond
  simp only [Pi.pow_apply,Function.comp_apply,Nat.cast_ofNat,show (3 : ℕ)-1=2 by decide]
  field_simp [h₀] <;> ring

/-- On an open label window where the inverse slope has the reciprocal
form, these formulas give the actual second and third derivatives of the inverse. -/
theorem hasDerivAt_deriv_inverseTransport
    {scale E : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hE : E ∈ J)
    {slope slope' inverse : ℝ → ℝ}
    (h₀ : slope (inverse E) ≠ 0)
    (hI : ∀ x ∈ J, HasDerivAt inverse (inverseTransportDensity scale slope inverse x) x)
    (hS : HasDerivAt slope (slope' (inverse E)) (inverse E)) :
    HasDerivAt (deriv inverse) (inverseTransportDensityFirst scale scale slope slope' inverse E) E := by
  have h := hasDerivAt_inverseTransportDensity (mass := scale) h₀ (hI E hE) hS
  apply h.congr_of_eventuallyEq
  exact Filter.mem_of_superset (hJ.mem_nhds hE) fun x hx => (hI x hx).deriv

theorem hasDerivAt_deriv_deriv_inverseTransport
    {scale E : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hE : E ∈ J)
    {slope slope' slope'' inverse : ℝ → ℝ}
    (h₀ : ∀ x ∈ J, slope (inverse x) ≠ 0)
    (hI : ∀ x ∈ J, HasDerivAt inverse (inverseTransportDensity scale slope inverse x) x)
    (hS : ∀ x ∈ J, HasDerivAt slope (slope' (inverse x)) (inverse x))
    (hS' : HasDerivAt slope' (slope'' (inverse E)) (inverse E)) :
    HasDerivAt (deriv (deriv inverse))
      (inverseTransportDensitySecond scale scale slope slope' slope'' inverse E) E := by
  have h := hasDerivAt_inverseTransportDensityFirst (mass := scale)
    (h₀ E hE) (hI E hE) (hS E hE) hS'
  apply h.congr_of_eventuallyEq
  exact Filter.mem_of_superset (hJ.mem_nhds hE) fun x hx =>
    (hasDerivAt_deriv_inverseTransport hJ hx (h₀ x hx) hI (hS x hx)).deriv

end LevyProbe
