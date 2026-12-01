module

public import Gaussian.DeformedShiftT2DiagonalKernel
public import Gaussian.DeformedShiftVarianceContourKernel

/-! The two reference Wick contractions give the physical T2 contour derivative. -/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators Topology

namespace LevyProbe

/-- The normalized T2 pair after replacing both pole denominators, the
scalar response, and the minor-phase mean by their free reference
values. This is the site-ordered sum with its original two contractions. -/
def deformedShiftT2ReferenceWick {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (z q ψ : ℂ) : ℂ :=
  let m := deformedFreeStieltjesComplex u t
  let A (v : ℂ) (i : Fin n) := v-(symmetricFill u i i:ℂ)+(t:ℂ)*m v
  let S := 1-(t:ℂ)*deformedShiftSubordinatePoleSquareMean u t z
  let D := deformedShiftFreeDividedDifference u t z
  ((n:ℂ)⁻¹*∑ i, ((A z i)⁻¹)^2/S*
    (-(A q i)⁻¹*(2*(t:ℂ)^2*deriv D q)+
      ((A q i)⁻¹)^2*(1+(t:ℂ)*deriv m q)*(2*(t:ℂ)^2*D q+2*(t:ℂ))))*ψ

/-- The normalized free Wick terms equal twice the derivative of the
physical contour primitive times the common phase. The filled
difference quotient and the ordinary quotient have the same local
derivative off the diagonal in either half-plane. -/
theorem deformedShiftT2ReferenceWick_eq_deriv
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) {z q : ℂ}
    (hz : z.im ≠ 0) (hq : q.im ≠ 0) (hne : z ≠ q) (ψ : ℂ) :
    deformedShiftT2ReferenceWick u t z q ψ =
      2*ψ*deriv (deformedShiftVarianceContourPrimitive u t z) q := by
  let m := deformedFreeStieltjesComplex u t
  let D := deformedShiftFreeDividedDifference u t z
  let F (v : ℂ) := (m z-m v)/(z-v)
  let A (v : ℂ) (i : Fin n) := v-(symmetricFill u i i:ℂ)+(t:ℂ)*m v
  let S := 1-(t:ℂ)*deformedShiftSubordinatePoleSquareMean u t z
  let B := deformedShiftSubordinateProductTrace u t
  let P (v : ℂ) := ((t:ℂ)^2*F v+t)*deriv (fun w => B w v) z
  have hDF : D =ᶠ[𝓝 q] F := (eventually_ne_nhds hne.symm).mono fun v hv =>
    deformedShiftFreeDividedDifference_of_ne u t hv.symm
  have hP : deformedShiftVarianceContourPrimitive u t z =ᶠ[𝓝 q] P :=
    hDF.mono fun v hv => by
      change ((t:ℂ)^2*D v+t)*deriv (fun w => B w v) z =
        ((t:ℂ)^2*F v+t)*deriv (fun w => B w v) z
      rw [hv]
  have hAt : D q = F q := deformedShiftFreeDividedDifference_of_ne u t hne
  have hDer : deriv D q = deriv F q := hDF.deriv_eq
  let w (i : Fin n) := ((A z i)⁻¹)^2/S*
    (-(A q i)⁻¹*((t:ℂ)^2*deriv F q)+
      ((A q i)⁻¹)^2*(1+(t:ℂ)*deriv m q)*((t:ℂ)^2*F q+t))
  have hTerm (i : Fin n) : ((A z i)⁻¹)^2/S*
      (-(A q i)⁻¹*(2*(t:ℂ)^2*deriv D q)+
        ((A q i)⁻¹)^2*(1+(t:ℂ)*deriv m q)*(2*(t:ℂ)^2*D q+2*(t:ℂ))) = 2*w i := by
    rw [hAt,hDer]
    unfold w
    ring
  have hW : (n:ℂ)⁻¹*∑ i, w i = deriv P q := deformedShiftT2_diagonalKernel_eq_deriv hn u hu ht hz hq hne
  change ((n:ℂ)⁻¹*∑ i, ((A z i)⁻¹)^2/S*
    (-(A q i)⁻¹*(2*(t:ℂ)^2*deriv D q)+
      ((A q i)⁻¹)^2*(1+(t:ℂ)*deriv m q)*(2*(t:ℂ)^2*D q+2*(t:ℂ))))*ψ = _
  simp_rw [hTerm]
  rw [← Finset.mul_sum, hP.deriv_eq, ← hW]
  ring

/-- The coefficient outside the normalized site sum gives the original
T2 contour factor after the two Wick contractions are combined. -/
theorem deformedShiftT2ReferenceWick_contour_factor_eq
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) {z q : ℂ}
    (hz : z.im ≠ 0) (hq : q.im ≠ 0) (hne : z ≠ q) (s : ℝ) (ψ : ℂ) :
    (Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*deformedShiftT2ReferenceWick u t z q ψ =
      (Complex.I*(s:ℂ)/(Real.pi:ℂ))*ψ*deriv (deformedShiftVarianceContourPrimitive u t z) q := by
  rw [deformedShiftT2ReferenceWick_eq_deriv hn u hu ht hz hq hne]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

end LevyProbe
