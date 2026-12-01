module

public import Gaussian.DeformedRowConcentration
import TauCeti.Analysis.Matrix.Resolvent.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Exact two-height trace and spectral derivative identities for the true principal minor. -/

@[expose] public section

noncomputable section

open Filter Matrix
open scoped Matrix.Norms.L2Operator Topology

namespace LevyProbe

/-- First resolvent identity in the actual principal minor. -/
theorem minorResolvent_sub_eq_smul_mul {n : ℕ} (w : UpperEntries n) (i : Fin n)
    {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) :
    minorResolvent w i z.re z.im - minorResolvent w i z'.re z'.im =
      (z-z') • (minorResolvent w i z.re z.im * minorResolvent w i z'.re z'.im) := by
  let e : {j : Fin n // j ≠ i} → Fin n := Subtype.val
  let A := (complexifiedMatrix w).submatrix e e
  have hA := (complexifiedMatrix_isHermitian w).submatrix e
  have hp (q : ℂ) : minorResolvent w i q.re q.im = (A-q • 1)⁻¹ := by
    unfold minorResolvent A
    rw [Complex.re_add_im]
  rw [hp, hp]
  exact hA.inv_sub_smul_one_sub_inv_sub_smul_one_eq hz hz'

/-- The normalized product trace is the divided difference at two distinct
spectral parameters, before any local-law replacement. -/
theorem normalizedMinorResolvent_productTrace_eq_dividedDifference {n : ℕ}
    (w : UpperEntries n) (i : Fin n) {z z' : ℂ}
    (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z') :
    (minorResolvent w i z.re z.im * minorResolvent w i z'.re z'.im).trace/(n : ℂ) =
      (normalizedMinorResolventTrace w i z.re z.im-normalizedMinorResolventTrace w i z'.re z'.im)/(z-z') := by
  have h := congrArg Matrix.trace (minorResolvent_sub_eq_smul_mul w i hz hz')
  rw [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul] at h
  rw [normalizedMinorResolventTrace,normalizedMinorResolventTrace,← sub_div,h,mul_div_assoc,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]

private theorem minorResolvent_eq_neg_resolvent {n : ℕ} (w : UpperEntries n) (i : Fin n)
    {z : ℂ} (hz : z.im ≠ 0) :
    let A := (complexifiedMatrix w).submatrix (fun j : {j : Fin n // j ≠ i} => j.val) Subtype.val
    minorResolvent w i z.re z.im = -resolvent A z := by
  intro A
  have hA : A.IsHermitian := (complexifiedMatrix_isHermitian w).submatrix Subtype.val
  have hU := hA.isUnit_sub_smul_one_of_im_ne_zero hz
  have hDet := (Matrix.isUnit_iff_isUnit_det _).1 hU
  have hI : (z • 1-A)⁻¹ = -(A-z • 1)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← neg_sub, neg_mul_neg, Matrix.mul_nonsing_inv _ hDet]
  have hSpec : resolvent A z = (z • 1-A)⁻¹ := by
    rw [resolvent, Algebra.algebraMap_eq_smul_one, Matrix.nonsing_inv_eq_ringInverse]
  change ((A-((z.re : ℂ)+(z.im : ℂ)*Complex.I) • 1)⁻¹) = _
  rw [Complex.re_add_im,hSpec,hI,neg_neg]

/-- The complex derivative of the true cavity resolvent is its square at every nonreal height. -/
theorem hasDerivAt_minorResolvent_complex {n : ℕ} (w : UpperEntries n) (i : Fin n)
    {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (fun v : ℂ => minorResolvent w i v.re v.im)
      (minorResolvent w i z.re z.im * minorResolvent w i z.re z.im) z := by
  let e : {j : Fin n // j ≠ i} → Fin n := Subtype.val
  let A := (complexifiedMatrix w).submatrix e e
  have hA : A.IsHermitian := (complexifiedMatrix_isHermitian w).submatrix e
  have hNot := hA.notMem_spectrum_of_im_ne_zero hz
  change ¬¬z ∈ resolventSet ℂ A at hNot
  have hR₀ : HasDerivAt (resolvent A) (-(resolvent A z)^2) z :=
    spectrum.hasDerivAt_resolvent_const_left (not_not.mp hNot)
  have hR := hR₀.neg
  have hF : ∀ᶠ v : ℂ in 𝓝 z, v.im ≠ 0 := by
    have ho : IsOpen {v : ℂ | v.im ≠ 0} := Complex.continuous_im.isOpen_preimage _ isClosed_singleton.isOpen_compl
    exact ho.mem_nhds hz
  have hEq : (fun v : ℂ => -resolvent A v) =ᶠ[𝓝 z] fun v => minorResolvent w i v.re v.im :=
    hF.mono fun v hv => (minorResolvent_eq_neg_resolvent w i hv).symm
  have h := hR.congr_of_eventuallyEq hEq.symm
  rw [minorResolvent_eq_neg_resolvent w i hz, neg_mul_neg, ← pow_two]
  simpa only [neg_neg] using h

/-- The normalized trace derivative is the normalized trace of the square. -/
theorem hasDerivAt_normalizedMinorResolventTrace_complex {n : ℕ} (w : UpperEntries n) (i : Fin n)
    {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (fun v : ℂ => normalizedMinorResolventTrace w i v.re v.im)
      ((minorResolvent w i z.re z.im * minorResolvent w i z.re z.im).trace/(n : ℂ)) z := by
  let J := {j : Fin n // j ≠ i}
  let L : Matrix J J ℂ →L[ℂ] ℂ := (Matrix.traceLinearMap J ℂ ℂ).toContinuousLinearMap
  exact (L.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_minorResolvent_complex w i hz)).div_const _

/-- The cross-height Wick contraction with a squared second resolvent is the
spectral derivative of the cavity divided difference. -/
theorem hasDerivAt_minorResolvent_dividedDifference {n : ℕ} (w : UpperEntries n) (i : Fin n)
    {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) (hne : z ≠ z') :
    HasDerivAt (fun v : ℂ => (normalizedMinorResolventTrace w i z.re z.im-
      normalizedMinorResolventTrace w i v.re v.im)/(z-v))
      ((minorResolvent w i z.re z.im * (minorResolvent w i z'.re z'.im *
        minorResolvent w i z'.re z'.im)).trace/(n : ℂ)) z' := by
  let J := {j : Fin n // j ≠ i}
  let G (v : ℂ) : Matrix J J ℂ := minorResolvent w i v.re v.im
  let L : Matrix J J ℂ →L[ℂ] ℂ := (Matrix.traceLinearMap J ℂ ℂ).toContinuousLinearMap
  have hG := (hasDerivAt_minorResolvent_complex w i hz').const_mul (G z)
  have h := (L.hasFDerivAt.comp_hasDerivAt z' hG).div_const (n : ℂ)
  have hF₁ : ∀ᶠ v : ℂ in 𝓝 z', v.im ≠ 0 := by
    have ho : IsOpen {v : ℂ | v.im ≠ 0} := Complex.continuous_im.isOpen_preimage _ isClosed_singleton.isOpen_compl
    exact ho.mem_nhds hz'
  have hF₂ : ∀ᶠ v : ℂ in 𝓝 z', z ≠ v := by
    have ho : IsOpen (({z} : Set ℂ)ᶜ) := isClosed_singleton.isOpen_compl
    have hMem : ∀ᶠ v : ℂ in 𝓝 z', v ≠ z :=
      ho.mem_nhds (show z' ∈ ({z} : Set ℂ)ᶜ from Ne.symm hne)
    exact hMem.mono (fun _ h => Ne.symm h)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hF₁,hF₂] with v hv hne'
  exact (normalizedMinorResolvent_productTrace_eq_dividedDifference w i hz hv hne').symm

end LevyProbe
