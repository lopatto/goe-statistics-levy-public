module

public import Gaussian.ActualInterpolationResolventBound
public import Gaussian.CentralWeightedDensityProfile

/-! The exact physical displacement and density bound the actual interpolating pole moments. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The interpolation density and its displacement-weighted analogue
produce a height-uniform second pole bound at the source time scale. -/
theorem norm_interpolationBaseLabelMeasure_weightedSquaredResolvent_le_of_label_derivatives
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ transport weight : ℝ → ℝ} (hTransport : Measurable transport) (hWeight : Measurable weight)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hSame : EqOn transport ψ (Icc (lo : ℝ) (hi : ℝ)))
    {t c C B₁ B₂ D D₁ D₂ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hc : 0 < c) (hD : 0 ≤ D)
    (hψ : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), DifferentiableAt ℝ ψ x ∧
      DifferentiableAt ℝ (deriv ψ) x ∧ DifferentiableAt ℝ (deriv (deriv ψ)) x ∧
      deriv ψ x ∈ Icc (c/(n : ℝ)) (C/(n : ℝ)) ∧
      |deriv (deriv ψ) x| ≤ B₁/((n : ℝ)^2*t) ∧
      |deriv (deriv (deriv ψ)) x| ≤ B₂/((n : ℝ)^3*t^2))
    (hWt : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), DifferentiableAt ℝ weight x ∧
      DifferentiableAt ℝ (deriv weight) x ∧ |weight x| ≤ D ∧
      |deriv weight x| ≤ D₁/(n : ℝ) ∧ |deriv (deriv weight) x| ≤ D₂/((n : ℝ)^2*t))
    (hW : ∀ᵐ x ∂(interpolationBaseLabelMeasure p lo hi), |weight x| ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ (w : ℂ) (U : ℝ), 0 < w.im →
      Icc (w.re-t) (w.re+t) ⊆ Ioo (ψ lo) (ψ hi) →
      (∀ i : Fin n, i ∉ Icc lo hi → transport i ∉ Icc (w.re-t) (w.re+t)) →
      (spectralMeasureStieltjes ((interpolationBaseLabelMeasure p lo hi).map transport)
        ⟨w.re,t⟩).im ≤ U →
      ‖∫ x, (weight x : ℂ)*(spectralCauchyKernel w (transport x))^2
        ∂(interpolationBaseLabelMeasure p lo hi)‖ ≤ (A+2*D*U)/t) ∧
      A = (Real.pi+6)*max 0 (max (c⁻¹*D) (max
        ((B₁/c^3)*D+c⁻¹*(D₁/c))
        (((3*B₁^2+C*B₂)/c^5)*D+2*(B₁/c^3)*(D₁/c)+c⁻¹*((D₂*C+D₁*B₁)/c^3)))) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt lo.isLt)
  have hℝ : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h.le
  obtain ⟨A,hA,hProfile,hExact⟩ := centralWeightedDensityProfile_derivative_bounds
    hℝ hC hS hN ht ht₁ hc hψ hWt
  have hDiff (x : ℝ) (hx : x ∈ Ioo (lo : ℝ) (hi : ℝ)) : HasDerivAt ψ (deriv ψ x) x :=
    (hψ x hx).1.hasDerivAt
  have hPos (x : ℝ) (hx : x ∈ Ioo (lo : ℝ) (hi : ℝ)) : 0 < deriv ψ x :=
    (div_pos hc hN).trans_le (hψ x hx).2.2.2.1.1
  refine ⟨(Real.pi+6)*A,by positivity,?_,congrArg _ hExact⟩
  intro w U hw hWindow hOuter hAnchor
  have hBound := norm_interpolationBaseLabelMeasure_weightedSquaredResolvent_le hp₀ hp₁ h.le
    hTransport hWeight hC hS hSame hDiff hPos hw ht hD hA hWindow hOuter hW hAnchor
      (fun E hE => hProfile E (hWindow hE))
  exact hBound.trans_eq (by ring)

/-- The extension changes a label weight only outside the central open label interval. -/
theorem interpolationExtendedPath_weight_derivativeData
    {n : ℕ} {lo hi : Fin n} {weight : ℝ → ℝ} {d : Fin n → ℝ} {t D D₁ D₂ : ℝ}
    (hWt : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), DifferentiableAt ℝ weight x ∧
      DifferentiableAt ℝ (deriv weight) x ∧ |weight x| ≤ D ∧
      |deriv weight x| ≤ D₁/(n : ℝ) ∧ |deriv (deriv weight) x| ≤ D₂/((n : ℝ)^2*t)) :
    let χ := interpolationExtendedPath lo hi weight d
    ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), DifferentiableAt ℝ χ x ∧
      DifferentiableAt ℝ (deriv χ) x ∧ |χ x| ≤ D ∧
      |deriv χ x| ≤ D₁/(n : ℝ) ∧ |deriv (deriv χ) x| ≤ D₂/((n : ℝ)^2*t) := by
  intro χ x hx
  let J := Ioo (lo : ℝ) (hi : ℝ)
  have hEq (y : ℝ) (hy : y ∈ J) : χ y = weight y :=
    interpolationExtendedPath_of_mem weight d (Ioo_subset_Icc_self hy)
  have hFun (y : ℝ) (hy : y ∈ J) : χ =ᶠ[𝓝 y] weight :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) hEq
  have hEq' (y : ℝ) (hy : y ∈ J) : deriv χ y = deriv weight y := (hFun y hy).deriv_eq
  have hFun' : deriv χ =ᶠ[𝓝 x] deriv weight :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) hEq'
  obtain ⟨hDif,hDif',hD,hOne,hTwo⟩ := hWt x hx
  exact ⟨hDif.congr_of_eventuallyEq (hFun x hx),hDif'.congr_of_eventuallyEq hFun',
    (hEq x hx).symm ▸ hD,(hEq' x hx).symm ▸ hOne,hFun'.deriv_eq.symm ▸ hTwo⟩

end LevyProbe
