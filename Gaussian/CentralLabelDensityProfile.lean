module

public import Gaussian.CentralLabelInverseGeometry
public import Gaussian.InverseTransportDensityBounds

/-! The actual smooth density transported through the central inverse-label map. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The continuous central density is (1/N) times the derivative of the
inverse label map, and its first two derivatives have the source scales. -/
theorem centralLabelDensity_derivative_bounds
    {lo hi : ℝ} (h : lo ≤ hi) {ψ : ℝ → ℝ}
    (hC : ContinuousOn ψ (Icc lo hi)) (hS : StrictMonoOn ψ (Icc lo hi))
    {N t c C B₁ B₂ : ℝ} (hN : 0 < N) (ht : 0 < t) (hc : 0 < c)
    (hψ : ∀ x ∈ Ioo lo hi, DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (deriv ψ) x ∧
      DifferentiableAt ℝ (deriv (deriv ψ)) x ∧ deriv ψ x ∈ Icc (c/N) (C/N) ∧
      |deriv (deriv ψ) x| ≤ B₁/(N^2*t) ∧
      |deriv (deriv (deriv ψ)) x| ≤ B₂/(N^3*t^2)) :
    let q := classicalSpectralLocation (clampedCentralLabel lo hi h ψ)
    let ρ := inverseTransportDensity N⁻¹ (deriv ψ) q
    ∀ E ∈ Ioo (ψ lo) (ψ hi),
      ρ E ∈ Icc (1/C) (1/c) ∧ DifferentiableAt ℝ ρ E ∧
      DifferentiableAt ℝ (deriv ρ) E ∧ |deriv ρ E| ≤ B₁/(c^3*t) ∧
      |deriv (deriv ρ) E| ≤ (3*B₁^2+C*B₂)/(c^5*t^2) := by
  intro q ρ E he
  let J := Ioo (ψ lo) (ψ hi)
  let d := deriv ψ
  let d' := deriv d
  let d'' := deriv d'
  have hw (x : ℝ) (hx : x ∈ J) : q x ∈ Ioo lo hi :=
    (inverseCentralLabel_mem_and_eq h hC hS hx).1
  have hPos (x : ℝ) (hx : x ∈ Ioo lo hi) : 0 < d x :=
    (div_pos hc hN).trans_le (hψ x hx).2.2.2.1.1
  have hInv (x : ℝ) (hx : x ∈ J) : HasDerivAt q (1/d (q x)) x := by
    simpa only [one_div] using hasDerivAt_inverseCentralLabel h hC hS hx
      (fun y hy => (hψ y hy).1.hasDerivAt) hPos
  have hFirst (x : ℝ) (hx : x ∈ J) :
      HasDerivAt ρ (inverseTransportDensityFirst N⁻¹ 1 d d' q x) x :=
    hasDerivAt_inverseTransportDensity (hPos _ (hw x hx)).ne' (hInv x hx)
      (hψ _ (hw x hx)).2.1.hasDerivAt
  have hSecond₀ := hasDerivAt_inverseTransportDensityFirst (mass := N⁻¹)
    (hPos _ (hw E he)).ne' (hInv E he) (hψ _ (hw E he)).2.1.hasDerivAt
    (hψ _ (hw E he)).2.2.1.hasDerivAt
  have hSecond : HasDerivAt (deriv ρ) (inverseTransportDensitySecond N⁻¹ 1 d d' d'' q E) E :=
    hSecond₀.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds he)
      (fun x hx => (hFirst x hx).deriv))
  have hh := hψ _ (hw E he)
  have hBounds := inverseInterpolatedDensity_derivative_scales hN ht hc
    hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2
  refine ⟨hBounds.1,(hFirst E he).differentiableAt,hSecond.differentiableAt,?_,?_⟩
  · rw [(hFirst E he).deriv]
    exact hBounds.2.1
  · rw [hSecond.deriv]
    exact hBounds.2.2

/-- At a central label the transported density is the reciprocal forward
spacing with exactly the same matrix-size normalization. -/
theorem centralLabelDensity_at_label {lo hi : ℝ} (h : lo ≤ hi) {ψ : ℝ → ℝ}
    (hC : ContinuousOn ψ (Icc lo hi)) (hS : StrictMonoOn ψ (Icc lo hi)) {N x : ℝ}
    (hx : x ∈ Ioo lo hi) :
    inverseTransportDensity N⁻¹ (deriv ψ)
      (classicalSpectralLocation (clampedCentralLabel lo hi h ψ)) (ψ x) =
      N⁻¹/deriv ψ x := by
  have hE : ψ x ∈ Ioo (ψ lo) (ψ hi) :=
    ⟨hS ⟨le_rfl,h⟩ (Ioo_subset_Icc_self hx) hx.1,
      hS (Ioo_subset_Icc_self hx) ⟨h,le_rfl⟩ hx.2⟩
  have hInv := inverseCentralLabel_mem_and_eq h hC hS hE
  have he := hS.injOn (Ioo_subset_Icc_self hInv.1) (Ioo_subset_Icc_self hx) hInv.2
  simp only [inverseTransportDensity,he]

end LevyProbe
