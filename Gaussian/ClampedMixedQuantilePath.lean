module

public import Gaussian.CentralLabelInverseGeometry
public import Gaussian.AffineQuantileChartDerivatives

/-! A globally continuous representative of the actual mixed central rank path. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- One common finite label cutoff makes the actual affine chart jointly
continuous in the label and interpolation parameter. -/
theorem continuous_clamped_affineSpectralPosition {lo hi : ℝ} (h : lo ≤ hi)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc lo hi)) (hg : ContinuousOn g (Icc lo hi)) :
    Continuous (fun p : ℝ × ℝ =>
      clampedCentralLabel lo hi h (affineSpectralPosition f (fun x => g x-f x) p.1) p.2) := by
  have hF : Continuous (fun p : ℝ×ℝ => clampedCentralLabel lo hi h f p.2) :=
    (continuous_clampedCentralLabel h hf).comp continuous_snd
  have hG : Continuous (fun p : ℝ×ℝ => clampedCentralLabel lo hi h g p.2) :=
    (continuous_clampedCentralLabel h hg).comp continuous_snd
  exact hF.add (continuous_fst.mul (hG.sub hF))

/-- The global continuous representative agrees on the entire central
cutoff and preserves its first three derivatives at every interior label. -/
theorem clampedCentralLabel_preserves_chart {lo hi : ℝ} (h : lo ≤ hi) {ψ : ℝ → ℝ}
    (hC : ContinuousOn ψ (Icc lo hi)) (hStrict : StrictMonoOn ψ (Icc lo hi))
    {l L B₁ B₂ : ℝ}
    (hLip : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, |ψ x-ψ y| ≤ L*|x-y|)
    (hDer : ∀ x ∈ Ioo lo hi,
      DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (deriv ψ) x ∧
      DifferentiableAt ℝ (deriv (deriv ψ)) x ∧ deriv ψ x ∈ Icc l L ∧
      |deriv (deriv ψ) x| ≤ B₁ ∧ |deriv (deriv (deriv ψ)) x| ≤ B₂) :
    let φ := clampedCentralLabel lo hi h ψ
    Continuous φ ∧ EqOn φ ψ (Icc lo hi) ∧ StrictMonoOn φ (Icc lo hi) ∧
    (∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, |φ x-φ y| ≤ L*|x-y|) ∧
    ∀ x ∈ Ioo lo hi,
      DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ (deriv φ) x ∧
      DifferentiableAt ℝ (deriv (deriv φ)) x ∧ deriv φ x ∈ Icc l L ∧
      |deriv (deriv φ) x| ≤ B₁ ∧ |deriv (deriv (deriv φ)) x| ≤ B₂ := by
  intro φ
  have hEq : EqOn φ ψ (Icc lo hi) := fun _ hx => clampedCentralLabel_eq_of_mem h ψ hx
  refine ⟨continuous_clampedCentralLabel h hC,hEq,?_,?_,?_⟩
  · intro x hx y hy hxy
    rw [hEq hx,hEq hy]
    exact hStrict hx hy hxy
  · intro x hx y hy
    rw [hEq hx,hEq hy]
    exact hLip x hx y hy
  let J := Ioo lo hi
  have hNear (x : ℝ) (hx : x ∈ J) : φ =ᶠ[𝓝 x] ψ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy => hEq (Ioo_subset_Icc_self hy)
  have hNear₁ (x : ℝ) (hx : x ∈ J) : deriv φ =ᶠ[𝓝 x] deriv ψ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy => (hNear y hy).deriv_eq
  have hNear₂ (x : ℝ) (hx : x ∈ J) : deriv (deriv φ) =ᶠ[𝓝 x] deriv (deriv ψ) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy => (hNear₁ y hy).deriv_eq
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hDer x hx
  refine ⟨h₁.congr_of_eventuallyEq (hNear x hx),h₂.congr_of_eventuallyEq (hNear₁ x hx),
    h₃.congr_of_eventuallyEq (hNear₂ x hx),?_,?_,?_⟩
  · simpa only [(hNear x hx).deriv_eq] using h₄
  · simpa only [(hNear₁ x hx).deriv_eq] using h₅
  · simpa only [(hNear₂ x hx).deriv_eq] using h₆

end LevyProbe
