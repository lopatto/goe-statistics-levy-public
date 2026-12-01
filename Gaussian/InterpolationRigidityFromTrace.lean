module

public import Gaussian.MeasureSpectralCDFComparison
public import Gaussian.InterpolationSymmetricCutoff

/-! The local trace corridor yields actual mixed eigenvalue rigidity at the fixed full rank. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The exact closed-left CDF bound brackets the original finite rank
without any assumption on the size of adjacent empirical gaps. -/
theorem abs_interpolationRank_sub_classicalLocation_le_of_trace
    {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (hv : Monotone v) (i : Fin n)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 ≤ s)
    (hRep : ∀ z : ℂ, 0 < z.im → freeSpectralMeasureStieltjes μ s z = spectralMeasureStieltjes ν z)
    {p r c η Y B U C a : ℝ} (hp : p ∈ Icc ((i : ℝ)/(n : ℝ)) (((i : ℝ)+1)/(n : ℝ)))
    (hr : 0 < r) (hc : 0 < c) (hη : 0 < η) (hY : 2*η ≤ Y) (hB : 0 ≤ B)
    (hSmall : a < c*r)
    (hBudget : 4*η*(2*U+B/η)+3*(B/Real.pi)*Real.log (Y/η)+
      (2*C+s/Y)/(Real.pi*Y)+s/(2*Real.pi*Y^2) ≤ a) :
    let F := fun E => ν.real (Iic E)
    let γ := classicalSpectralLocation F p
    F γ = p →
    (∀ E ∈ Icc (γ-r) (γ+r), ∃ d ≥ c, HasDerivAt F d E) →
    (∀ E ∈ Icc (γ-r) (γ+r), ∀ j, |v j-E| ≤ C) →
    (∀ E ∈ Icc (γ-r) (γ+r), ∀ᵐ x ∂μ, |x-E| ≤ C) →
    (∀ E ∈ Icc (γ-r) (γ+r),
      (freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)).im ≤ U) →
    (∀ E ∈ Icc (γ-r) (γ+r), ∀ t ∈ Icc η Y, let z := (E : ℂ)+(t : ℂ)*Complex.I
      ‖stieltjesVector v z-freeSpectralMeasureStieltjes μ s z‖ ≤ B/t) →
    |v i-γ| ≤ r := by
  intro F γ hRank hDer hSupport hR hUpper hTrace
  let J := Icc (γ-r) (γ+r)
  have hGap : γ-r ≤ γ+r := by linarith only [hr]
  have hLeft : γ-r ∈ J := left_mem_Icc.mpr hGap
  have hMid : γ ∈ J := ⟨by linarith only [hr],by linarith only [hr]⟩
  have hRight : γ+r ∈ J := right_mem_Icc.mpr hGap
  have hCdf (E : ℝ) (hE : E ∈ J) : |empiricalSpectralCDF v E-F E| ≤ a :=
    (abs_empiricalSpectralCDF_sub_freeSpectralMeasureCDF_le hn v μ ν hs hRep E hη hY hB
      (hSupport E hE) (hR E hE) (hUpper E hE) (hTrace E hE)).trans hBudget
  have hDer₁ (E : ℝ) (hE : E ∈ J) : HasDerivAt F (deriv F E) E ∧ c ≤ deriv F E := by
    obtain ⟨d,hd,hF⟩ := hDer E hE
    rw [hF.deriv]
    exact ⟨hF,hd⟩
  have hCont : ContinuousOn F J := fun E hE => (hDer₁ E hE).1.continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℝ F (interior J) :=
    fun E hE => (hDer₁ E (interior_subset hE)).1.differentiableAt.differentiableWithinAt
  have hLow := (convex_Icc (γ-r) (γ+r)).mul_sub_le_image_sub_of_le_deriv hCont hDiff
    (fun E hE => (hDer₁ E (interior_subset hE)).2) (γ-r) hLeft γ hMid hMid.1
  have hHigh := (convex_Icc (γ-r) (γ+r)).mul_sub_le_image_sub_of_le_deriv hCont hDiff
    (fun E hE => (hDer₁ E (interior_subset hE)).2) γ hMid (γ+r) hRight hMid.2
  rw [hRank,show γ-(γ-r)=r by ring] at hLow
  rw [hRank,show γ+r-γ=r by ring] at hHigh
  exact abs_eigenvalue_sub_classicalLocation_le_of_cdf hv i F hp
    (by linarith only [hLow,hSmall]) (by linarith only [hHigh,hSmall])
    (hCdf _ hLeft) (hCdf _ hRight)

end LevyProbe
