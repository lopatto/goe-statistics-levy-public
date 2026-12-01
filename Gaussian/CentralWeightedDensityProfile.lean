module

public import Gaussian.CentralLabelDensityProfile
public import Gaussian.InverseTransportWeight
public import Gaussian.ProductDensityProfile

/-! Source-scale unweighted and weighted Taylor bounds for the actual inverse density. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The exact physical weighted density has two derivatives on the whole
interior, with one constant controlling all three Taylor coefficients. -/
theorem centralWeightedDensityProfile_derivative_bounds
    {lo hi : ℝ} (h : lo ≤ hi) {ψ weight : ℝ → ℝ}
    (hC : ContinuousOn ψ (Icc lo hi)) (hS : StrictMonoOn ψ (Icc lo hi))
    {N t c C B₁ B₂ D D₁ D₂ : ℝ} (hN : 0 < N) (ht : 0 < t) (ht₁ : t ≤ 1) (hc : 0 < c)
    (hψ : ∀ x ∈ Ioo lo hi, DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (deriv ψ) x ∧
      DifferentiableAt ℝ (deriv (deriv ψ)) x ∧ deriv ψ x ∈ Icc (c/N) (C/N) ∧
      |deriv (deriv ψ) x| ≤ B₁/(N^2*t) ∧
      |deriv (deriv (deriv ψ)) x| ≤ B₂/(N^3*t^2))
    (hWeight : ∀ x ∈ Ioo lo hi, DifferentiableAt ℝ weight x ∧
      DifferentiableAt ℝ (deriv weight) x ∧ |weight x| ≤ D ∧
      |deriv weight x| ≤ D₁/N ∧ |deriv (deriv weight) x| ≤ D₂/(N^2*t)) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ (E : ℝ), E ∈ Ioo (ψ lo) (ψ hi) →
        let q := classicalSpectralLocation (clampedCentralLabel lo hi h ψ)
        let g := fun e => inverseTransportDensity N⁻¹ (deriv ψ) q e*weight (q e)
        DifferentiableAt ℝ g E ∧ DifferentiableAt ℝ (deriv g) E ∧
        |g E| ≤ A ∧ |deriv g E| ≤ A/t ∧ |deriv (deriv g) E| ≤ A/t^2) ∧
      A = max 0 (max (c⁻¹*D) (max
        ((B₁/c^3)*D+c⁻¹*(D₁/c))
        (((3*B₁^2+C*B₂)/c^5)*D+2*(B₁/c^3)*(D₁/c)+c⁻¹*((D₂*C+D₁*B₁)/c^3)))) := by
  let J := Ioo (ψ lo) (ψ hi)
  let q := classicalSpectralLocation (clampedCentralLabel lo hi h ψ)
  let ρ := inverseTransportDensity N⁻¹ (deriv ψ) q
  let P := B₁/c^3
  let Q := (3*B₁^2+C*B₂)/c^5
  let R := D₁/c
  let S := (D₂*C+D₁*B₁)/c^3
  let A := max 0 (max (c⁻¹*D) (max (P*D+c⁻¹*R) (Q*D+2*P*R+c⁻¹*S)))
  have hMem (E : ℝ) (hE : E ∈ J) : q E ∈ Ioo lo hi :=
    (inverseCentralLabel_mem_and_eq h hC hS hE).1
  have hPos (x : ℝ) (hx : x ∈ Ioo lo hi) : 0 < deriv ψ x :=
    (div_pos hc hN).trans_le (hψ x hx).2.2.2.1.1
  have hInv (E : ℝ) (hE : E ∈ J) : HasDerivAt q (deriv ψ (q E))⁻¹ E :=
    hasDerivAt_inverseCentralLabel h hC hS hE (fun x hx => (hψ x hx).1.hasDerivAt) hPos
  have hRho := centralLabelDensity_derivative_bounds h hC hS hN ht hc hψ
  have hDensity (E : ℝ) (hE : E ∈ J) : DifferentiableAt ℝ ρ E ∧ DifferentiableAt ℝ (deriv ρ) E ∧
      |ρ E| ≤ c⁻¹ ∧ |deriv ρ E| ≤ P/t ∧ |deriv (deriv ρ) E| ≤ Q/t^2 := by
    obtain ⟨hBox,hD,hD',hOne,hTwo⟩ := hRho E hE
    have hρ : 0 ≤ ρ E := div_nonneg (inv_nonneg.mpr hN.le) (hPos _ (hMem E hE)).le
    refine ⟨hD,hD',?_,?_,?_⟩
    · rw [abs_of_nonneg hρ,← one_div]
      exact hBox.2
    · exact hOne.trans_eq (by unfold P; ring)
    · exact hTwo.trans_eq (by unfold Q; ring)
  have hU := transportedLabelWeight_derivative_bounds (J := J) isOpen_Ioo hN ht hc hInv
    (fun E hE => ⟨(hWeight _ (hMem E hE)).1,(hWeight _ (hMem E hE)).2.1,
      (hWeight _ (hMem E hE)).2.2.2.1,(hWeight _ (hMem E hE)).2.2.2.2⟩)
    (fun E hE => ⟨(hψ _ (hMem E hE)).2.2.2.1,(hψ _ (hMem E hE)).2.1,
      (hψ _ (hMem E hE)).2.2.2.2.1⟩)
  have hWeight' (E : ℝ) (hE : E ∈ J) :
      DifferentiableAt ℝ (fun e => weight (q e)) E ∧
      DifferentiableAt ℝ (deriv (fun e => weight (q e))) E ∧
      |weight (q E)| ≤ D ∧ |deriv (fun e => weight (q e)) E| ≤ R ∧
      |deriv (deriv (fun e => weight (q e))) E| ≤ S/t := by
    obtain ⟨hD,hD',hU₁,hU₂⟩ := hU E hE
    exact ⟨hD,hD',(hWeight _ (hMem E hE)).2.2.1,hU₁,hU₂.trans_eq (by unfold S; ring)⟩
  have hProduct := productDensityProfile_derivative_bounds (J := J) isOpen_Ioo ht ht₁ hDensity hWeight'
  refine ⟨A,le_max_left _ _,?_,rfl⟩
  intro E hE
  obtain ⟨hD,hD',h₀,h₁,h₂⟩ := hProduct E hE
  refine ⟨hD,hD',?_,?_,?_⟩
  · exact h₀.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact h₁.trans (div_le_div_of_nonneg_right
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) ht.le)
  · exact h₂.trans (div_le_div_of_nonneg_right
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (sq_nonneg _))

end LevyProbe
