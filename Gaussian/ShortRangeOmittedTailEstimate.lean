module

public import Gaussian.ShortRangeOmittedQuadrature
public import Gaussian.ShortRangeOmittedDecomposition

/-! Quantitative assembly of the omitted-tail term E1 in LSY Lemma 3.8. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The five terms of (3.54) sum to the exact quantitative omitted-tail comparison.
The central matches may include endpoint-cell errors and enter through their own bounds. -/
theorem abs_shortRangeOmittedReciprocal_sub_reference_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K Q : Finset ι) (hK : Finset.univ \ Q ⊆ K)
    (v : ι → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {S C : Set ℝ} (hC : MeasurableSet C) (hS : Cᶜ ⊆ S)
    (E : ℝ) {η G : ℝ} (hη : 0 < η) (hηG : η ≤ G)
    (hBare : IntegrableOn (fun x : ℝ => (E-x)⁻¹) S μ)
    (hFarEmp : ∀ j ∈ Finset.univ \ Q, G ≤ |E-v j|)
    (hFarRef : ∀ x ∈ Cᶜ, G ≤ |E-x|) :
    let w := (Fintype.card ι:ℝ)⁻¹
    let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
    let zG : ℂ := (E:ℂ)+(G:ℂ)*Complex.I
    ∀ {B₁ B₄ B₅ A₁ A₂ : ℝ},
    |w*∑ j ∈ K ∩ Q, (E-v j)⁻¹-(∫ x in S ∩ C, (E-x)⁻¹ ∂μ)| ≤ B₁ →
    ‖stieltjesVector v z-spectralMeasureStieltjes μ z‖ ≤ B₄ →
    |w*∑ j ∈ Q, shortRangeRealResolvent η (E-v j)-
        (∫ x in C, shortRangeRealResolvent η (E-x) ∂μ)| ≤ B₅ →
    (stieltjesVector v zG).im ≤ A₁ → (spectralMeasureStieltjes μ zG).im ≤ A₂ →
    |w*∑ j ∈ K, (E-v j)⁻¹-(∫ x in S, (E-x)⁻¹ ∂μ)| ≤
      B₁+2*(η/G)*(A₁+A₂)+B₄+B₅ := by
  intro w z zG B₁ B₄ B₅ A₁ A₂ h₁ h₄ h₅ hIm₁ hIm₂
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hCoef : 0 ≤ 2*(η/G) := by have hG := hη.trans_le hηG; positivity
  have h₂ := abs_sum_shortRangeReciprocal_sub_realResolvent_le (Finset.univ \ Q)
    hw hη hηG v hFarEmp
  have hEmp := (sum_shortRangeResolvent_parts v E G).2
  change w*(∑ j, shortRangePoisson G (E-v j)) = (stieltjesVector v zG).im at hEmp
  rw [hEmp] at h₂
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left hIm₁ hCoef)
  have h₃ := abs_setIntegral_reciprocal_sub_realResolvent_le μ hC.compl hη hηG E hFarRef
  have hRef := (integral_shortRangeResolvent_parts μ (hη.trans_le hηG) E).2
  change _ = (spectralMeasureStieltjes μ zG).im at hRef
  rw [hRef] at h₃
  have h₃' := h₃.trans (mul_le_mul_of_nonneg_left hIm₂ hCoef)
  rw [abs_sub_comm] at h₃'
  have h₄' := (abs_sum_sub_integral_shortRangeRealResolvent_le_stieltjes v μ E hη).trans h₄
  rw [shortRangeOmittedReciprocal_decompose K Q hK v μ hC hS E w hη hBare]
  exact ((abs_sub ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₂')) h₃')) h₄')) h₅)).trans
      (by ring_nf; exact le_rfl)

end LevyProbe
