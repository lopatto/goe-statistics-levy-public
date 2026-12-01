module

public import Gaussian.ShortRangeOmittedScaleEstimate
public import Gaussian.ShortRangeOmittedCellCorrection

/-! Original LSY (3.57) scale for the empirical-reference omitted-force comparison. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped BigOperators

namespace LevyProbe

/-- Central rank matching data. Each matched point has a quantile cell of the same mass,
and any unmatched endpoint cell has a separate distance and mass bound. -/
structure ShortRangeMatchedCells {ι : Type*} (μ : Measure ℝ) (v : ι → ℝ)
    (K : Finset ι) (S : Set ℝ) (w e E b : ℝ) where
  cell : ι → Set ℝ
  remainder : Set ℝ
  measurable_cell : ∀ j ∈ K, MeasurableSet (cell j)
  disjoint_cells : Set.Pairwise (↑K) (Disjoint on cell)
  mass_cell : ∀ j ∈ K, μ.real (cell j) = w
  point_close : ∀ j ∈ K, ∀ x ∈ cell j, |v j-x| ≤ e
  measurable_remainder : MeasurableSet remainder
  disjoint_remainder : Disjoint (⋃ j ∈ K, cell j) remainder
  cover : S =ᵐ[μ] (⋃ j ∈ K, cell j) ∪ remainder
  remainder_far : ∀ x ∈ remainder, b ≤ |E-x|

/-- The reference-cell comparison, outer Poisson estimates, and full local law give the
optimal two scales in LSY (3.57) at the actual balancing height. -/
theorem abs_shortRangeOmittedReciprocal_sub_reference_le_optimized
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (K Q : Finset ι) (hK : Finset.univ \ Q ⊆ K)
    (v : ι → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {S U : Set ℝ} (hU : MeasurableSet U) (hS : Uᶜ ⊆ S)
    (E : ℝ) {G ℓ L C R ω₀ σ : ℝ}
    (hG : 0 < G) (hℓ : 0 < ℓ) (hL : 0 < L) (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hω₀ : 0 ≤ ω₀) (hσ : 0 ≤ σ)
    (hBare : IntegrableOn (fun x : ℝ => (E-x)⁻¹) S μ)
    (hFarEmp : ∀ j ∈ Finset.univ \ Q, G ≤ |E-v j|)
    (hFarRef : ∀ x ∈ Uᶜ, G ≤ |E-x|) :
    let N := (Fintype.card ι:ℝ)
    let η := Real.sqrt (G/N)
    let z (s : ℝ) : ℂ := (E:ℂ)+(s:ℂ)*Complex.I
    ∀ (M₁ : ShortRangeMatchedCells μ v (K ∩ Q) (S ∩ U) N⁻¹ (R/N) E L)
      (M₅ : ShortRangeMatchedCells μ v Q U N⁻¹ (R/N) E G),
    N^ω₀/N ≤ N^(-σ)*G^2 → ℓ/(C*N) ≤ L → R/N ≤ L/2 →
    (∀ j ∈ K ∩ Q, ∀ x ∈ M₁.cell j, L ≤ |E-x|) →
    μ.real M₁.remainder ≤ C/N → μ.real M₅.remainder ≤ C/N →
    ‖stieltjesVector v (z η)-spectralMeasureStieltjes μ (z η)‖ ≤ R/(N*η) →
    (spectralMeasureStieltjes μ (z L)).im ≤ C →
    (stieltjesVector v (z G)).im ≤ C → (spectralMeasureStieltjes μ (z G)).im ≤ C →
    (stieltjesVector v (z η)).im ≤ C → (spectralMeasureStieltjes μ (z η)).im ≤ C →
    |N⁻¹*∑ j ∈ K, (E-v j)⁻¹-(∫ x in S, (E-x)⁻¹ ∂μ)| ≤
      (5*C^2)*(R/ℓ)+(6*C+1)*(R/Real.sqrt (N*G)) := by
  intro N η z M₁ M₅ hSmooth hRadius hClose hGap₁ hMass₁ hMass₅ hLoc hPL hPGv hPGμ hPηv hPημ
  have hN : 1 ≤ N := by
    change (1:ℝ) ≤ ((Fintype.card ι:ℕ):ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hE : 0 ≤ R/N := div_nonneg hRp.le hNp.le
  have hW : 0 ≤ N⁻¹ := inv_nonneg.2 hNp.le
  obtain ⟨hη,hηG,_,_,_,_⟩ :=
    shortRange_balanced_height_scales hN hG hω₀ hσ (show (0:ℝ) ≤ 1/4 by norm_num) hSmooth
  have h1 := abs_sum_shortRangeReciprocal_sub_near_le_of_boundary_cell (K ∩ Q) M₁.cell μ
    M₁.measurable_cell M₁.disjoint_cells M₁.mass_cell M₁.cover M₁.measurable_remainder
    M₁.disjoint_remainder hL hE hClose hL v M₁.point_close hGap₁ M₁.remainder_far
  have h5 := abs_sum_shortRangeRealResolvent_sub_near_le_of_boundary_cell Q M₅.cell μ
    M₅.measurable_cell M₅.disjoint_cells hW M₅.mass_cell M₅.cover M₅.measurable_remainder
    M₅.disjoint_remainder hη hE hG v M₅.point_close M₅.remainder_far
  have hLow := (integral_shortRangeResolvent_parts μ hL E).2
  have hHighV := (sum_shortRangeResolvent_parts v E η).2
  have hHighμ := (integral_shortRangeResolvent_parts μ hη E).2
  change _ = (spectralMeasureStieltjes μ (z L)).im at hLow
  change N⁻¹*(∑ j, shortRangePoisson η (E-v j)) = (stieltjesVector v (z η)).im at hHighV
  change _ = (spectralMeasureStieltjes μ (z η)).im at hHighμ
  rw [hLow] at h1
  rw [hHighV,hHighμ] at h5
  have hM1 := div_le_div_of_nonneg_right hMass₁ hL.le
  have hM5 := div_le_div_of_nonneg_right hMass₅ hG.le
  rw [div_div] at hM1 hM5
  have h1' := h1.trans (add_le_add (mul_le_mul_of_nonneg_left hPL (by positivity)) hM1)
  have h5' := h5.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add hPηv hPημ) (by positivity)) hM5)
  have h1Eq : 4*(R/N/L)*C = 4*C*(R/N/L) := by ring
  have h5Eq : (R/N/(2*η))*(C+C) = C*(R/N/η) := by field_simp; ring
  rw [h1Eq] at h1'
  rw [h5Eq] at h5'
  have hBound := abs_shortRangeOmittedReciprocal_sub_reference_le K Q hK v μ hU hS E
    hη hηG hBare hFarEmp hFarRef h1' hLoc h5' hPGv hPGμ
  refine hBound.trans ?_
  calc
    _ = 4*C*((R/N)/L)+C/(N*L)+4*C*(η/G)+R/(N*η)+C*((R/N)/η)+C/(N*G) := by ring
    _ ≤ _ := shortRangeOmitted_balanced_numeric_bound hN hG hω₀ hσ hSmooth hℓ hL hC hR hRadius

end LevyProbe
