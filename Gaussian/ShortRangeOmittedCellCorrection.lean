module

public import Gaussian.ShortRangeOmittedQuadrature
public import Gaussian.ShortRangeOmittedNearDensity

/-! Endpoint cells in the two central quadratures for the omitted force. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped BigOperators

namespace LevyProbe

theorem abs_setIntegral_shortRangeReciprocal_le_measure_div
    {μ : Measure ℝ} [IsFiniteMeasure μ] {S : Set ℝ}
    {E L : ℝ} (hL : 0 < L) (hSep : ∀ x ∈ S, L ≤ |E-x|) :
    |∫ x in S, (E-x)⁻¹ ∂μ| ≤ μ.real S/L := by
  have h := norm_setIntegral_le_of_norm_le_const (f:=fun x : ℝ => (E-x)⁻¹)
    (measure_lt_top μ S) (C:=L⁻¹) (fun x hx => by
      rw [Real.norm_eq_abs,abs_inv]
      exact inv_anti₀ hL (hSep x hx))
  simpa only [Real.norm_eq_abs,div_eq_mul_inv,mul_comm] using h

theorem abs_setIntegral_shortRangeRealResolvent_le_measure_div
    {μ : Measure ℝ} [IsFiniteMeasure μ] {S : Set ℝ}
    {E L η : ℝ} (hL : 0 < L) (hη : 0 < η) (hSep : ∀ x ∈ S, L ≤ |E-x|) :
    |∫ x in S, shortRangeRealResolvent η (E-x) ∂μ| ≤ μ.real S/L := by
  have h := norm_setIntegral_le_of_norm_le_const (f:=fun x : ℝ => shortRangeRealResolvent η (E-x))
    (measure_lt_top μ S) (C:=L⁻¹) (fun x hx => by
      have hx0 : E-x ≠ 0 := abs_pos.1 (hL.trans_le (hSep x hx))
      rw [Real.norm_eq_abs]
      exact (abs_shortRangeRealResolvent_le_inv_abs hη hx0).trans (inv_anti₀ hL (hSep x hx)))
  simpa only [Real.norm_eq_abs,div_eq_mul_inv,mul_comm] using h

private theorem abs_sub_setIntegral_le_add_boundary {μ : Measure ℝ} {S U B : Set ℝ}
    (hS : S =ᵐ[μ] U ∪ B) (hB : MeasurableSet B) (hDisj : Disjoint U B)
    {f : ℝ → ℝ} (hU : IntegrableOn f U μ) (hBi : IntegrableOn f B μ) (v : ℝ) :
    |v-(∫ x in S, f x ∂μ)| ≤ |v-(∫ x in U, f x ∂μ)|+|∫ x in B, f x ∂μ| := by
  rw [show (∫ x in S, f x ∂μ) = ∫ x in U ∪ B, f x ∂μ from
    congrArg (fun ν => ∫ x, f x ∂ν) (Measure.restrict_congr_set hS),
    setIntegral_union hDisj hB hU hBi]
  have h : v-((∫ x in U, f x ∂μ)+(∫ x in B, f x ∂μ)) =
      (v-(∫ x in U, f x ∂μ))-(∫ x in B, f x ∂μ) := by ring
  rw [h]
  exact abs_sub ..

/-- The exact central reciprocal quadrature also allows a measurable endpoint remainder.
Its cost is the missing mass divided by its separation from the observation energy. -/
theorem abs_sum_shortRangeReciprocal_sub_near_le_of_boundary_cell
    {ι : Type*} (K : Finset ι) (A : ι → Set ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hA : ∀ j ∈ K, MeasurableSet (A j)) (hDisj : Set.Pairwise (↑K) (Disjoint on A))
    {w : ℝ} (hMass : ∀ j ∈ K, μ.real (A j) = w)
    {S B : Set ℝ} (hS : S =ᵐ[μ] (⋃ j ∈ K, A j) ∪ B) (hB : MeasurableSet B)
    (hAB : Disjoint (⋃ j ∈ K, A j) B)
    {E e L b : ℝ} (hL : 0 < L) (he : 0 ≤ e) (heL : e ≤ L/2) (hb : 0 < b)
    (v : ι → ℝ) (hMove : ∀ j ∈ K, ∀ x ∈ A j, |v j-x| ≤ e)
    (hGap : ∀ j ∈ K, ∀ x ∈ A j, L ≤ |E-x|) (hGapB : ∀ x ∈ B, b ≤ |E-x|) :
    |w*∑ j ∈ K, (E-v j)⁻¹-(∫ x in S, (E-x)⁻¹ ∂μ)| ≤
      4*(e/L)*(∫ x, shortRangePoisson L (E-x) ∂μ)+μ.real B/b := by
  let U := ⋃ j ∈ K, A j
  have hU : MeasurableSet U := Finset.measurableSet_biUnion K hA
  have hSepU (x : ℝ) (hx : x ∈ U) : L ≤ |E-x| := by
    obtain ⟨j,hj⟩ := mem_iUnion.1 hx
    obtain ⟨hjK,hjx⟩ := mem_iUnion.1 hj
    exact hGap j hjK x hjx
  have hIntU := integrableOn_shortRangeReciprocal μ hU hL E hSepU
  have hIntB := integrableOn_shortRangeReciprocal μ hB hb E hGapB
  exact (abs_sub_setIntegral_le_add_boundary hS hB hAB hIntU hIntB _).trans <|
    add_le_add (abs_sum_shortRangeReciprocal_sub_cells_le K A μ hA hDisj hMass hL he heL v hMove hGap)
      (abs_setIntegral_shortRangeReciprocal_le_measure_div hb hGapB)

/-- The same endpoint selection is valid for the positive-height quadrature F5. -/
theorem abs_sum_shortRangeRealResolvent_sub_near_le_of_boundary_cell
    {ι : Type*} [Fintype ι] (K : Finset ι) (A : ι → Set ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hA : ∀ j ∈ K, MeasurableSet (A j)) (hDisj : Set.Pairwise (↑K) (Disjoint on A))
    {w : ℝ} (hw : 0 ≤ w) (hMass : ∀ j ∈ K, μ.real (A j) = w)
    {S B : Set ℝ} (hS : S =ᵐ[μ] (⋃ j ∈ K, A j) ∪ B) (hB : MeasurableSet B)
    (hAB : Disjoint (⋃ j ∈ K, A j) B)
    {E e η b : ℝ} (hη : 0 < η) (he : 0 ≤ e) (hb : 0 < b)
    (v : ι → ℝ) (hMove : ∀ j ∈ K, ∀ x ∈ A j, |v j-x| ≤ e)
    (hGapB : ∀ x ∈ B, b ≤ |E-x|) :
    |w*∑ j ∈ K, shortRangeRealResolvent η (E-v j)-
      (∫ x in S, shortRangeRealResolvent η (E-x) ∂μ)| ≤
      (e/(2*η))*((w*∑ j, shortRangePoisson η (E-v j))+(∫ x, shortRangePoisson η (E-x) ∂μ))+
        μ.real B/b := by
  have hInt := integrable_shortRangeRealResolvent μ hη E
  exact (abs_sub_setIntegral_le_add_boundary hS hB hAB hInt.integrableOn hInt.integrableOn _).trans <|
    add_le_add (abs_sum_shortRangeRealResolvent_sub_cells_le K A μ hA hDisj hw hMass hη he v hMove)
      (abs_setIntegral_shortRangeRealResolvent_le_measure_div hb hη hGapB)

end LevyProbe
