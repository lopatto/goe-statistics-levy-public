module

public import Gaussian.ShortRangeOmittedResolventMeasure

/-! Quantile-cell quadrature in the central region of the omitted-force estimate. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped BigOperators

namespace LevyProbe

/-- Match each point to its own disjoint reference cell of the same mass. A pointwise
error of the form `U j + V x` adds up to the corresponding empirical and reference terms. -/
theorem abs_sum_mul_sub_setIntegral_le_of_cell_bounds {ι : Type*} (K : Finset ι)
    (A : ι → Set ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hA : ∀ j ∈ K, MeasurableSet (A j)) (hDisj : Set.Pairwise (↑K) (Disjoint on A))
    {w : ℝ} (hMass : ∀ j ∈ K, μ.real (A j) = w)
    {s U : ι → ℝ} {f V : ℝ → ℝ}
    (hf : IntegrableOn f (⋃ j ∈ K, A j) μ) (hV : IntegrableOn V (⋃ j ∈ K, A j) μ)
    (hError : ∀ j ∈ K, ∀ x ∈ A j, |s j-f x| ≤ U j+V x) :
    |w*∑ j ∈ K, s j-(∫ x in ⋃ j ∈ K, A j, f x ∂μ)| ≤
      w*∑ j ∈ K, U j+(∫ x in ⋃ j ∈ K, A j, V x ∂μ) := by
  have hSub (j : ι) (hj : j ∈ K) : A j ⊆ ⋃ k ∈ K, A k :=
    fun x hx => mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨hj,hx⟩⟩
  have hf' (j : ι) (hj : j ∈ K) := hf.mono_set (hSub j hj)
  have hV' (j : ι) (hj : j ∈ K) := hV.mono_set (hSub j hj)
  rw [integral_biUnion_finset K hA hDisj hf',integral_biUnion_finset K hA hDisj hV',
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hConst (t : ℝ) : (∫ _x in A j, t ∂μ) = w*t := by
    rw [setIntegral_const,hMass j hj,smul_eq_mul]
  have hAdd : IntegrableOn (fun x => U j+V x) (A j) μ :=
    (integrable_const (U j)).add (hV' j hj)
  rw [← hConst (s j),← hConst (U j),← integral_add (integrable_const (U j)) (hV' j hj)]
  exact abs_setIntegral_sub_le_of_abs_le (hA j hj) (integrable_const (s j)) (hf' j hj) hAdd
    (hError j hj)

/-- LSY (3.54), the unregularized central-cell contribution F1. The rigidity and cell width
are used together through their uniform displacement bound. -/
theorem abs_sum_shortRangeReciprocal_sub_cells_le {ι : Type*} (K : Finset ι)
    (A : ι → Set ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hA : ∀ j ∈ K, MeasurableSet (A j)) (hDisj : Set.Pairwise (↑K) (Disjoint on A))
    {w : ℝ} (hMass : ∀ j ∈ K, μ.real (A j) = w)
    {E e L : ℝ} (hL : 0 < L) (he : 0 ≤ e) (heL : e ≤ L/2)
    (v : ι → ℝ) (hMove : ∀ j ∈ K, ∀ x ∈ A j, |v j-x| ≤ e)
    (hGap : ∀ j ∈ K, ∀ x ∈ A j, L ≤ |E-x|) :
    |w*∑ j ∈ K, (E-v j)⁻¹-(∫ x in ⋃ j ∈ K, A j, (E-x)⁻¹ ∂μ)| ≤
      4*(e/L)*(∫ x, shortRangePoisson L (E-x) ∂μ) := by
  let U := ⋃ j ∈ K, A j
  let p (x : ℝ) := shortRangePoisson L (E-x)
  have hU : MeasurableSet U := Finset.measurableSet_biUnion K hA
  have hSep (x : ℝ) (hx : x ∈ U) : L ≤ |E-x| := by
    obtain ⟨j,hj⟩ := mem_iUnion.1 hx
    obtain ⟨hjA,hxA⟩ := mem_iUnion.1 hj
    exact hGap j hjA x hxA
  have hint := integrableOn_shortRangeReciprocal μ hU hL E hSep
  have hp : Integrable p μ := integrable_shortRangePoisson μ hL E
  have h := abs_sum_mul_sub_setIntegral_le_of_cell_bounds K A μ hA hDisj hMass
    (s:=fun j => (E-v j)⁻¹) (U:=fun _ => 0) (V:=fun x => 4*(e/L)*p x)
    hint (hp.const_mul _).integrableOn (fun j hj x hx => by
      rw [zero_add]
      exact abs_inv_sub_inv_le_shortRangePoisson hL he heL
        (by rw [show (E-v j)-(E-x) = x-v j by ring,abs_sub_comm]; exact hMove j hj x hx)
        (hGap j hj x hx))
  simp only [Finset.sum_const_zero,mul_zero,zero_add,integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral hp
    (ae_of_all _ fun x => shortRangePoisson_nonneg hL.le _)) (by positivity))

/-- LSY (3.56), central-cell quadrature at positive height. Both empirical and reference
Poisson terms appear, as in the original estimate. -/
theorem abs_sum_shortRangeRealResolvent_sub_cells_le {ι : Type*} [Fintype ι]
    (K : Finset ι) (A : ι → Set ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hA : ∀ j ∈ K, MeasurableSet (A j)) (hDisj : Set.Pairwise (↑K) (Disjoint on A))
    {w : ℝ} (hw : 0 ≤ w) (hMass : ∀ j ∈ K, μ.real (A j) = w)
    {E e η : ℝ} (hη : 0 < η) (he : 0 ≤ e)
    (v : ι → ℝ) (hMove : ∀ j ∈ K, ∀ x ∈ A j, |v j-x| ≤ e) :
    |w*∑ j ∈ K, shortRangeRealResolvent η (E-v j)
        -(∫ x in ⋃ j ∈ K, A j, shortRangeRealResolvent η (E-x) ∂μ)| ≤
      (e/(2*η))*((w*∑ j, shortRangePoisson η (E-v j))+
        (∫ x, shortRangePoisson η (E-x) ∂μ)) := by
  let U := ⋃ j ∈ K, A j
  let p (x : ℝ) := shortRangePoisson η (E-x)
  let b := e/(2*η)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hp : Integrable p μ := integrable_shortRangePoisson μ hη E
  have hpNonneg (x : ℝ) : 0 ≤ p x := shortRangePoisson_nonneg hη.le _
  have h := abs_sum_mul_sub_setIntegral_le_of_cell_bounds K A μ hA hDisj hMass
    (s:=fun j => shortRangeRealResolvent η (E-v j)) (U:=fun j => b*p (v j)) (V:=fun x => b*p x)
    (integrable_shortRangeRealResolvent μ hη E).integrableOn (hp.const_mul _).integrableOn
    (fun j hj x hx => by
      refine (abs_shortRangeRealResolvent_sub_le_shortRangePoisson hη).trans ?_
      change (|(E-v j)-(E-x)|/(2*η))*(p (v j)+p x) ≤ _
      rw [show (E-v j)-(E-x) = x-v j by ring,abs_sub_comm x (v j),← mul_add]
      exact mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right (by positivity)).2 (hMove j hj x hx))
        (add_nonneg (hpNonneg _) (hpNonneg _)))
  have hSum : ∑ j ∈ K, p (v j) ≤ ∑ j, p (v j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hpNonneg _)
  have hInt : (∫ x in U, p x ∂μ) ≤ ∫ x, p x ∂μ :=
    setIntegral_le_integral hp (ae_of_all _ hpNonneg)
  rw [← Finset.mul_sum,integral_const_mul] at h
  refine h.trans ?_
  calc
    _ = b*(w*(∑ j ∈ K, p (v j))+(∫ x in U, p x ∂μ)) := by ring
    _ ≤ b*(w*(∑ j, p (v j))+(∫ x, p x ∂μ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hSum hw) hInt) hb

/-- LSY (3.55), the empirical tail counterpart of the regularization estimate. -/
theorem abs_sum_shortRangeReciprocal_sub_realResolvent_le {ι : Type*} [Fintype ι]
    (K : Finset ι) {w : ℝ} (hw : 0 ≤ w) {E η G : ℝ}
    (hη : 0 < η) (hηG : η ≤ G) (v : ι → ℝ) (hGap : ∀ j ∈ K, G ≤ |E-v j|) :
    |w*∑ j ∈ K, (E-v j)⁻¹-w*∑ j ∈ K, shortRangeRealResolvent η (E-v j)| ≤
      2*(η/G)*(w*∑ j, shortRangePoisson G (E-v j)) := by
  let p (j : ι) := shortRangePoisson G (E-v j)
  let b := 2*(η/G)
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (div_nonneg hη.le (hη.le.trans hηG))
  have hSum : ∑ j ∈ K, p j ≤ ∑ j, p j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => shortRangePoisson_nonneg (hη.trans_le hηG).le _)
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg hw]
  calc
    _ ≤ w*(∑ j ∈ K, |(E-v j)⁻¹-shortRangeRealResolvent η (E-v j)|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw
    _ ≤ w*(∑ j ∈ K, b*p j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
        abs_inv_sub_shortRangeRealResolvent_le hη hηG (hGap j hj)) hw
    _ = b*(w*∑ j ∈ K, p j) := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum hw) hb

end LevyProbe
