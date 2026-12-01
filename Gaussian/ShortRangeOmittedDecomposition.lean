module

public import Gaussian.ShortRangeOmittedResolventMeasure

/-! Exact real-kernel form of the five-term omitted-force decomposition in LSY (3.54). -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The fourth term F4 is the real part of the full empirical-reference Stieltjes
difference, with the opposite sign from the real reciprocal. -/
theorem abs_sum_sub_integral_shortRangeRealResolvent_le_stieltjes {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (E : ℝ) {η : ℝ} (hη : 0 < η) :
    let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
    |(Fintype.card ι:ℝ)⁻¹*∑ j, shortRangeRealResolvent η (E-v j) -
      (∫ x, shortRangeRealResolvent η (E-x) ∂μ)| ≤
      ‖stieltjesVector v z-spectralMeasureStieltjes μ z‖ := by
  intro z
  have hp := (sum_shortRangeResolvent_parts v E η).1
  have hq := (integral_shortRangeResolvent_parts μ hη E).1
  change _ = -(stieltjesVector v z).re at hp
  change _ = -(spectralMeasureStieltjes μ z).re at hq
  rw [hp,hq]
  have h : -(stieltjesVector v z).re-(-(spectralMeasureStieltjes μ z).re) =
      -(stieltjesVector v z-spectralMeasureStieltjes μ z).re := by
    rw [Complex.sub_re]
    ring
  rw [h,abs_neg]
  exact Complex.abs_re_le_norm _

/-- The tail comparison is the sum of the central omitted match, discrete and continuous
tail regularizations, and the full regularized difference with the central regularized
match subtracted. The hypotheses state exactly that all points outside the central rank
set and all energies outside the central interval belong to the omitted region. -/
theorem shortRangeOmittedReciprocal_decompose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K Q : Finset ι) (hK : Finset.univ \ Q ⊆ K)
    (v : ι → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {S C : Set ℝ} (hC : MeasurableSet C) (hS : Cᶜ ⊆ S)
    (E w : ℝ) {η : ℝ} (hη : 0 < η)
    (hBare : IntegrableOn (fun x : ℝ => (E-x)⁻¹) S μ) :
    let p (x : ℝ) := (E-x)⁻¹
    let r (x : ℝ) := shortRangeRealResolvent η (E-x)
    let KF := Finset.univ \ Q
    w*∑ j ∈ K, p (v j)-(∫ x in S, p x ∂μ) =
      (w*∑ j ∈ K ∩ Q, p (v j)-(∫ x in S ∩ C, p x ∂μ))+
      (w*∑ j ∈ KF, p (v j)-w*∑ j ∈ KF, r (v j))+
      ((∫ x in Cᶜ, r x ∂μ)-(∫ x in Cᶜ, p x ∂μ))+
      (w*∑ j, r (v j)-(∫ x, r x ∂μ))-
      (w*∑ j ∈ Q, r (v j)-(∫ x in C, r x ∂μ)) := by
  intro p r KF
  have hDisj : Disjoint (K ∩ Q) KF := by
    apply Finset.disjoint_left.2
    intro j hj hjF
    exact (Finset.mem_sdiff.1 hjF).2 (Finset.mem_inter.1 hj).2
  have hPart : K ∩ Q ∪ KF = K := by
    ext j
    simp only [Finset.mem_union,Finset.mem_inter]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hK h
    · intro hj
      by_cases h : j ∈ Q
      · exact Or.inl ⟨hj,h⟩
      · exact Or.inr (Finset.mem_sdiff.2 ⟨Finset.mem_univ _,h⟩)
  have hKP : ∑ j ∈ K, p (v j) = (∑ j ∈ K ∩ Q, p (v j))+(∑ j ∈ KF, p (v j)) := by
    rw [← Finset.sum_union hDisj,hPart]
  have hSD : S \ C = Cᶜ := by
    ext x
    exact ⟨fun h => h.2,fun h => ⟨hS h,h⟩⟩
  have hSP : (∫ x in S, p x ∂μ) = (∫ x in S ∩ C, p x ∂μ)+(∫ x in Cᶜ, p x ∂μ) := by
    rw [← hSD]
    exact (integral_inter_add_sdiff hC hBare).symm
  have hQR : ∑ j, r (v j) = (∑ j ∈ Q, r (v j))+(∑ j ∈ KF, r (v j)) := by
    rw [← Finset.sum_union (show Disjoint Q KF from Finset.disjoint_left.2
      (fun _ hj hk => (Finset.mem_sdiff.1 hk).2 hj))]
    have hU : Q ∪ KF = Finset.univ := by ext j; simp [KF]
    rw [hU]
  have hCR : (∫ x, r x ∂μ) = (∫ x in C, r x ∂μ)+(∫ x in Cᶜ, r x ∂μ) :=
    (integral_add_compl hC (integrable_shortRangeRealResolvent μ hη E)).symm
  rw [hKP,hSP,hQR,hCR]
  ring

end LevyProbe
