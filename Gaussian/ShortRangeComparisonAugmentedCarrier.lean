module

public import Gaussian.ShortRangeComparisonAnalysisWindow

/-! Exact integrated comparison data for the arbitrary augmented rank carrier. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped NNReal

namespace LevyProbe

/-- The selected solution of the additive shortened equation supplies
measurable adapted compact prefixes and the exact particle increment
identity after restriction to the comparison time. -/
theorem shortRangeComparison_augmented_carrier_data
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {T b : ℝ≥0} (hb : b ≤ T) (ℱ : Filtration ℝ≥0 mΩ)
    (rank : Fin n → ℝ≥0 → Ω → ℝ) (left right ell : ℕ)
    (initial : Ω → Fin n → ℝ) (C X F : Ω → DysonWindowPath n T)
    (hX : Measurable X) (hF : Measurable F)
    (hPrefix : ∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun ω =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (X ω)))
    (hSignal : ∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), ∀ i,
      C ω t i = Real.sqrt (2*(n:ℝ)⁻¹)*rank i t.val.toNNReal ω)
    (hSol : ∀ᵐ ω ∂P, AdditiveDriftWindowSolves (NNReal.coe_nonneg T)
      (shortRangeMaskedDysonRepulsion (shortRangeIndexNeighbors left right ell) (n:ℝ))
      (initial ω) (C ω+dysonWindowSignalPrimitive (NNReal.coe_nonneg T) (F ω)) (X ω) ∧
      ∀ t, StrictMono (X ω t)) :
    let h := NNReal.coe_le_coe.mpr hb
    let J := shortRangeIndexNeighbors (n:=n) left right ell
    let Xb (ω : Ω) := restrictDysonWindowPath h (X ω)
    let Fb (ω : Ω) := restrictDysonWindowPath h (F ω)
    let pos (t : ℝ) (ω : Ω) := extendDysonWindowPath (NNReal.coe_nonneg b) (Xb ω) t
    let force (t : ℝ) (ω : Ω) := extendDysonWindowPath (NNReal.coe_nonneg b) (Fb ω) t
    let r (t : ℝ) (ω : Ω) := shortRangeAnchoredDrift J (n:ℝ) (pos t ω) (force t ω) 0
    Measurable Xb ∧ Measurable Fb ∧
      (∀ i, Measurable (fun q : ℝ × Ω => pos q.1 q.2 i)) ∧
      (∀ i, Measurable (fun q : ℝ × Ω => r q.1 q.2 i)) ∧
      (∀ (s : ℝ≥0) (hs : s ≤ b), Measurable[ℱ s] (fun ω =>
        restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (Xb ω))) ∧
      (∀ ω, Xb ω ∈ shortRangeDistinctParticlePaths n 0 b → ∀ i, Continuous (fun t => r t ω i)) ∧
      ∀ᵐ ω ∂P, Xb ω ∈ shortRangeDistinctParticlePaths n 0 b ∧
        (∀ t, StrictMono (Xb ω t)) ∧
        ∀ s t : ℝ≥0, s ≤ t → t ≤ b → ∀ i,
          pos t ω i-pos s ω i = Real.sqrt (2*(n:ℝ)⁻¹)*(rank i t ω-rank i s ω)+
            ∫ u in (s:ℝ)..t, r u ω i := by
  intro h J Xb Fb pos force r
  have hRestrict := measurable_restrictDysonWindowPath (n:=n) h
  have hXb : Measurable Xb := hRestrict.comp hX
  have hFb : Measurable Fb := hRestrict.comp hF
  have hData := shortRangeComparison_actual_particle_drift_data J (n:ℝ) Xb Fb hXb hFb
  refine ⟨hXb,hFb,hData.1,hData.2.1,?_,hData.2.2,?_⟩
  · intro s hs
    convert hPrefix s (hs.trans hb) using 1
    funext ω
    ext t i
    rfl
  · filter_upwards [hSol,hSignal] with ω hω hW
    have hOrder (t : Icc (0:ℝ) (b:ℝ)) : StrictMono (Xb ω t) :=
      hω.2 ⟨t.val,Icc_subset_Icc_right h t.property⟩
    have hDistinct : Xb ω ∈ shortRangeDistinctParticlePaths n 0 b := fun t => (hOrder t).injective
    have hWb (t : Icc (0:ℝ) (b:ℝ)) (i : Fin n) :
        restrictDysonWindowPath h (C ω) t i = Real.sqrt (2*(n:ℝ)⁻¹)*rank i t.val.toNNReal ω :=
      hW ⟨t.val,Icc_subset_Icc_right h t.property⟩ i
    refine ⟨hDistinct,hOrder,?_⟩
    intro s t hs ht i
    exact (hω.1.shortRange_comparison_restrict hb J (n:ℝ)).shortRange_comparison_sub_eq_integral J (n:ℝ)
      hDistinct (fun i t => rank i t ω) (Real.sqrt (2*(n:ℝ)⁻¹)) hWb hs ht i

end LevyProbe
