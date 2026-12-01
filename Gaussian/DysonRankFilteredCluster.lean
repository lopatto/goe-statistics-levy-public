module

public import Gaussian.DysonRankFilteredDriver

/-! The joint cluster increments remain Gaussian and independent in the augmented history. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- On the original carrier, the selected coordinate increment is independent of the
augmented matrix history at its left endpoint, with its exact product Gaussian law. -/
theorem hasLaw_indep_dysonRankProductFiltration_clusterIncrement
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hIB : iIndepFun (fun ij ω t => B ij t ω) P)
    (x : UpperEntries n) {s : ℝ≥0} (hs : 0 < s) {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hMod : ∀ t i, (fun w => Real.sqrt ((n:ℝ)/2)*
      matrixBrownianRankEndpointProcess hB hIB x hs t w i) =ᵐ[P] W i t)
    {u v : ℝ≥0} (hu : u ≤ v) (e : ι ↪ Fin n) (σ : ℝ) :
    let Δ (p : Ω × UpperEntries n) (i : ι) := σ*(W (e i) v p.1-W (e i) u p.1)
    HasLaw Δ (Measure.pi fun _ : ι => gaussianReal 0 ⟨σ^2*((v-u:ℝ≥0):ℝ),by positivity⟩)
      (P.prod (goe n)) ∧
    Indep (MeasurableSpace.comap Δ inferInstance) (dysonRankProductFiltration P B x s u) (P.prod (goe n)) := by
  intro Δ
  obtain ⟨hL,hI⟩ := hasLaw_indepFun_matrixBrownianProductPast_clusterIncrement hB hIB x hs hMod hu e σ
  change IndepFun (dysonRankProductPast B x s u) Δ (P.prod (goe n)) at hI
  exact ⟨hL,indep_dysonAugmentedPast_right ((IndepFun_iff_Indep _ _ _).mp hI.symm)⟩

/-- A vector observation measurable at the left endpoint stays independent of the fresh
joint cluster increment. It may depend on all earlier adapted safety observations. -/
theorem indepFun_of_clusterIncrement_of_measurable_left {Ω ι S : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace S] {P : Measure Ω} {m : MeasurableSpace Ω}
    {X : Ω → S} {Δ : Ω → ι → ℝ}
    (hI : Indep (MeasurableSpace.comap Δ inferInstance) m P) (hX : Measurable[m] X) :
    IndepFun X Δ P := (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left hI.symm hX.comap_le)

end LevyProbe
