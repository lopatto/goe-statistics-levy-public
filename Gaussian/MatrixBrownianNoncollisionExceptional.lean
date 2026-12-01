module

public import Gaussian.MatrixBrownianDysonRemainder
import Mathlib.MeasureTheory.Integral.Indicator

/-! A measurable small-increment event whose complement has vanishing probability. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace LevyProbe

/-- Almost-sure continuity supplies measurable events on which every sample increment is
small, with the complement probabilities tending to zero. -/
theorem exists_measurable_matrixBrownian_smallIncrements_tendsto_measure_compl
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (T : ℝ≥0) (t : ℕ → ℕ → ℝ≥0) (ht : ∀ k, Monotone (t k)) (m : ℕ → ℕ)
    (hBound : ∀ k, t k (m k) ≤ T)
    (hMesh : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ k in atTop, ∀ j < m k, t k (j+1) - t k j ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    let inc (k j : ℕ) (ω : Ω) := realUpperEntries
      (TauCeti.Probability.matrixBrownian 1 n H₀ B (t k (j+1)) ω -
        TauCeti.Probability.matrixBrownian 1 n H₀ B (t k j) ω)
    ∃ A : ℕ → Set Ω, (∀ k, MeasurableSet (A k)) ∧
      (∀ k, ∀ ω ∈ A k, ∀ j < m k, ‖inc k j ω‖ < δ) ∧
      Tendsto (fun k => P.real (A k)ᶜ) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  intro inc
  have hPre (ij : Fin n × Fin n) : IsPreBrownianReal (B ij) P := (hB ij).toIsPreBrownianReal
  let E (k : ℕ) : Set Ω := {ω | ∀ j < m k, ‖inc k j ω‖ < δ}
  have hE (k : ℕ) : NullMeasurableSet (E k) P := by
    have he : E k = ⋂ j : Fin (m k), (fun ω => ‖inc k j.val ω‖) ⁻¹' Iio δ := by
      ext ω
      simp only [E, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Iio]
      exact ⟨fun h j => h j.val j.isLt, fun h j hj => h ⟨j, hj⟩⟩
    rw [he]
    refine NullMeasurableSet.iInter fun j => ?_
    have hLaw := hasLaw_realUpperEntries_matrixBrownian_sub hPre hInd H₀ (ht k (Nat.le_succ j.val))
    exact hLaw.aemeasurable.norm.nullMeasurableSet_preimage measurableSet_Iio
  let A (k : ℕ) := (toMeasurable P (E k)ᶜ)ᶜ
  have hA (k : ℕ) : MeasurableSet (A k) := (measurableSet_toMeasurable _ _).compl
  have hSub (k : ℕ) : A k ⊆ E k := by
    unfold A
    exact compl_subset_comm.2 (subset_toMeasurable _ _)
  have hEquiv : ∀ᵐ ω ∂P, ∀ k, ω ∈ A k ↔ ω ∈ E k :=
    ae_all_iff.2 fun k => Filter.eventuallyEqSet_iff.1 (hE k).compl_toMeasurable_compl_ae_eq
  have hMeshStrict (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop,
      ∀ j < m k, ((t k (j+1) - t k j : ℝ≥0) : ℝ) < ε := by
    let e : ℝ≥0 := ⟨ε/2, (half_pos hε).le⟩
    filter_upwards [hMesh e (half_pos hε)] with k hk
    intro j hj
    exact (show ((t k (j+1) - t k j : ℝ≥0) : ℝ) ≤ ε/2 from hk j hj).trans_lt (by linarith)
  have hSmall := ae_eventually_small_matrixBrownian_grid_increments hB H₀ T t ht m hBound hMeshStrict
  have hIndLim : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ (A k)ᶜ ↔ ω ∈ (∅ : Set Ω) := by
    filter_upwards [hSmall, hEquiv] with ω hω hEq
    filter_upwards [hω δ hδ] with k hk
    simpa only [mem_compl_iff, mem_empty_iff_false, iff_false, not_not] using (hEq k).2 hk
  have hProb : Tendsto (fun k => P (A k)ᶜ) atTop (𝓝 0) := by
    simpa only [measure_empty] using (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
      atTop MeasurableSet.empty (fun k => (hA k).compl) hIndLim)
  refine ⟨A, hA, fun k ω hω => hSub k hω, ?_⟩
  simpa only [MeasureTheory.measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hProb

end LevyProbe
