module

public import Gaussian.DysonRankFilteredCluster

/-! The entire safe prefix at a deterministic grid node is a past observation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The stopped grid test uses only adapted events at the current and previous nodes. -/
theorem indepFun_dysonCluster_grid_active_of_filtration
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {t : ℕ → ℝ≥0} (ht : Monotone t)
    (G : ℕ → Set Ω) (j : ℕ) {X Δ : Ω → ι → ℝ}
    (hG : ∀ l ≤ j, MeasurableSet[ℱ (t l)] (G l)) (hX : Measurable[ℱ (t j)] X)
    (hI : Indep (MeasurableSpace.comap Δ inferInstance) (ℱ (t j)) P) :
    let A : Set Ω := {w | ∀ l ≤ j, w ∈ G l}
    IndepFun (fun w => (A.indicator (fun _ : Ω => (1:ℝ)) w,A.indicator X w)) Δ P := by
  intro A
  have hA : MeasurableSet[ℱ (t j)] A := by
    have he : A = ⋂ l : Fin (j+1), G l.val := by
      ext w
      simp only [A,mem_ofPred_eq,mem_iInter]
      exact ⟨fun h l => h l.val (Nat.le_of_lt_succ l.isLt),fun h l hl => h ⟨l,Nat.lt_succ_of_le hl⟩⟩
    rw [he]
    let _ : MeasurableSpace Ω := ℱ (t j)
    exact MeasurableSet.iInter fun l => ℱ.mono (ht (Nat.le_of_lt_succ l.isLt)) _ (hG l.val (Nat.le_of_lt_succ l.isLt))
  have hActive : Measurable[ℱ (t j)]
      (fun w => (A.indicator (fun _ : Ω => (1:ℝ)) w,A.indicator X w)) := by
    let _ : MeasurableSpace Ω := ℱ (t j)
    exact (measurable_const.indicator hA).prodMk (hX.indicator hA)
  exact indepFun_of_clusterIncrement_of_measurable_left hI hActive

end LevyProbe
