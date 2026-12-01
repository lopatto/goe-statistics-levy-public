module

public import Gaussian.MatrixBrownianNoncollisionStop

/-! Measurability of the stopped matrix sample under the Brownian path law. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- An a.e. measurable sequence remains a.e. measurable at its capped first-exit index. -/
theorem aemeasurable_dysonGridStopped {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {x : ℕ → Ω → X} (hx : ∀ j, AEMeasurable (x j) P)
    {K : Set X} (hK : MeasurableSet K) (m : ℕ) :
    AEMeasurable (fun ω => x (dysonGridStopIndex (fun j => x j ω ∈ K) m) ω) P := by
  let x' (j : ℕ) := (hx j).mk (x j)
  have hxm (j : ℕ) : Measurable (x' j) := (hx j).measurable_mk
  let J (ω : Ω) := dysonGridStopIndex (fun j => x' j ω ∈ K) m
  have hJ : Measurable J := measurable_dysonGridStopIndex hxm hK m
  have hSelect : Measurable (fun ω => x' (J ω) ω) := by
    intro A hA
    have hEq : (fun ω => x' (J ω) ω) ⁻¹' A =
        ⋃ j, J ⁻¹' ({j} : Set ℕ) ∩ (x' j) ⁻¹' A := by
      ext ω
      constructor
      · intro h
        exact Set.mem_iUnion.2 ⟨J ω, rfl, h⟩
      · intro h
        obtain ⟨j, hj, hA'⟩ := Set.mem_iUnion.1 h
        change J ω = j at hj
        change x' (J ω) ω ∈ A
        rwa [hj]
    rw [hEq]
    exact MeasurableSet.iUnion fun j =>
      (hJ (measurableSet_singleton j)).inter (hxm j hA)
  refine hSelect.aemeasurable.congr ?_
  filter_upwards [ae_all_iff.2 (fun j => (hx j).ae_eq_mk)] with ω hω
  have hCheck : (fun j => x' j ω ∈ K) = (fun j => x j ω ∈ K) := by
    funext j
    rw [hω j]
  unfold J
  rw [hCheck]
  exact (hω _).symm

/-- The actual stopped upper matrix coordinates are a.e. measurable under the matrix Brownian
law, even when the given coordinate processes are represented by a.e. measurable versions. -/
theorem aemeasurable_realUpperEntries_matrixBrownian_gridStopped {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) {K : Set (UpperEntries n)} (hK : MeasurableSet K) (m : ℕ) :
    let x (j : ℕ) (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t j) ω)
    AEMeasurable (fun ω => x (dysonGridStopIndex (fun j => x j ω ∈ K) m) ω) P := by
  intro x
  refine aemeasurable_dysonGridStopped (x := x) (fun j => ?_) hK m
  exact measurable_matrixBrownianPastUpper.comp_aemeasurable
    (measurable_fst.comp_aemeasurable
      (hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ (t j) 0).aemeasurable)

end LevyProbe
