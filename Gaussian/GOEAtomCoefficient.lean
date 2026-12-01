module

public import Gaussian.GOEAtomPartition
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-! The leading positive Hermite partition coefficient has square equal to
the raw GOE kernel determinant. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory TauCeti
open scoped BigOperators NNReal Topology

namespace LevyProbe

/-- The contribution of assignments with as many occupied coordinates as
there are inserted atoms, normalized by the continuous Hermite partition. -/
def goeAtomPartitionCoefficient {k : ℕ} (n : ℕ) (a : Fin k → ℝ) : ℝ :=
  (∑ σ : Fin n → Option (Fin k), if goeAtomCount σ = k then
    ∫ x : Fin n → ℝ, |(hermiteEvaluationMatrix n x).det| ∂(Measure.pi fun i => goeAtomFactor a (σ i))
    else 0) / goeAbsHermitePartition n volume

/-- `universalityperturbation2`: for even size, the normalized leading
atom coefficient has the squared matrix-kernel expression in raw
oscillator coordinates. -/
theorem sq_goeAtomPartitionCoefficient_eq_rawKernel {k m : ℕ}
    (hm : 0 < m) (a : Fin k → ℝ) :
    (goeAtomPartitionCoefficient (m * 2) a) ^ 2 =
      (Matrix.of fun i j : Fin k × Fin 2 =>
        goeHermiteRawKernel (m * 2) (a i.1) (a j.1) i.2 j.2).det := by
  let n := m * 2
  let F (x : Fin n → ℝ) := |(hermiteEvaluationMatrix n x).det|
  let Z := goeAbsHermitePartition n volume
  have hn : 0 < n := by unfold n; omega
  have he : Even n := ⟨m,by unfold n; omega⟩
  have hTie (x : Fin n → ℝ) (hx : ¬Function.Injective x) : F x = 0 := by
    unfold F hermiteEvaluationMatrix
    rw [det_evaluationMatrix_eq_zero_of_not_injective _ _ hx,abs_zero]
  have hIntegrable (σ : Fin n → Option (Fin k)) :
      Integrable F (Measure.pi fun i => goeAtomFactor a (σ i)) := by
    have hH (i j : Fin n) : Integrable (hermiteFunction i) (goeAtomFactor a (σ j)) := by
      cases σ j with
      | none => exact integrable_hermiteFunction i
      | some l => exact integrable_dirac eNorm_lt_top
    exact (integrable_det_evaluationMatrix_pi (fun i : Fin n => hermiteFunction i) hH).abs
  have hAtom := tendsto_integral_pi_goeAtomMeasure_scaled a F hTie hIntegrable
  have hSquared : Tendsto (fun t : ℝ => ((goeAbsHermitePartition n (goeAtomMeasure a t.toNNReal) /
        t ^ k) / Z) ^ 2) atTop (𝓝 ((goeAtomPartitionCoefficient n a) ^ 2)) :=
    (hAtom.div_const Z).pow 2
  have hDet := tendsto_goeAtomHermiteSkewMoment_normalized_det a hn he
  refine tendsto_nhds_unique hSquared (hDet.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hRatio :
      (goeAbsHermitePartition n (goeAtomMeasure a t.toNNReal) / Z) ^ 2 =
        (goeAtomHermiteSkewMoment n a t.toNNReal).det / (hermiteSkewMomentMatrix n).det :=
    sq_goeAbsHermitePartition_atom_ratio m a t.toNNReal
  calc
    _ = ((goeAtomHermiteSkewMoment n a t.toNNReal).det / (hermiteSkewMomentMatrix n).det) /
        (t ^ k) ^ 2 := by rw [div_div,← pow_mul,Nat.mul_comm]
    _ = _ := by rw [← hRatio,div_pow (goeAbsHermitePartition n (goeAtomMeasure a t.toNNReal) / t ^ k) Z,
      div_pow (goeAbsHermitePartition n (goeAtomMeasure a t.toNNReal)) (t ^ k),
      div_pow (goeAbsHermitePartition n (goeAtomMeasure a t.toNNReal)) Z,div_div,div_div,mul_comm]

end LevyProbe
