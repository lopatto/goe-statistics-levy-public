module

public import Gaussian.GOEOddHermiteAtomUpdate
import Gaussian.GOEAtomCoefficient
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-! The leading odd GOE atom coefficient is the determinant of the augmented
inverse paired with the real atom features. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory TauCeti
open scoped BigOperators Matrix NNReal Topology

namespace LevyProbe

/-- The finite-rank formula for the limiting real-atom matrix in odd size. -/
def goeOddAtomLimitMatrix {k : ℕ} (p : ℕ) (a : Fin k → ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  let P := goeExtendedAtomFeatures (p + 1) a
  Matrix.fromBlocks 0 0 0 (goeAtomSigns a) + Pᵀ * (goeExtendedSkewMoment (p + 1) volume)⁻¹ * P

/-- The continuous extended skew moment is invertible in odd GOE size. -/
theorem goeExtendedSkewMoment_volume_det_isUnit {p : ℕ} (hp : Even p) :
    IsUnit (goeExtendedSkewMoment (p + 1) volume).det := by
  have h := congrArg Matrix.det (goeExtendedSkewMoment_volume_eq_augmented hp)
  rw [Matrix.det_submatrix_equiv_self] at h
  rw [h]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_oddHermiteAugmentedSkewMoment hp)

private theorem det_goeExtendedSkewMoment_atom {p k : ℕ} (hp : Even p)
    (a : Fin k → ℝ) (t : ℝ≥0) (ht : t ≠ 0) :
    let P := goeExtendedAtomFeatures (p + 1) a
    let M := goeExtendedSkewMoment (p + 1) volume
    (goeExtendedSkewMoment (p + 1) (goeAtomMeasure a t)).det =
      M.det * (t : ℝ) ^ (2 * k) *
        (goeAtomUpdateInverse a t + Pᵀ * M⁻¹ * P).det := by
  intro P M
  let Q := goeAtomUpdate a t
  let G := Pᵀ * M⁻¹ * P
  have hQ := goeAtomUpdate_mul_inverse a (t := (t : ℝ)) (by exact_mod_cast ht)
  have hF : goeExtendedSkewMoment (p + 1) (goeAtomMeasure a t) = M + P * (Q * Pᵀ) := by
    rw [goeExtendedSkewMoment_atom_eq_update]
    exact congrArg (fun A => M + A) (Matrix.mul_assoc _ _ _)
  rw [hF, Matrix.det_add_mul _ _ (goeExtendedSkewMoment_volume_det_isUnit hp)]
  have hN : 1 + Q * Pᵀ * M⁻¹ * P = Q * (goeAtomUpdateInverse a t + G) := by
    rw [Matrix.mul_add, hQ]
    simp only [G, Matrix.mul_assoc]
  rw [hN, Matrix.det_mul, det_goeAtomUpdate, mul_assoc]

private theorem tendsto_goeAtomUpdateInverse_atTop {k : ℕ} (a : Fin k → ℝ) :
    Tendsto (goeAtomUpdateInverse a) atTop (𝓝 (Matrix.fromBlocks 0 0 0 (goeAtomSigns a))) := by
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  rcases i with (i | i) <;> rcases j with (j | j)
  · exact tendsto_const_nhds
  · change Tendsto (fun t : ℝ => -t⁻¹ * (1 : Matrix (Fin k) (Fin k) ℝ) i j) atTop (𝓝 0)
    simpa only [zero_mul, neg_zero] using
      (tendsto_inv_atTop_zero.neg.mul_const ((1 : Matrix (Fin k) (Fin k) ℝ) i j))
  · change Tendsto (fun t : ℝ => t⁻¹ * (1 : Matrix (Fin k) (Fin k) ℝ) i j) atTop (𝓝 0)
    simpa only [zero_mul] using
      (tendsto_inv_atTop_zero.mul_const ((1 : Matrix (Fin k) (Fin k) ℝ) i j))
  · exact tendsto_const_nhds

private theorem tendsto_goeExtendedSkewMoment_normalized_det {p k : ℕ} (hp : Even p)
    (a : Fin k → ℝ) :
    Tendsto (fun t : ℝ => (goeExtendedSkewMoment (p + 1) (goeAtomMeasure a t.toNNReal)).det /
      ((goeExtendedSkewMoment (p + 1) volume).det * t ^ (2 * k))) atTop
        (𝓝 (goeOddAtomLimitMatrix p a).det) := by
  let P := goeExtendedAtomFeatures (p + 1) a
  let G := Pᵀ * (goeExtendedSkewMoment (p + 1) volume)⁻¹ * P
  have hDet : Tendsto (fun t => (goeAtomUpdateInverse a t + G).det) atTop
      (𝓝 (goeOddAtomLimitMatrix p a).det) :=
    (continuous_id.matrix_det.tendsto _).comp ((tendsto_goeAtomUpdateInverse_atTop a).add tendsto_const_nhds)
  refine hDet.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hNN : t.toNNReal ≠ 0 := by exact ne_of_gt (Real.toNNReal_pos.mpr ht)
  have hM := (goeExtendedSkewMoment_volume_det_isUnit hp).ne_zero
  have h := det_goeExtendedSkewMoment_atom hp a t.toNNReal hNN
  dsimp only at h
  rw [Real.coe_toNNReal t ht.le] at h
  rw [h]
  field_simp [hM, ht.ne']
  rfl

/-- `universalityperturbation2`: the square of the actual odd GOE factorial
density coefficient is the augmented real-atom determinant. -/
theorem sq_goeAtomPartitionCoefficient_odd_eq_limitMatrix {p k : ℕ} (hp : Even p)
    (a : Fin k → ℝ) :
    (goeAtomPartitionCoefficient (p + 1) a) ^ 2 = (goeOddAtomLimitMatrix p a).det := by
  let n := p + 1
  let F (x : Fin n → ℝ) := |(hermiteEvaluationMatrix n x).det|
  let Z := goeAbsHermitePartition n volume
  have hTie (x : Fin n → ℝ) (hx : ¬Function.Injective x) : F x = 0 := by
    unfold F hermiteEvaluationMatrix
    rw [det_evaluationMatrix_eq_zero_of_not_injective _ _ hx, abs_zero]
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
  have hDet := tendsto_goeExtendedSkewMoment_normalized_det hp a
  refine tendsto_nhds_unique hSquared (hDet.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hRatio := sq_goeAbsHermitePartition_odd_atom_ratio hp a t.toNNReal
  calc
    _ = ((goeExtendedSkewMoment n (goeAtomMeasure a t.toNNReal)).det /
        (goeExtendedSkewMoment n volume).det) / (t ^ k) ^ 2 := by rw [div_div, ← pow_mul, Nat.mul_comm]
    _ = _ := by
      rw [← hRatio, div_pow (goeAbsHermitePartition n (goeAtomMeasure a t.toNNReal) / t ^ k) Z,
        div_pow (goeAbsHermitePartition n (goeAtomMeasure a t.toNNReal)) (t ^ k),
        div_pow (goeAbsHermitePartition n (goeAtomMeasure a t.toNNReal)) Z, div_div, div_div, mul_comm]

end LevyProbe
