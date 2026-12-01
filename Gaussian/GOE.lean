module

public import Reduction.Ensembles
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Measure

/-! The law and orthogonal invariance of the manuscript's normalized GOE. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace LevyProbe

/-- `vmatrix`: the upper coordinates of Tau Ceti's GOE have the manuscript product law. -/
theorem goeMeasure_map_upperCoordinates (n : ℕ) :
    (TauCeti.Probability.goeMeasure n).map (TauCeti.symmetricCoordinates n) = goe n := by
  rw [TauCeti.Probability.map_symmetricCoordinates_goeMeasure, goe]
  congr 1
  funext ij
  by_cases h : ij.1.1 = ij.1.2 <;> simp [h] <;> rfl

/-- `vmatrix`: the inverse coordinates fill the lower triangle by reflection. -/
theorem upperCoordinates_symm_eq_symmetricFill {n : ℕ} (x : UpperEntries n) :
    ((TauCeti.symmetricCoordinates n).symm x : Matrix (Fin n) (Fin n) ℝ) =
      symmetricFill x := by
  ext i j
  rcases le_total i j with hij | hji
  · rw [TauCeti.coe_symmetricCoordinates_symm_apply_of_le n x hij]
    simp [symmetricFill, min_eq_left hij, max_eq_right hij]
  · rw [TauCeti.coe_symmetricCoordinates_symm_apply_of_ge n x hji]
    simp [symmetricFill, min_eq_right hji, max_eq_left hji]

/-- `vmatrix`: symmetric filling transports the manuscript law to Tau Ceti's GOE. -/
theorem goe_map_upperCoordinates_symm (n : ℕ) :
    (goe n).map (TauCeti.symmetricCoordinates n).symm = TauCeti.Probability.goeMeasure n := by
  have h := MeasurableEquiv.map_symm_map (μ := TauCeti.Probability.goeMeasure n)
    (TauCeti.symmetricCoordinatesMeasurableEquiv n)
  simpa only [TauCeti.symmetricCoordinatesMeasurableEquiv_coe,
    TauCeti.symmetricCoordinatesMeasurableEquiv_symm_coe, goeMeasure_map_upperCoordinates] using h

/-- `vmatrix`: the manuscript law is the rescaled standard Gaussian upper product law. -/
theorem goe_eq_map_standardGaussian (n : ℕ) :
    goe n = (Measure.pi fun _ : UpperIndex n => gaussianReal 0 1).map
      (fun x ij => (Real.sqrt n)⁻¹ * ((if ij.1.1 = ij.1.2 then Real.sqrt 2 else 1) * x ij)) := by
  rw [← goeMeasure_map_upperCoordinates, TauCeti.Probability.goeMeasure_eq_map_pi_upperTriangle,
    Measure.map_map (TauCeti.symmetricCoordinates n).continuous.measurable (by fun_prop)]
  congr 1
  funext x
  exact (TauCeti.symmetricCoordinates n).apply_symm_apply _

/-- `universalityperturbation2`: orthogonal conjugation typed on upper entries. -/
def orthogonalConjugation {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    UpperEntries n ≃L[ℝ] UpperEntries n :=
  ((TauCeti.symmetricCoordinates n).symm.trans
    (Matrix.UnitaryGroup.symmetricConj U).toContinuousLinearEquiv).trans
      (TauCeti.symmetricCoordinates n)

/-- `universalityperturbation2`: the upper-entry conjugation gives ambient conjugation. -/
theorem symmetricFill_orthogonalConjugation {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : UpperEntries n) :
    symmetricFill (orthogonalConjugation U x) =
      (U : Matrix (Fin n) (Fin n) ℝ) * symmetricFill x * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  rw [← upperCoordinates_symm_eq_symmetricFill, orthogonalConjugation]
  change (((TauCeti.symmetricCoordinates n).symm
    ((TauCeti.symmetricCoordinates n) (Matrix.UnitaryGroup.symmetricConj U
      ((TauCeti.symmetricCoordinates n).symm x)))) : Matrix (Fin n) (Fin n) ℝ) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, Matrix.UnitaryGroup.coe_symmetricConj_apply,
    upperCoordinates_symm_eq_symmetricFill]

/-- Entrywise expression of the conjugation on upper coordinates. -/
theorem orthogonalConjugation_apply {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : UpperEntries n) (q : UpperIndex n) :
    orthogonalConjugation U x q =
      ((U : Matrix (Fin n) (Fin n) ℝ) * symmetricFill x *
        (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) q.val.1 q.val.2 := by
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A q.val.1 q.val.2)
    (symmetricFill_orthogonalConjugation U x)
  simpa only [symmetricFill, min_eq_left q.property, max_eq_right q.property] using h

/-- Orthogonal conjugation is jointly continuous in the frame and the matrix entries. -/
theorem continuous_joint_orthogonalConjugation (n : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ × UpperEntries n =>
      orthogonalConjugation p.1 p.2) := by
  apply continuous_pi
  intro q
  have hSub : Continuous (fun U : Matrix.orthogonalGroup (Fin n) ℝ =>
      (U : Matrix (Fin n) (Fin n) ℝ)) := continuous_subtype_val
  have hU (i j : Fin n) : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ × UpperEntries n =>
      (p.1 : Matrix (Fin n) (Fin n) ℝ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (hSub.comp continuous_fst))
  have hX (i j : Fin n) : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ × UpperEntries n =>
      symmetricFill p.2 i j) := (continuous_apply (⟨(min i j, max i j), min_le_max⟩ : UpperIndex n)).comp continuous_snd
  simp_rw [orthogonalConjugation_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact continuous_finsetSum _ fun j _ =>
    (continuous_finsetSum _ fun k _ => (hU _ _).mul (hX _ _)).mul (hU _ _)

/-- `universalityperturbation2`: orthogonal conjugation preserves the manuscript's GOE. -/
theorem measurePreserving_orthogonalConjugation_goe {n : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (orthogonalConjugation U) (goe n) (goe n) := by
  have hFrom : MeasurePreserving (TauCeti.symmetricCoordinates n).symm
      (goe n) (TauCeti.Probability.goeMeasure n) :=
    ⟨(TauCeti.symmetricCoordinates n).symm.continuous.measurable, goe_map_upperCoordinates_symm n⟩
  have hTo : MeasurePreserving (TauCeti.symmetricCoordinates n)
      (TauCeti.Probability.goeMeasure n) (goe n) :=
    ⟨(TauCeti.symmetricCoordinates n).continuous.measurable, goeMeasure_map_upperCoordinates n⟩
  exact hTo.comp ((TauCeti.Probability.measurePreserving_symmetricConj_goeMeasure U).comp hFrom)

/-- `universalityperturbation2`: conjugating a Gaussian perturbation conjugates its start. -/
theorem gaussianFrom_map_orthogonalConjugation {n : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : UpperEntries n) (s : ℝ) :
    (gaussianFrom x s).map (orthogonalConjugation U) =
      gaussianFrom (orthogonalConjugation U x) s := by
  unfold gaussianFrom
  let f : UpperEntries n → UpperEntries n := fun w i =>
    orthogonalConjugation U x i + Real.sqrt s * w i
  have hf : Measurable f := by unfold f; fun_prop
  conv_rhs => rw [← (measurePreserving_orthogonalConjugation_goe U).map_eq]
  rw [Measure.map_map (orthogonalConjugation U).continuous.measurable (by fun_prop),
    Measure.map_map hf (orthogonalConjugation U).continuous.measurable]
  congr 1
  funext w
  change orthogonalConjugation U (x + Real.sqrt s • w) =
    orthogonalConjugation U x + Real.sqrt s • orthogonalConjugation U w
  rw [map_add, map_smul]

end LevyProbe
