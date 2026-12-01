module

public import Gaussian.GOERigidityAdapter
public import Gaussian.GOESpectral
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.Algebra.UnitaryGroup

/-! A measurable ordered orthogonal frame for the eigenvalues of real symmetric matrices. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Rigidity Set
open scoped Matrix BigOperators

namespace LevyProbe

private theorem hermOfPair_injective_real (n : ℕ) :
    Function.Injective (Herm.ofPair : UpperEntries n → Herm ℝ n) := by
  intro x y h
  apply symmetricFill_injective
  have hm : (Herm.ofPair x).toMatrix = (Herm.ofPair y).toMatrix := congrArg Herm.toMatrix h
  simpa only [toMatrix_ofPair_real_eq_symmetricFill] using hm

private theorem exists_orthogonalConjugation_ascending {n : ℕ} (x : UpperEntries n) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ,
      orthogonalConjugation U (diagonalEntries (ascendingGOEEigenvalue x)) = x := by
  obtain ⟨U, hU, he⟩ := exists_unitary_eq_conj_diag (Herm.ofPair x)
  let V : Matrix.orthogonalGroup (Fin n) ℝ := ⟨U, hU⟩
  let a := ascendingGOEEigenvalue x
  have hDiag : Herm.diag (eigVec (Herm.ofPair x)) = (Herm.ofPair (diagonalEntries a) : Herm ℝ n) := by
    rw [eigVec_ofPair_real_eq_ascendingGOEEigenvalue]
    exact herm_diag_real_eq_ofPair _
  rw [hDiag] at he
  unfold Herm.conj Herm.ofMatrix at he
  rw [toMatrix_ofPair_real_eq_symmetricFill, symmetricFill_diagonalEntries,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at he
  have hcoord := hermOfPair_injective_real n he
  refine ⟨V, funext fun q => ?_⟩
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A q.val.1 q.val.2)
    (symmetricFill_orthogonalConjugation V (diagonalEntries a))
  rw [symmetricFill_diagonalEntries] at h
  exact (by
    simpa only [symmetricFill, min_eq_left q.property, max_eq_right q.property, V] using h :
      orthogonalConjugation V (diagonalEntries a) q = (U * Matrix.diagonal a * Uᵀ) q.val.1 q.val.2).trans
        (congrFun hcoord q).symm

/-- Every real symmetric matrix has a Borel choice of orthogonal frame
in ascending eigenvalue order, including at repeated eigenvalues. -/
theorem exists_measurable_orthogonalConjugation_ascending (n : ℕ) :
    ∃ U : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ, Measurable U ∧
      ∀ x, orthogonalConjugation (U x) (diagonalEntries (ascendingGOEEigenvalue x)) = x := by
  let O := Matrix.orthogonalGroup (Fin n) ℝ
  let F (x : UpperEntries n) (U : O) := dist
    (orthogonalConjugation U (diagonalEntries (ascendingGOEEigenvalue x))) x
  let : PolishSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (PolishSpace (Fin n → Fin n → ℝ))
  let : PolishSpace O := (TauCeti.Matrix.isCompact_unitaryGroup (n := Fin n) (𝕜 := ℝ)).isClosed.polishSpace
  have hD : Continuous (fun x : UpperEntries n => diagonalEntries (ascendingGOEEigenvalue x)) := by
    apply continuous_pi
    intro q
    unfold diagonalEntries
    split_ifs
    · exact (continuous_apply q.val.1).comp (continuous_ascendingGOEEigenvalues n)
    · exact continuous_const
  have hF : Continuous (Function.uncurry F) :=
    ((continuous_joint_orthogonalConjugation n).comp
      (continuous_snd.prodMk (hD.comp continuous_fst))).dist continuous_fst
  have hM (x : UpperEntries n) : ∃ u : O, IsMinOn (F x) univ u := by
    obtain ⟨u, hu⟩ := exists_orthogonalConjugation_ascending x
    refine ⟨u, isMinOn_univ_iff.2 fun v => ?_⟩
    unfold F
    rw [hu, dist_self]
    exact dist_nonneg
  obtain ⟨U, hU, hMin⟩ := hF.exists_measurable_isMinOn hM
  refine ⟨U, hU, fun x => ?_⟩
  obtain ⟨V, hV⟩ := exists_orthogonalConjugation_ascending x
  have h := isMinOn_univ_iff.mp (hMin x) V
  unfold F at h
  rw [hV, dist_self] at h
  exact dist_le_zero.mp h

end LevyProbe
