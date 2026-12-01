module

public import Gaussian.GOE
public import Reduction.SpectrumMeasurability

/-! Orthogonal conjugation and diagonalization of finite Gaussian starts. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace LevyProbe

/-- `momentassumption`: the symmetric matrix determines its upper entries. -/
theorem symmetricFill_injective {n : ℕ} : Function.Injective (symmetricFill (n := n)) := by
  intro x y h
  funext ij
  have hEntry := congrFun (congrFun h ij.1.1) ij.1.2
  simpa only [symmetricFill, min_eq_left ij.2, max_eq_right ij.2] using hEntry

/-- `universalityperturbation2`: upper entries of a matrix with prescribed diagonal. -/
def diagonalEntries {n : ℕ} (v : Fin n → ℝ) : UpperEntries n :=
  fun ij => if ij.1.1 = ij.1.2 then v ij.1.1 else 0

/-- `universalityperturbation2`: diagonal upper entries fill to the usual diagonal matrix. -/
theorem symmetricFill_diagonalEntries {n : ℕ} (v : Fin n → ℝ) :
    symmetricFill (diagonalEntries v) = Matrix.diagonal v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [symmetricFill, diagonalEntries]
  · have hminmax : min i j ≠ max i j := by
      rcases le_total i j with h | h
      · simpa only [min_eq_left h, max_eq_right h] using hij
      · simpa only [min_eq_right h, max_eq_left h] using Ne.symm hij
    simp [symmetricFill, diagonalEntries, hij, hminmax]

/-- `universalityperturbation2`: a real symmetric start is the orthogonal conjugate
of the diagonal matrix of its eigenvalues. -/
theorem orthogonalConjugation_diagonalEigenvalues {n : ℕ} (x : UpperEntries n) :
    orthogonalConjugation (symmetricFill_isHermitian x).eigenvectorUnitary
      (diagonalEntries (eigenvalue x)) = x := by
  apply symmetricFill_injective
  have heigen : eigenvalue x = (symmetricFill_isHermitian x).eigenvalues := rfl
  rw [symmetricFill_orthogonalConjugation, symmetricFill_diagonalEntries, heigen]
  simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using (symmetricFill_isHermitian x).spectral_theorem.symm

/-- `eta0rregular`: orthogonal conjugation preserves the Euclidean operator norm. -/
theorem norm_symmetricFill_orthogonalConjugation {n : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : UpperEntries n) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill (orthogonalConjugation U x))‖ =
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖ := by
  change ‖symmetricFill (orthogonalConjugation U x)‖ = ‖symmetricFill x‖
  rw [symmetricFill_orthogonalConjugation, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul]

/-- `correlation`: orthogonal conjugation preserves the ordered eigenvalues with multiplicity. -/
theorem eigenvalue_orthogonalConjugation {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : UpperEntries n) (i : Fin n) :
    eigenvalue (orthogonalConjugation U x) i = eigenvalue x i := by
  have hU : star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  apply congrFun (((symmetricFill_isHermitian _).eigenvalues_eq_eigenvalues_iff
    (symmetricFill_isHermitian x)).2 ?_) i
  rw [symmetricFill_orthogonalConjugation, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.star_eq_conjTranspose, Matrix.charpoly_mul_comm, ← mul_assoc, hU, one_mul]

/-- `correlation`: the correlation measure depends only on the spectral law. -/
theorem correlation_map_orthogonalConjugation {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (μ : Measure (UpperEntries n)) (k : ℕ) :
    correlation (μ.map (orthogonalConjugation U)) k = correlation μ k := by
  classical
  unfold correlation
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Measure.map_map (Measurable.of_eval fun j => measurable_eigenvalue (ι j))
    (orthogonalConjugation U).continuous.measurable]
  congr 1
  funext x j
  exact eigenvalue_orthogonalConjugation U x (ι j)

/-- `universalityperturbation2`: Gaussian-perturbed spectra agree after diagonalizing the start. -/
theorem correlation_gaussianFrom_diagonalEigenvalues {n : ℕ} (x : UpperEntries n)
    (s : ℝ) (k : ℕ) :
    correlation (gaussianFrom (diagonalEntries (eigenvalue x)) s) k =
      correlation (gaussianFrom x s) k := by
  have h := gaussianFrom_map_orthogonalConjugation (symmetricFill_isHermitian x).eigenvectorUnitary
    (diagonalEntries (eigenvalue x)) s
  rw [orthogonalConjugation_diagonalEigenvalues] at h
  rw [← h, correlation_map_orthogonalConjugation]

end LevyProbe
