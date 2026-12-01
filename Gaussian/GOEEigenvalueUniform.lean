module

public import Gaussian.GOEEigenvalueExpansion

/-! Uniform transfer of the local eigenvalue expansion from diagonal to symmetric matrices. -/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators Matrix

namespace LevyProbe

/-- On upper coordinates, the inverse linear-equivalence action is conjugation by the inverse frame. -/
theorem orthogonalConjugation_inv_apply {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) (w : UpperEntries n) :
    orthogonalConjugation U⁻¹ w = (orthogonalConjugation U).symm w := by
  unfold orthogonalConjugation
  rw [Matrix.UnitaryGroup.symmetricConj_inv]
  rfl

/-- The upper-coordinate sup norm of orthogonal conjugation has a dimension-only bound. -/
theorem norm_orthogonalConjugation_le {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) (w : UpperEntries n) :
    ‖orthogonalConjugation U w‖ ≤ (n : ℝ)^2 * ‖w‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro q
  let V : Matrix (Fin n) (Fin n) ℝ := U
  let W := symmetricFill w
  let i := q.val.1
  let j := q.val.2
  rw [orthogonalConjugation_apply]
  change ‖(V * W * Vᵀ) i j‖ ≤ _
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have hV (a b : Fin n) : ‖V a b‖ ≤ 1 := entry_norm_bound_of_unitary U.property a b
  have hW (a b : Fin n) : ‖W a b‖ ≤ ‖w‖ :=
    norm_le_pi_norm w (⟨(min a b, max a b), min_le_max⟩ : UpperIndex n)
  have hTerm (a b : Fin n) : ‖V i a * W a b * V j b‖ ≤ ‖w‖ := by
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (1 * ‖w‖) * 1 := mul_le_mul
        (mul_le_mul (hV i a) (hW a b) (norm_nonneg _) zero_le_one)
        (hV j b) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ b, ‖∑ a, V i a * W a b * V j b‖ := norm_sum_le _ _
    _ ≤ ∑ _b : Fin n, ∑ _a : Fin n, ‖w‖ :=
      Finset.sum_le_sum fun b _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hTerm a b)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]

/-- The second-order directional expansion has a uniform squared-norm remainder on each compact
set of simple real symmetric matrices, in every exact ordered orthogonal frame. -/
theorem ascendingGOEEigenvalue_perturbation_uniform_on_simple {n : ℕ} {K : Set (UpperEntries n)}
    (hK : IsCompact K) (hSimple : ∀ x ∈ K, StrictMono (ascendingGOEEigenvalue x))
    (i : Fin n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      orthogonalConjugation U (diagonalEntries (ascendingGOEEigenvalue x)) = x →
      ∀ w : UpperEntries n, ‖w‖ < δ →
        let d := ascendingGOEEigenvalue x
        let W := symmetricFill ((orthogonalConjugation U).symm w)
        |ascendingGOEEigenvalue (x+w) i - d i - W i i -
            (∑ j ∈ Finset.univ.erase i, (W i j)^2 / (d i - d j))| ≤ ε * ‖w‖^2 := by
  let C := ((n : ℝ) + 1)^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hSet := hK.image (continuous_ascendingGOEEigenvalues n)
  have hOrdered : ∀ d ∈ (ascendingGOEEigenvalue '' K), StrictMono d := by
    rintro _ ⟨x, hx, rfl⟩
    exact hSimple x hx
  obtain ⟨δ, hδ, hExp⟩ := ascendingGOEEigenvalue_perturbation_uniform hSet hOrdered i
    (div_pos hε (sq_pos_of_pos hC))
  refine ⟨δ/C, div_pos hδ hC, ?_⟩
  intro x hx U hU w hw
  let d := ascendingGOEEigenvalue x
  let w' := (orthogonalConjugation U).symm w
  have hW : ‖w'‖ ≤ C * ‖w‖ := by
    change ‖(orthogonalConjugation U).symm w‖ ≤ _
    rw [← orthogonalConjugation_inv_apply]
    refine (norm_orthogonalConjugation_le U⁻¹ w).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) 2) (norm_nonneg _)
  have hw' : ‖w'‖ < δ := hW.trans_lt (by
    have h := (lt_div_iff₀ hC).1 hw
    rwa [mul_comm] at h)
  have hEig : ascendingGOEEigenvalue (x + w) = ascendingGOEEigenvalue (diagonalEntries d + w') := by
    rw [← ascendingGOEEigenvalue_orthogonalConjugation U (diagonalEntries d + w'),
      map_add, hU, ContinuousLinearEquiv.apply_symm_apply]
  dsimp only
  rw [hEig]
  refine (hExp d ⟨x, hx, rfl⟩ w' hw').trans ?_
  calc
    ε / C^2 * ‖w'‖^2 ≤ ε / C^2 * (C * ‖w‖)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hW _) (by positivity)
    _ = ε * ‖w‖^2 := by field_simp


/-- The rotated diagonal linear term is the trace against the spectral projector.
In particular the term is independent of the choice of ordered eigenframe. -/
theorem trace_ascendingGOESpectralProjector_mul {n : ℕ} {x : UpperEntries n}
    (hx : StrictMono (ascendingGOEEigenvalue x)) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (hU : orthogonalConjugation U (diagonalEntries (ascendingGOEEigenvalue x)) = x)
    (w : UpperEntries n) (i : Fin n) :
    (ascendingGOESpectralProjector x i * symmetricFill w).trace =
      symmetricFill ((orthogonalConjugation U).symm w) i i := by
  rw [ascendingGOESpectralProjector_eq_frame hx U hU, ← orthogonalConjugation_inv_apply,
    symmetricFill_orthogonalConjugation]
  have hInv : (↑(U⁻¹) : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    change star (U : Matrix (Fin n) (Fin n) ℝ) = _
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hInv, Matrix.transpose_transpose]
  let V : Matrix (Fin n) (Fin n) ℝ := U
  let E := Matrix.diagonal (Pi.single i (1 : ℝ))
  let W := symmetricFill w
  change (V * E * Vᵀ * W).trace = (Vᵀ * W * V) i i
  calc
    _ = (V * (E * (Vᵀ * W))).trace := by simp only [Matrix.mul_assoc]
    _ = (E * (Vᵀ * W) * V).trace := Matrix.trace_mul_comm _ _
    _ = (E * (Vᵀ * W * V)).trace := by rw [Matrix.mul_assoc]
    _ = _ := by
      unfold E Matrix.trace
      simp [Matrix.diagonal_mul, Pi.single_apply, ite_mul]

end LevyProbe
