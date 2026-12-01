module

public import Gaussian.ScalarEquation
public import Reduction.Contracts

/-! Upper-half-plane subordination for the finite matrix convention used in Section 3. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- `mn`: normalized trace is the average of the scalar resolvent poles,
with eigenvalues counted with multiplicity. -/
theorem traceResolvent_eq_stieltjesVector {n : ℕ} (x : UpperEntries n) (E η : ℝ) :
    traceResolvent x E η = stieltjesVector (eigenvalue x) ((E : ℂ) + (η : ℂ) * Complex.I) := by
  classical
  let b := (symmetricFill_isHermitian x).eigenvectorBasis
  have hnorm (k : Fin n) : ∑ i, b k i * b k i = (1 : ℝ) := by
    simp only [← pow_two]
    rw [← EuclideanSpace.real_norm_sq_eq]
    rw [b.orthonormal.norm_eq_one k, one_pow]
  unfold traceResolvent diagonalResolvent resolventEntry stieltjesVector
  rw [Finset.sum_comm]
  simp only [Fintype.card_fin, div_eq_mul_inv, sub_add_eq_sub_sub]
  rw [mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  change (∑ i, ((b k i * b k i : ℝ) : ℂ) *
        (((eigenvalue x k : ℂ) - (E : ℂ) - (η : ℂ) * Complex.I)⁻¹)) = _
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one, one_mul]

/-- `mn`: the imaginary trace is the normalized sum of the spectral Poisson profiles. -/
theorem traceResolvent_im_eq_sum {n : ℕ} (x : UpperEntries n) (E η : ℝ) :
    (traceResolvent x E η).im = (∑ j, η / ((eigenvalue x j - E) ^ 2 + η ^ 2)) / (n : ℝ) := by
  rw [traceResolvent_eq_stieltjesVector, stieltjesVector_im, Fintype.card_fin, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.mul_im,
    Complex.mul_re, Complex.normSq_apply, pow_two]

/-- `mgi`: the scalar equation has a unique solution at
positive height for nonnegative semicircle variance time. -/
theorem existsUnique_subordinationAt {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    ∃! m : ℂ, SubordinationAt x s E η m := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  have hz : 0 < z.im := by simpa [z, Complex.mul_im] using hη
  have hconvert (m : ℂ) : SubordinationAt x s E η m ↔
      0 < m.im ∧
        m = ((Fintype.card (Fin n) : ℕ) : ℂ)⁻¹ *
          ∑ i, ((eigenvalue x i : ℂ) - z - (s : ℂ) * m)⁻¹ := by
    have hw : ((E + s * m.re : ℝ) : ℂ) + ((η + s * m.im : ℝ) : ℂ) * Complex.I =
        z + (s : ℂ) * m := by
      apply Complex.ext <;>
        simp [z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    simp only [SubordinationAt, traceResolvent_eq_stieltjesVector, hw, stieltjesVector,
      sub_add_eq_sub_sub]
  obtain ⟨m, hm, huniq⟩ := freeConv_existsUnique (eigenvalue x) hs hz
  exact ⟨m, (hconvert m).mpr hm, fun y hy => huniq y ((hconvert y).mp hy)⟩

/-- `mgi`: the totalized transform selects the actual unique solution at
positive height. -/
theorem freeStieltjes_isSubordination {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    SubordinationAt x s E η (freeStieltjes x s E η) := by
  classical
  have hex := existsUnique_subordinationAt hn x (E := E) hs hη
  unfold freeStieltjes
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex.exists

end LevyProbe
