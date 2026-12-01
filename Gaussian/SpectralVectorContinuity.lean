module

public import Gaussian.SpectralMeasureStieltjes
public import Gaussian.GOERigidityAdapter
public import Gaussian.GOEInterlacing
public import Gaussian.SubordinatePoint

/-! The same finite trace is continuous in either particle representation. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- At positive spectral height the finite transform is continuous in its pole vector. -/
theorem continuous_stieltjesVector_vector {n : ℕ} {z : ℂ} (hz : 0 < z.im) :
    Continuous (fun v : Fin n → ℝ => stieltjesVector v z) := by
  unfold stieltjesVector
  exact (continuous_finsetSum _ fun i _ => (continuous_spectralCauchyKernel hz).comp (continuous_apply i)).const_mul _

/-- A coordinatewise particle displacement has a uniform positive-height trace modulus. -/
theorem norm_stieltjesVector_sub_le_of_coordinate_displacement {n : ℕ} (hn : 0 < n)
    {z : ℂ} (hz : 0 < z.im) {v w : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hGap : ∀ i, |v i-w i| ≤ C) :
    ‖stieltjesVector v z-stieltjesVector w z‖ ≤ C/z.im^2 := by
  let f := spectralCauchyKernel z
  have hOne (i : Fin n) : ‖f (v i)-f (w i)‖ ≤ C/z.im^2 := by
    have he : f (v i)-f (w i) = ((w i-v i : ℝ):ℂ)*(f (v i)*f (w i)) := by
      unfold f spectralCauchyKernel
      field_simp [pole_sub_ne_zero_of_im_pos hz (v i),pole_sub_ne_zero_of_im_pos hz (w i)]
      push_cast
      ring
    rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    refine (mul_le_mul (hGap i) (mul_le_mul (norm_spectralCauchyKernel_le_inv_height hz (v i))
      (norm_spectralCauchyKernel_le_inv_height hz (w i)) (norm_nonneg _) (by positivity))
        (by positivity) hC).trans_eq ?_
    ring
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hFactor : ‖(n : ℂ)⁻¹‖ = (n : ℝ)⁻¹ := by
    rw [norm_inv,← Complex.ofReal_natCast,Complex.norm_of_nonneg hN.le]
  simp only [stieltjesVector,Fintype.card_fin]
  change ‖(n : ℂ)⁻¹*(∑ i, f (v i))-(n : ℂ)⁻¹*(∑ i, f (w i))‖ ≤ _
  rw [← mul_sub,← Finset.sum_sub_distrib,norm_mul,hFactor]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hOne i))
    (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ hN.ne',one_mul]

/-- Reindexing the matrix spectrum increasingly preserves the exact finite transform. -/
theorem stieltjesVector_ascendingGOEEigenvalue_eq_eigenvalue {n : ℕ}
    (M : UpperEntries n) (z : ℂ) :
    stieltjesVector (ascendingGOEEigenvalue M) z = stieltjesVector (eigenvalue M) z := by
  let e := (eigenvalueReindex n).trans (Fin.revPerm : Fin n ≃ Fin n)
  let f := fun i : Fin n => spectralCauchyKernel z (ascendingGOEEigenvalue M i)
  have hEq : (fun i : Fin n => spectralCauchyKernel z (eigenvalue M i)) = f ∘ e := by
    funext i
    change spectralCauchyKernel z (eigenvalue M i) =
      spectralCauchyKernel z (sortedEigenvalue M ((eigenvalueReindex n i).rev.rev))
    rw [Fin.rev_rev,sortedEigenvalue_reindex]
  unfold stieltjesVector
  congr 1
  change (∑ i, f i) = ∑ i, spectralCauchyKernel z (eigenvalue M i)
  rw [hEq]
  change (∑ i, f i) = ∑ i, f (e i)
  exact (Equiv.sum_comp e f).symm

/-- The ascending coordinate trace used by the Dyson graph is the actual matrix trace. -/
theorem traceResolvent_eq_stieltjesVector_ascendingGOEEigenvalue {n : ℕ}
    (M : UpperEntries n) (E η : ℝ) :
    traceResolvent M E η = stieltjesVector (ascendingGOEEigenvalue M) ((E : ℂ)+(η : ℂ)*Complex.I) := by
  rw [stieltjesVector_ascendingGOEEigenvalue_eq_eigenvalue,traceResolvent_eq_stieltjesVector]

end LevyProbe
