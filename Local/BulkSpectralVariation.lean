module

public import Limiting.StieltjesMeasure
public import Reduction.Contracts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Comparison.ResolventHeight

/-! Stieltjes variation bounds for the actual finite matrix and its diagonal. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- Each diagonal is a probability-weighted resolvent transform by the
normalization of its local spectral weights. -/
theorem norm_diagonalResolvent_sub_spectral_le {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E E' η η' : ℝ) (hη : 0 < η) (hη' : 0 < η') :
    ‖diagonalResolvent x i E η - diagonalResolvent x i E' η'‖ ≤
      ‖((E : ℂ)+Complex.I*(η : ℂ))-((E' : ℂ)+Complex.I*(η' : ℂ))‖/(η*η') := by
  let z : ℂ := (E : ℂ)+Complex.I*(η : ℂ)
  let w : ℂ := (E' : ℂ)+Complex.I*(η' : ℂ)
  let b := (symmetricFill_isHermitian x).eigenvectorBasis
  let kernel (v : ℂ) (k : Fin n) := ((eigenvalue x k : ℂ)-v)⁻¹
  have hzIm : z.im = η := by simp [z, Complex.mul_im]
  have hwIm : w.im = η' := by simp [w, Complex.mul_im]
  have hz (k : Fin n) : (eigenvalue x k : ℂ)-(E : ℂ)-(η : ℂ)*Complex.I =
      (eigenvalue x k : ℂ)-z := by unfold z; ring
  have hw (k : Fin n) : (eigenvalue x k : ℂ)-(E' : ℂ)-(η' : ℂ)*Complex.I =
      (eigenvalue x k : ℂ)-w := by unfold w; ring
  have hb : ∑ k, (b k i)^2 = 1 := by
    simpa [EuclideanSpace.inner_single_right, PiLp.norm_single] using
      b.sum_sq_inner_right (EuclideanSpace.single i (1 : ℝ))
  have hdiag : diagonalResolvent x i E η - diagonalResolvent x i E' η' =
      ∑ k, (((b k i)^2 : ℝ) : ℂ)*(kernel z k-kernel w k) := by
    unfold diagonalResolvent resolventEntry
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hz k, hw k]
    simp [kernel, b, div_eq_mul_inv, mul_sub, pow_two]
  rw [hdiag]
  refine (norm_sum_le _ _).trans ?_
  let cap := ‖z-w‖/(η*η')
  have hcap (k : Fin n) : ‖kernel z k-kernel w k‖ ≤ cap := by
    have h := norm_stieltjes_kernel_sub_le (eigenvalue x k)
      (hzIm ▸ hη) (hwIm ▸ hη')
    simpa only [kernel, cap, hzIm, hwIm] using h
  calc
    _ ≤ ∑ k, (b k i)^2*cap := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hcap k) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hb, one_mul]

/-- The normalized trace has the same variation bound, independently of
matrix size. -/
theorem norm_traceResolvent_sub_spectral_le {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    (E E' η η' : ℝ) (hη : 0 < η) (hη' : 0 < η') :
    ‖traceResolvent x E η - traceResolvent x E' η'‖ ≤
      ‖((E : ℂ)+Complex.I*(η : ℂ))-((E' : ℂ)+Complex.I*(η' : ℂ))‖/(η*η') := by
  let L := ‖((E : ℂ)+Complex.I*(η : ℂ))-((E' : ℂ)+Complex.I*(η' : ℂ))‖/(η*η')
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold traceResolvent
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hN).2
  calc
    _ ≤ ∑ i, ‖diagonalResolvent x i E η-diagonalResolvent x i E' η'‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum fun i _ =>
      norm_diagonalResolvent_sub_spectral_le x i E E' η η' hη hη'
    _ = _ := by simp [nsmul_eq_mul,L,mul_comm]

/-- Every normalized trace is bounded by the reciprocal height. -/
theorem norm_traceResolvent_le_inv_height {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    (E η : ℝ) (hη : 0 < η) : ‖traceResolvent x E η‖ ≤ η⁻¹ := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold traceResolvent
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hN).2
  calc
    _ ≤ ∑ i, ‖diagonalResolvent x i E η‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, η⁻¹ := Finset.sum_le_sum fun i _ =>
      norm_resolventEntry_le_inv_height x i i E hη
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

end LevyProbe
