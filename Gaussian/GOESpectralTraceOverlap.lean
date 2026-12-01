module

public import Gaussian.GOELoopSpectral
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The eigenbasis overlap identities for the spectral trace Taylor bound. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace LevyProbe

/-- The squared overlap of two real orthonormal eigenvectors. -/
def eigenbasisOverlapSquare {n : ℕ} (x y : UpperEntries n) (i j : Fin n) : ℝ :=
  (∑ k, (symmetricFill_isHermitian x).eigenvectorBasis i k *
    (symmetricFill_isHermitian y).eigenvectorBasis j k)^2

theorem eigenbasisOverlapSquare_nonneg {n : ℕ} (x y : UpperEntries n) (i j : Fin n) :
    0 ≤ eigenbasisOverlapSquare x y i j :=
  sq_nonneg _

theorem sum_eigenbasisOverlapSquare_right {n : ℕ} (x y : UpperEntries n) (i : Fin n) :
    (∑ j, eigenbasisOverlapSquare x y i j) = 1 := by
  let a := (symmetricFill_isHermitian x).eigenvectorBasis
  let b := (symmetricFill_isHermitian y).eigenvectorBasis
  have h := b.sum_sq_inner_left (a i)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    a.orthonormal.norm_eq_one i, one_pow] at h
  calc
    _ = ∑ j, (∑ k, b j k * a i k)^2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change (∑ k, a i k * b j k)^2 = _
      congr 1
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ = _ := h

theorem sum_eigenbasisOverlapSquare_left {n : ℕ} (x y : UpperEntries n) (j : Fin n) :
    (∑ i, eigenbasisOverlapSquare x y i j) = 1 := by
  let a := (symmetricFill_isHermitian x).eigenvectorBasis
  let b := (symmetricFill_isHermitian y).eigenvectorBasis
  have h := a.sum_sq_inner_right (b j)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    b.orthonormal.norm_eq_one j, one_pow] at h
  calc
    _ = ∑ i, (∑ k, b j k * a i k)^2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∑ k, a i k * b j k)^2 = _
      congr 1
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ = _ := h

theorem sum_right_mul_eigenbasisOverlapSquare {n : ℕ} (x y : UpperEntries n) (d : Fin n → ℝ) :
    (∑ i, ∑ j, d i * eigenbasisOverlapSquare x y i j) = ∑ i, d i := by
  simp_rw [← Finset.mul_sum, sum_eigenbasisOverlapSquare_right, mul_one]

theorem sum_left_mul_eigenbasisOverlapSquare {n : ℕ} (x y : UpperEntries n) (d : Fin n → ℝ) :
    (∑ i, ∑ j, d j * eigenbasisOverlapSquare x y i j) = ∑ j, d j := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_eigenbasisOverlapSquare_left, mul_one]

/-- The matrix is the spectral multiplier by its eigenvalues in its own frame. -/
theorem realSymmetricSpectralMultiplier_eigenvalue {n : ℕ} (w : UpperEntries n) :
    realSymmetricSpectralMultiplier w (fun i => (eigenvalue w i : ℂ)) = complexifiedMatrix w := by
  let h := symmetricFill_isHermitian w
  have hs := congrArg Complex.ofRealHom.mapMatrix h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, map_mul, map_mul] at hs
  have hd : Complex.ofRealHom.mapMatrix (Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues)) =
      Matrix.diagonal (fun k => (eigenvalue w k : ℂ)) := by
    change (Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues)).map Complex.ofReal = _
    rw [Matrix.diagonal_map Complex.ofReal_zero]
    rfl
  rw [hd] at hs
  exact hs.symm

/-- The trace of a product of spectral multipliers in two different frames
uses the doubly stochastic array of squared overlaps. -/
theorem trace_mul_realSymmetricSpectralMultiplier_overlap {n : ℕ}
    (x y : UpperEntries n) (d c : Fin n → ℂ) :
    Matrix.trace (realSymmetricSpectralMultiplier x d * realSymmetricSpectralMultiplier y c) =
      ∑ i, ∑ j, d i * c j * (eigenbasisOverlapSquare x y i j : ℂ) := by
  let a := (symmetricFill_isHermitian x).eigenvectorBasis
  let b := (symmetricFill_isHermitian y).eigenvectorBasis
  let p (u v i j : Fin n) : ℂ :=
    ((a i u * a i v : ℝ) : ℂ) * d i * (((b j v * b j u : ℝ) : ℂ) * c j)
  calc
    _ = ∑ u, ∑ v, ∑ i, ∑ j, p u v i j := by
      change (∑ u, ∑ v, realSymmetricSpectralMultiplier x d u v *
        realSymmetricSpectralMultiplier y c v u) = _
      simp_rw [realSymmetricSpectralMultiplier_apply, Finset.sum_mul, Finset.mul_sum]
      rfl
    _ = ∑ u, ∑ i, ∑ v, ∑ j, p u v i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ u, ∑ v, ∑ j, p u v i j := Finset.sum_comm
    _ = ∑ i, ∑ u, ∑ j, ∑ v, p u v i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ u, ∑ v, p u v i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [eigenbasisOverlapSquare, Complex.ofReal_pow, Complex.ofReal_sum, pow_two,
        Finset.sum_mul_sum]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      dsimp only [p, a, b]
      push_cast
      ring

theorem re_trace_mul_realSymmetricSpectralMultiplier_overlap {n : ℕ}
    (x y : UpperEntries n) (d c : Fin n → ℝ) :
    (Matrix.trace (realSymmetricSpectralMultiplier x (fun i => (d i : ℂ)) *
      realSymmetricSpectralMultiplier y (fun i => (c i : ℂ)))).re =
      ∑ i, ∑ j, d i * c j * eigenbasisOverlapSquare x y i j := by
  simp only [trace_mul_realSymmetricSpectralMultiplier_overlap, Complex.re_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, zero_add, add_zero, sub_zero]

end LevyProbe
