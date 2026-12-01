module

public import Gaussian.DysonPaddedDilation
public import Gaussian.SpectralVectorContinuity

/-! Physical trace comparison under the actual normalized padding map. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- Energy compression and the change of dimension cancel exactly at each
retained rank. The actual path error is divided by the squared imaginary
height, and every remote ghost adds its inverse distance. -/
theorem norm_stieltjesVector_dysonPaddedActual_sub_native_le {n : ℕ}
    (center : Fin (n+1)) (y : Fin (2*n+1) → ℝ) (x : Fin (n+1) → ℝ) (z : ℂ)
    (hz : 0 < z.im) {error δ : ℝ} (he : 0 ≤ error) (hδ : 0 < δ)
    (hNative : ∀ i, |y (dysonPaddedRank center i)-x i| ≤ error)
    (hGhost : ∀ j : Fin n, δ ≤ |y (dysonPaddedGhostRank center j)-z.re|) :
    let a := dysonPaddedEnergyScale n
    ‖stieltjesVector (a • y) ((a:ℂ)*z)-stieltjesVector x z‖ ≤
      error/z.im^2+((n:ℝ)/((n+1:ℕ):ℝ))*δ⁻¹ := by
  intro a
  have hPos := dysonPaddedEnergyScale_pos n
  have hN : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  have hM : (0:ℝ) < ((2*n+1:ℕ):ℝ) := by positivity
  have hA : dysonPaddedEnergyScale n = ((n+1:ℕ):ℝ)/((2*n+1:ℕ):ℝ) := rfl
  rw [stieltjesVector_dysonPadded_dilated_eq center,
    show stieltjesVector (y ∘ dysonPaddedRank center) z+(a:ℂ)⁻¹*dysonPaddedGhostTrace center y z-
      stieltjesVector x z = (stieltjesVector (y ∘ dysonPaddedRank center) z-stieltjesVector x z)+
        (a:ℂ)⁻¹*dysonPaddedGhostTrace center y z by ring]
  refine (norm_add_le _ _).trans (add_le_add
    (norm_stieltjesVector_sub_le_of_coordinate_displacement (by omega : 0 < n+1) hz he hNative) ?_)
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hPos]
  refine (mul_le_mul_of_nonneg_left (norm_dysonPaddedGhostTrace_le center y z hδ hGhost)
    (inv_nonneg.2 hPos.le)).trans_eq ?_
  rw [hA]
  field_simp

end LevyProbe
