module

public import Gaussian.AffineSpectralMeasure
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The exact cumulative ranks fix the derivative of the original affine chart at its center. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- Two differentiable starting quantile paths with the same exact rank
and matched local densities have the same centered affine slope. -/
theorem affineSpectralPosition_hasDerivAt_of_matched_cdf
    {F G x y : ℝ → ℝ} {i E N p ρ α : ℝ} (hρ : 0 < ρ)
    (hX : x i = E) (hY : y i = E)
    (hXF : HasDerivAt F ρ E) (hYG : HasDerivAt G ρ E)
    (hx : DifferentiableAt ℝ x i) (hy : DifferentiableAt ℝ y i)
    (hFX : ∀ᶠ z : ℝ in 𝓝 i, F (x z) = (z+p)/N)
    (hGY : ∀ᶠ z : ℝ in 𝓝 i, G (y z) = (z+p)/N) :
    affineSpectralPosition x (fun j => y j-x j) α i = E ∧
    HasDerivAt (affineSpectralPosition x (fun j => y j-x j) α) (N*ρ)⁻¹ i := by
  have hInv {H w : ℝ → ℝ} (hwE : w i = E) (hH : HasDerivAt H ρ E)
      (hw : DifferentiableAt ℝ w i) (hRank : ∀ᶠ z : ℝ in 𝓝 i, H (w z) = (z+p)/N) :
      HasDerivAt w (N*ρ)⁻¹ i := by
    have hW : HasDerivAt H ρ (w i) := by rw [hwE]; exact hH
    have hComp := hW.comp i hw.hasDerivAt
    have hLin := ((hasDerivAt_id i).add_const p).div_const N
    have hSameRank : (fun z : ℝ => (z+p)/N) =ᶠ[𝓝 i] H ∘ w :=
      hRank.mono fun _ hz => hz.symm
    have hEq : ρ*(deriv w i) = N⁻¹ := by
      have hSame := hComp.congr_of_eventuallyEq hSameRank
      exact hSame.deriv.symm.trans (by simpa only [id_eq,one_div] using hLin.deriv)
    have hSlope : deriv w i = (N*ρ)⁻¹ := by
      calc
        deriv w i = (deriv w i*ρ)/ρ := (mul_div_cancel_right₀ _ hρ.ne').symm
        _ = N⁻¹/ρ := by rw [mul_comm,hEq]
        _ = (N*ρ)⁻¹ := by rw [div_eq_mul_inv,mul_inv]
    rw [← hSlope]
    exact hw.hasDerivAt
  have hDx := hInv hX hXF hx hFX
  have hDy := hInv hY hYG hy hGY
  refine ⟨?_,?_⟩
  · simp only [affineSpectralPosition,hX,hY,sub_self,mul_zero,add_zero]
  · have hMix : HasDerivAt (fun z : ℝ => x z+α*(y z-x z))
        ((N*ρ)⁻¹+α*((N*ρ)⁻¹-(N*ρ)⁻¹)) i := hDx.add ((hDy.sub hDx).const_mul α)
    change HasDerivAt (fun z : ℝ => x z+α*(y z-x z)) (N*ρ)⁻¹ i
    simpa only [sub_self,mul_zero,add_zero] using hMix

end LevyProbe
