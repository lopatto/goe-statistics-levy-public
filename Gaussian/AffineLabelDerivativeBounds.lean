module

public import Gaussian.QuantileInputDensityBounds

/-! Convex label interpolation preserves all three derivative scales. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

private theorem hasDerivAt_labelConvexCombination {f g : ℝ → ℝ} {x a df dg : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun y => (1-a)*f y+a*g y) ((1-a)*df+a*dg) x := by
  have h := hasDerivAt_affineSpectralPosition_of_hasDerivAt (a := a) hf hg
  have he : affineSpectralPosition f (fun y => g y-f y) a =
      fun y => (1-a)*f y+a*g y := by
    funext y
    unfold affineSpectralPosition
    ring
  rwa [he] at h

private theorem abs_labelConvexCombination_le {a x y C : ℝ}
    (h₀ : 0 ≤ a) (h₁ : a ≤ 1) (hx : |x| ≤ C) (hy : |y| ≤ C) :
    |(1-a)*x+a*y| ≤ C := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg h₀]
  calc
    _ ≤ (1-a)*C+a*C := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h₁))
      (mul_le_mul_of_nonneg_left hy h₀)
    _ = _ := by ring

/-- On an open label window, the three actual derivatives of the
interpolated path inherit the input derivative scales. -/
theorem affineSpectralPosition_derivative_bounds
    {f g : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    {a l L B₂ B₃ : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hf : ∀ x ∈ J, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
      DifferentiableAt ℝ (deriv (deriv f)) x ∧ deriv f x ∈ Icc l L ∧
      |deriv (deriv f) x| ≤ B₂ ∧ |deriv (deriv (deriv f)) x| ≤ B₃)
    (hg : ∀ x ∈ J, DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x ∧
      DifferentiableAt ℝ (deriv (deriv g)) x ∧ deriv g x ∈ Icc l L ∧
      |deriv (deriv g) x| ≤ B₂ ∧ |deriv (deriv (deriv g)) x| ≤ B₃) :
    let ψ := affineSpectralPosition f (fun y => g y-f y) a
    ∀ x ∈ J, DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (deriv ψ) x ∧
      DifferentiableAt ℝ (deriv (deriv ψ)) x ∧ deriv ψ x ∈ Icc l L ∧
      |deriv (deriv ψ) x| ≤ B₂ ∧ |deriv (deriv (deriv ψ)) x| ≤ B₃ := by
  intro ψ x hx
  have hD₁ (y : ℝ) (hy : y ∈ J) :
      HasDerivAt ψ ((1-a)*deriv f y+a*deriv g y) y :=
    hasDerivAt_affineSpectralPosition_of_hasDerivAt (hf y hy).1.hasDerivAt (hg y hy).1.hasDerivAt
  have hD₂ (y : ℝ) (hy : y ∈ J) :
      HasDerivAt (deriv ψ) ((1-a)*deriv (deriv f) y+a*deriv (deriv g) y) y := by
    have h := hasDerivAt_labelConvexCombination (a := a)
      (hf y hy).2.1.hasDerivAt (hg y hy).2.1.hasDerivAt
    exact h.congr_of_eventuallyEq (Filter.mem_of_superset (hJ.mem_nhds hy) fun z hz => (hD₁ z hz).deriv)
  have hD₃ : HasDerivAt (deriv (deriv ψ))
      ((1-a)*deriv (deriv (deriv f)) x+a*deriv (deriv (deriv g)) x) x := by
    have h := hasDerivAt_labelConvexCombination (a := a)
      (hf x hx).2.2.1.hasDerivAt (hg x hx).2.2.1.hasDerivAt
    exact h.congr_of_eventuallyEq (Filter.mem_of_superset (hJ.mem_nhds hx) fun z hz => (hD₂ z hz).deriv)
  have hF := hf x hx
  have hG := hg x hx
  have ha : 0 ≤ 1-a := sub_nonneg.mpr ha₁
  refine ⟨(hD₁ x hx).differentiableAt,(hD₂ x hx).differentiableAt,hD₃.differentiableAt,?_,?_,?_⟩
  · rw [(hD₁ x hx).deriv]
    have hL₀ := mul_le_mul_of_nonneg_left hF.2.2.2.1.1 ha
    have hL₁ := mul_le_mul_of_nonneg_left hG.2.2.2.1.1 ha₀
    have hU₀ := mul_le_mul_of_nonneg_left hF.2.2.2.1.2 ha
    have hU₁ := mul_le_mul_of_nonneg_left hG.2.2.2.1.2 ha₀
    exact ⟨by linarith only [hL₀,hL₁], by linarith only [hU₀,hU₁]⟩
  · rw [(hD₂ x hx).deriv]
    exact abs_labelConvexCombination_le ha₀ ha₁ hF.2.2.2.2.1 hG.2.2.2.2.1
  · rw [hD₃.deriv]
    exact abs_labelConvexCombination_le ha₀ ha₁ hF.2.2.2.2.2 hG.2.2.2.2.2

end LevyProbe
