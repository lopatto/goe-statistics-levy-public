module

public import Gaussian.SecondDerivativeTaylorBound

/-! The weighted density retains the two derivative scales used in the resolvent expansion. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- Multiplication by a displacement with the physical derivative scales
preserves the first and second reciprocal-time bounds of a density profile. -/
theorem productDensityProfile_derivative_bounds
    {J : Set ℝ} (hJ : IsOpen J) {t C A₁ A₂ D B₁ B₂ : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1)
    {ρ u : ℝ → ℝ}
    (hρ : ∀ E ∈ J, DifferentiableAt ℝ ρ E ∧ DifferentiableAt ℝ (deriv ρ) E ∧
      |ρ E| ≤ C ∧ |deriv ρ E| ≤ A₁/t ∧ |deriv (deriv ρ) E| ≤ A₂/t^2)
    (hu : ∀ E ∈ J, DifferentiableAt ℝ u E ∧ DifferentiableAt ℝ (deriv u) E ∧
      |u E| ≤ D ∧ |deriv u E| ≤ B₁ ∧ |deriv (deriv u) E| ≤ B₂/t) :
    let f := fun E => ρ E*u E
    ∀ E ∈ J, DifferentiableAt ℝ f E ∧ DifferentiableAt ℝ (deriv f) E ∧
      |f E| ≤ C*D ∧ |deriv f E| ≤ (A₁*D+C*B₁)/t ∧
      |deriv (deriv f) E| ≤ (A₂*D+2*A₁*B₁+C*B₂)/t^2 := by
  intro f E hE
  have hD₁ (x : ℝ) (hx : x ∈ J) :
      HasDerivAt f (deriv ρ x*u x+ρ x*deriv u x) x :=
    (hρ x hx).1.hasDerivAt.mul (hu x hx).1.hasDerivAt
  let f' := fun x => deriv ρ x*u x+ρ x*deriv u x
  have hD₂₀ := (((hρ E hE).2.1.hasDerivAt).mul ((hu E hE).1.hasDerivAt)).add
    (((hρ E hE).1.hasDerivAt).mul ((hu E hE).2.1.hasDerivAt))
  have hExpr : (deriv ρ*u+ρ*deriv u) = f' := by funext x; rfl
  rw [hExpr] at hD₂₀
  have h₂ : HasDerivAt f'
      (deriv (deriv ρ) E*u E+2*deriv ρ E*deriv u E+ρ E*deriv (deriv u) E) E := by
    convert hD₂₀ using 1
    ring
  have hD₂ : HasDerivAt (deriv f)
      (deriv (deriv ρ) E*u E+2*deriv ρ E*deriv u E+ρ E*deriv (deriv u) E) E :=
    h₂.congr_of_eventuallyEq (Filter.mem_of_superset (hJ.mem_nhds hE)
      (fun x hx => (hD₁ x hx).deriv))
  have hR := hρ E hE
  have hU := hu E hE
  have hC : 0 ≤ C := (abs_nonneg _).trans hR.2.2.1
  have hD : 0 ≤ D := (abs_nonneg _).trans hU.2.2.1
  have hUt : 1 ≤ t⁻¹ := by
    rw [← one_div,le_div_iff₀ ht,one_mul]
    exact ht₁
  refine ⟨(hD₁ E hE).differentiableAt,hD₂.differentiableAt,?_,?_,?_⟩
  · change |ρ E*u E| ≤ C*D
    rw [abs_mul]
    exact mul_le_mul hR.2.2.1 hU.2.2.1 (abs_nonneg _) hC
  · rw [(hD₁ E hE).deriv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hA := mul_le_mul hR.2.2.2.1 hU.2.2.1 (abs_nonneg _)
      ((abs_nonneg _).trans hR.2.2.2.1)
    have hB := mul_le_mul hR.2.2.1 hU.2.2.2.1 (abs_nonneg _) hC
    have hM : 0 ≤ C*B₁ := mul_nonneg hC ((abs_nonneg _).trans hU.2.2.2.1)
    have hh := mul_le_mul_of_nonneg_left hUt hM
    calc
      _ ≤ (A₁/t)*D+C*B₁ := add_le_add hA hB
      _ ≤ (A₁/t)*D+(C*B₁)*t⁻¹ := by linarith only [hh]
      _ = _ := by ring
  · rw [hD₂.deriv]
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hA := mul_le_mul hR.2.2.2.2 hU.2.2.1 (abs_nonneg _)
      ((abs_nonneg _).trans hR.2.2.2.2)
    have hB := mul_le_mul (mul_le_mul_of_nonneg_left hR.2.2.2.1 (by norm_num : (0 : ℝ) ≤ 2))
      hU.2.2.2.1 (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans hR.2.2.2.1))
    have hC₂ := mul_le_mul hR.2.2.1 hU.2.2.2.2 (abs_nonneg _) hC
    have hP : 0 ≤ 2*(A₁/t)*B₁ := mul_nonneg
      (mul_nonneg (by norm_num) ((abs_nonneg _).trans hR.2.2.2.1))
      ((abs_nonneg _).trans hU.2.2.2.1)
    have hQ : 0 ≤ C*(B₂/t) := mul_nonneg hC ((abs_nonneg _).trans hU.2.2.2.2)
    have hP' := mul_le_mul_of_nonneg_left hUt hP
    have hQ' := mul_le_mul_of_nonneg_left hUt hQ
    calc
      _ ≤ (A₂/t^2)*D+2*(A₁/t)*B₁+C*(B₂/t) := add_le_add (add_le_add hA hB) hC₂
      _ ≤ (A₂/t^2)*D+(2*(A₁/t)*B₁)*t⁻¹+(C*(B₂/t))*t⁻¹ := by linarith only [hP',hQ']
      _ = _ := by ring

end LevyProbe
