module

public import Gaussian.FiniteFreeBoundaryDerivative

/-! The second real spatial derivative of the finite physical transform. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The second real derivative of the physical finite transform has
the cubic inverse-pole numerator and the cubed stability denominator. -/
theorem hasDerivAt_deriv_freeBranchStieltjes_real {s : ℝ} (v : ι → ℝ) (hs : 0 < s)
    (E : ℝ) (hHeight : 0 < (freeBranchPoint v hs (E : ℂ)).im)
    (hStab : 1-(s : ℂ)*inversePoleProductAverage v (freeBranchPoint v hs (E : ℂ))
      (freeBranchPoint v hs (E : ℂ)) ≠ 0) :
    let w := fun e : ℝ => freeBranchPoint v hs (e : ℂ)
    let K := inversePoleProductAverage v (w E) (w E)
    HasDerivAt (deriv (fun e : ℝ => stieltjesVector v (w e)))
      ((2*inversePoleCubeAverage v (w E))/(1-(s : ℂ)*K)^3) E := by
  intro w K
  let A := fun e => inversePoleProductAverage v (w e) (w e)
  let D := fun e => (1 : ℂ)-(s : ℂ)*A e
  let B := inversePoleCubeAverage v (w E)
  have hNon : D E ≠ 0 := hStab
  have hW : HasDerivAt w (D E)⁻¹ E := hasDerivAt_freeBranchPoint_real v hs E hHeight hStab
  have hA : HasDerivAt A (2*B/(D E)) E := by
    simpa only [A,B,div_eq_mul_inv,Function.comp_def] using
      (hasDerivAt_inversePoleProductAverage_diag v hHeight).comp E hW
  have hD : HasDerivAt D (-(s : ℂ)*(2*B/(D E))) E := by
    have h := (hA.const_mul (s : ℂ)).const_sub (1 : ℂ)
    simpa only [D,neg_mul] using h
  have hQ := hA.div hD hNon
  have he : ((2*B/D E)*D E-A E*(-(s : ℂ)*(2*B/D E)))/(D E)^2 =
      2*B/(D E)^3 := by
    have hRel : D E+(s : ℂ)*A E = 1 := by unfold D; ring
    field_simp [hNon]
    linear_combination (2*B)*hRel
  rw [he] at hQ
  change HasDerivAt (deriv (fun e : ℝ => stieltjesVector v (w e))) (2*B/(D E)^3) E
  apply hQ.congr_of_eventuallyEq
  have hH : ∀ᶠ e in 𝓝 E, 0 < (w e).im :=
    (Complex.continuous_im.continuousAt.comp hW.continuousAt).eventually (lt_mem_nhds hHeight)
  filter_upwards [hH, hD.continuousAt.eventually_ne hNon] with e he' hd
  exact (hasDerivAt_freeBranchStieltjes_real v hs e he' hd).deriv

end LevyProbe
