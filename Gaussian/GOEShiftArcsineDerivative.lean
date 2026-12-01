module

public import Gaussian.GOEShiftSemicircleDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Vertical differentiation of the arcsine Stieltjes transform. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- Differentiating the arcsine Stieltjes transform at positive height
inserts the squared scalar pole, with factor \(i\). -/
theorem hasDerivAt_goeArcsineStieltjes_height (E : ℝ) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (goeArcsineStieltjes E)
      (Complex.I * ∫ x, Complex.ofReal (goeArcsineDensity x) *
        helfferScalarResolvent x E η ^ 2) η := by
  let S := Ioo (η/2) (3*η/2)
  let A (x : ℝ) := Complex.ofReal (goeArcsineDensity x)
  let F (s x : ℝ) := A x * helfferScalarResolvent x E s
  let D (s x : ℝ) := A x * (Complex.I * helfferScalarResolvent x E s ^ 2)
  let B (x : ℝ) := goeArcsineDensity x * ((η/2)⁻¹)^2
  have hS : S ∈ 𝓝 η := Ioo_mem_nhds (by linarith only [hη]) (by linarith only [hη])
  have hRm (s : ℝ) : Measurable (fun x : ℝ => helfferScalarResolvent x E s) := by
    unfold helfferScalarResolvent
    fun_prop
  have hAm : Measurable A := Complex.continuous_ofReal.measurable.comp measurable_goeArcsineDensity
  have hF (s : ℝ) : Measurable (F s) := hAm.mul (hRm s)
  have hD (s : ℝ) : Measurable (D s) := hAm.mul (((hRm s).pow_const 2).const_mul Complex.I)
  have hFI : Integrable (F η) := integrable_goeArcsineDensity_mul_scalarResolvent E hη.ne'
  have hBI : Integrable B := integrable_goeArcsineDensity.mul_const _
  have hBound (x : ℝ) (s : ℝ) (hs : s ∈ S) : ‖D s x‖ ≤ B x := by
    have hs₀ : 0 < s := (by positivity : 0 < η/2).trans hs.1
    have hR : ‖helfferScalarResolvent x E s‖ ≤ (η/2)⁻¹ :=
      (norm_helfferScalarResolvent_le_inv_height x E hs₀.ne').trans
        (by rw [abs_of_pos hs₀]; exact inv_anti₀ (by positivity) hs.1.le)
    change ‖A x * (Complex.I * helfferScalarResolvent x E s ^ 2)‖ ≤ _
    simp only [norm_mul, Complex.norm_I, norm_pow, one_mul, A, Complex.norm_real,
      Real.norm_of_nonneg (goeArcsineDensity_nonneg x)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR 2)
      (goeArcsineDensity_nonneg x)
  have hDiff (x s : ℝ) (hs : s ∈ S) : HasDerivAt (fun t => F t x) (D s x) s :=
    (hasDerivAt_helfferScalarResolvent_y x E ((by positivity : 0 < η/2).trans hs.1).ne').const_mul _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (μ := volume) hS (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    hFI (hD η).aestronglyMeasurable (ae_of_all _ hBound) hBI (ae_of_all _ hDiff)).2
  have hEq : (∫ x, D η x) = Complex.I * ∫ x, A x * helfferScalarResolvent x E η ^ 2 := by
    simp only [D, mul_left_comm (A _), integral_const_mul]
  rw [hEq] at h
  exact h

end LevyProbe
