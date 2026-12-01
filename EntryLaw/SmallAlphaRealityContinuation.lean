module

public import EntryLaw.SmallAlphaLargeHeightReality
public import EntryLaw.SmallAlphaFixedHeightProfile
import Gaussian.DiagonalRealMomentKernel
import Limiting.RightHalfPlaneContinuation
import Limiting.RightHalfPlaneIntegral
import Limiting.BoundedMomentConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Initialization for the small-energy local law at arbitrary fixed imaginary height. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Real Topology

namespace LevyProbe

/-- `localsmallalpha`: decay of the real diagonal resolvent moment propagates
from large fixed imaginary heights to every strictly positive fixed height. -/
theorem tendsto_removedLaw_real_diagonal_rpow_imaginary {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2))
    (p : RemovalCutoff α) (law : EntryLaw α) (j : ∀ n : ℕ, Fin (n+1))
    (η : ℝ) (hη : 0 < η) (q : ℝ) (hq : 0 < q) :
    Tendsto (fun n => ∫ x, |(diagonalResolvent x (j n) 0 η).re|^q
      ∂removedLawAtCutoff p law (n+1)) atTop (𝓝 0) := by
  obtain ⟨H,hH,hLarge⟩ := exists_tendsto_removedLaw_real_diagonal_rpow_largeImaginary hα hs
  let μ (n : ℕ) := removedLawAtCutoff p law (n+1)
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n => removedAtCutoff_probability p law (n+1)
  let K (n : ℕ) (w : ℂ) (x : UpperEntries (n+1)) := diagonalRealMomentKernel x (j n) w
  let F (n : ℕ) (w : ℂ) := ∫ x, K n w x ∂(μ n)
  have hMeas (n : ℕ) (w : ℂ) (hw : 0 < w.re) : Measurable (K n w) :=
    measurable_diagonalRealMomentKernel (j n) hw
  have hDiff (n : ℕ) : DifferentiableOn ℂ (F n) {w | 0 < w.re} := by
    apply differentiableOn_rightHalfPlane_integral (μ n) (K n) (hMeas n)
      (fun x => differentiableOn_diagonalRealMomentKernel x (j n))
    intro b hb
    exact ⟨(2/b)^2,Real.toNNReal (8/b^3),fun x => diagonalRealMomentKernel_control x (j n) hb⟩
  have hControl (b : ℝ) (hb : 0 < b) :
      ∃ M : ℝ, ∃ L : ℝ≥0, ∀ n,
        (∀ w : ℂ, b ≤ w.re → ‖F n w‖ ≤ M) ∧
          LipschitzOnWith L (F n) {w | b ≤ w.re} := by
    refine ⟨(2/b)^2,Real.toNNReal (8/b^3),fun n => ?_⟩
    exact rightHalfPlane_integral_control (μ n) (K n) (hMeas n) hb
      (fun x => diagonalRealMomentKernel_control x (j n) hb)
  let V (n : ℕ) (t : ℝ) := ∫ x, (diagonalResolvent x (j n) 0 t).re^2 ∂(μ n)
  have hAtReal (n : ℕ) (t : ℝ) : F n (t:ℂ) = ((4*V n t:ℝ):ℂ) := by
    unfold F K V
    simp_rw [diagonalRealMomentKernel_at_real]
    rw [integral_complex_ofReal,integral_const_mul]
  have hTail (t : ℝ) (ht : H < t) : Tendsto (fun n => F n (t:ℂ)) atTop (𝓝 0) := by
    have ht0 := hH.trans ht
    have hV : Tendsto (fun n => V n t) atTop (𝓝 0) := by
      simpa only [Real.rpow_two,sq_abs] using hLarge t ht.le ht0 p law j 2 (by norm_num)
    have h4 := hV.const_mul 4
    rw [mul_zero] at h4
    simpa only [Function.comp_def,hAtReal,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp h4
  have hηF := tendsto_zero_of_rightHalfPlane_realTail F H hDiff hControl hTail hη
  have h4 : Tendsto (fun n => 4*V n η) atTop (𝓝 0) := by
    simpa only [Function.comp_def,hAtReal,Complex.ofReal_re,Complex.zero_re] using
      (Complex.continuous_re.tendsto (0:ℂ)).comp hηF
  have hSecond : Tendsto (fun n => V n η) atTop (𝓝 0) := by
    simpa only [← mul_assoc,show (4:ℝ)⁻¹*4=1 by norm_num,one_mul,mul_zero] using
      h4.const_mul (4:ℝ)⁻¹
  let X (n : ℕ) (x : UpperEntries (n+1)) := (diagonalResolvent x (j n) 0 η).re
  refine tendsto_integral_abs_rpow_of_secondMoment hq (B := 1/η) (by positivity) μ X ?_ ?_ hSecond
  · intro n
    exact (Complex.continuous_re.comp
      (continuous_resolventEntry (j n) (j n) 0 η hη.ne')).measurable
  · intro n x
    exact (Complex.abs_re_le_norm _).trans (norm_diagonalResolvent_le_inv x (j n) 0 η hη)

/-- `localsmallalpha`: the actual weighted diagonal profile converges to the
constant branch at each fixed imaginary height. -/
theorem tendsto_smallAlphaGammaProfile_fixedImaginary {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2))
    (p : RemovalCutoff α) (law : EntryLaw α) (j : ∀ n : ℕ, Fin (n+1))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => smallAlphaGammaProfile hα hs.1 p law (j n) 0 η hη) atTop
      (𝓝 (angularConstantProfile ((Real.Gamma (1-α/2):ℂ)*fixedPoint α ((η:ℂ)*Complex.I)))) := by
  simpa only [Complex.ofReal_zero,zero_add] using
    tendsto_smallAlphaGammaProfile_of_realMoment hα hs p law j 0 η hη
      (tendsto_removedLaw_real_diagonal_rpow_imaginary hα hs p law j η hη s hs.1)

end LevyProbe
