module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian

/-! Polar coordinates restricted to the positive quadrant. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Real

namespace LevyProbe

private def angularRadialDomain : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 (π / 2)

private theorem angularRadialDomain_subset_target : angularRadialDomain ⊆ polarCoord.target := by
  intro x hx
  rw [polarCoord_target]
  exact ⟨hx.1, ⟨by linarith [hx.2.1, Real.pi_pos], by linarith [hx.2.2, Real.pi_pos]⟩⟩

private theorem polarCoord_symm_image_angularRadialDomain :
    polarCoord.symm '' angularRadialDomain = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpR : 0 < p.1 := hp.1
    have hpθ : 0 < p.2 ∧ p.2 < π / 2 := hp.2
    have hCos : 0 < cos p.2 := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hpθ.1], hpθ.2⟩
    have hSin : 0 < sin p.2 := sin_pos_of_pos_of_lt_pi hpθ.1 (by linarith [Real.pi_pos, hpθ.2])
    change 0 < p.1 * cos p.2 ∧ 0 < p.1 * sin p.2
    exact ⟨mul_pos hpR hCos, mul_pos hpR hSin⟩
  · intro hx
    have hxR : 0 < x.1 := hx.1
    have hxI : 0 < x.2 := hx.2
    have hxS : x ∈ polarCoord.source := by rw [polarCoord_source]; exact Or.inl hxR
    let z := Complex.equivRealProd.symm x
    have hzR : 0 < z.re := hxR
    have hzI : 0 < z.im := hxI
    have hArg₀ : 0 < z.arg := by
      have h := Complex.arg_nonneg_iff.mpr hzI.le
      exact lt_of_le_of_ne h fun hEq => hzI.ne' (Complex.arg_eq_zero_iff.mp hEq.symm).2
    have hArg₁ : z.arg < π / 2 :=
      (le_abs_self _).trans_lt (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hzR))
    have hρ : 0 < √(x.1 ^ 2 + x.2 ^ 2) := by positivity
    refine ⟨polarCoord x, ?_, polarCoord.left_inv hxS⟩
    exact ⟨hρ, ⟨hArg₀, hArg₁⟩⟩

/-- The polar change of variables on the open positive quadrant, with its radial Jacobian. -/
theorem integral_firstQuadrant_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) :
    (∫ x in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f x) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (π / 2),
        p.1 • f (p.1 * cos p.2, p.1 * sin p.2) := by
  rw [← polarCoord_symm_image_angularRadialDomain,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_Ioi.prod measurableSet_Ioo)
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      (polarCoord.symm.injOn.mono angularRadialDomain_subset_target)]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  change |(fderivPolarCoordSymm p).det| • f (polarCoord.symm p) = p.1 • f (polarCoord.symm p)
  rw [det_fderivPolarCoordSymm, abs_of_pos (show 0 < p.1 from hp.1)]

/-- Integrability is preserved by the same polar change of variables with its Jacobian. -/
theorem integrableOn_firstQuadrant_iff_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) :
    IntegrableOn f (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↔
      IntegrableOn (fun p : ℝ × ℝ => p.1 • f (p.1 * cos p.2, p.1 * sin p.2))
        (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (π / 2)) := by
  rw [← polarCoord_symm_image_angularRadialDomain,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (measurableSet_Ioi.prod measurableSet_Ioo)
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      (polarCoord.symm.injOn.mono angularRadialDomain_subset_target)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  rw [det_fderivPolarCoordSymm, abs_of_pos (show 0 < p.1 from hp.1)]
  rfl

end LevyProbe
