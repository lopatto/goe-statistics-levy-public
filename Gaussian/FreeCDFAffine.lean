module

public import Gaussian.FreeDensityAffine
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The free cumulative mass in a positively rescaled energy coordinate. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

/-- `universalityperturbation2`: the affine change used to match the two
invocations of the bulk density preserves the physical cumulative mass. -/
theorem integral_Iic_freeDensity_scale_centeredDiagonalEntries {n : ℕ}
    (hn : 0 < n) (x : UpperEntries n) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (b E : ℝ) :
    (∫ u in Iic (a*(E-b)), freeDensity (a • centeredDiagonalEntries b x) (a^2*s) u) =
      ∫ u in Iic E, freeDensity x s u := by
  let T (u : ℝ) := a*(u-b)
  let g := freeDensity (a • centeredDiagonalEntries b x) (a^2*s)
  have hg : Continuous g :=
    (finiteEmpirical_subordinationBoundary _ _ _ hn (mul_pos (sq_pos_of_pos ha) hs)).2.1
  have hT : Measurable T := by dsimp [T]; fun_prop
  have hPre : T ⁻¹' Iic (a*(E-b)) = Iic E := by
    ext u
    change a*(u-b) ≤ a*(E-b) ↔ u ≤ E
    rw [mul_le_mul_iff_right₀ ha, sub_le_sub_iff_right]
  have hVol : ENNReal.ofReal a • (volume : Measure ℝ).map T = volume := by
    have hComp : T = (fun u : ℝ => a*u) ∘ (fun u => u + -b) := by
      funext u
      simp [T, sub_eq_add_neg]
    rw [hComp, ← Measure.map_map (by fun_prop) (by fun_prop), map_add_right_eq_self]
    simpa only [abs_of_pos ha] using Real.smul_map_volume_mul_left ha.ne'
  change (∫ u in Iic (a*(E-b)), g u) = _
  calc
    _ = ∫ u in Iic (a*(E-b)), g u ∂(ENNReal.ofReal a • (volume : Measure ℝ).map T) := by rw [hVol]
    _ = a*∫ u in Iic E, g (T u) := by
      rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul,
        Measure.restrict_map hT measurableSet_Iic, hPre,
        integral_map hT.aemeasurable hg.aestronglyMeasurable]
    _ = _ := by
      simp_rw [g, T, freeDensity_scale_centeredDiagonalEntries hn x ha hs]
      rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

end LevyProbe
