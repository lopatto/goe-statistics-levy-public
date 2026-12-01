module

public import Gaussian.ShiftCauchySchwarz

/-! The mixed quadratic Schur products can be bounded at the positive
moment orders needed by the good-event and tail estimates. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- A product in the square mean uses the two fourth moments. -/
theorem integral_norm_sq_mul_le_sqrt_fourthMoments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℂ}
    (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) :
    (∫ w, ‖X w*Y w‖^2 ∂μ) ≤ Real.sqrt (∫ w, ‖X w‖^4 ∂μ)*Real.sqrt (∫ w, ‖Y w‖^4 ∂μ) := by
  let _ : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hx : MemLp (fun w => ‖X w‖^2) 2 μ := by
    simpa only [pow_two] using hX.norm.fun_mul hX.norm (r := 2)
  have hy : MemLp (fun w => ‖Y w‖^2) 2 μ := by
    simpa only [pow_two] using hY.norm.fun_mul hY.norm (r := 2)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun w => ‖X w‖^2) (g := fun w => ‖Y w‖^2)
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => sq_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using hx)
    (by simpa only [ENNReal.ofReal_ofNat] using hy)
  simpa only [norm_mul,mul_pow,Real.rpow_two,← pow_mul,← Real.sqrt_eq_rpow] using h

/-- A product in the fourth mean uses the two eighth moments. -/
theorem integral_norm_pow_four_mul_le_sqrt_eighthMoments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℂ}
    (hX : MemLp X 8 μ) (hY : MemLp Y 8 μ) :
    (∫ w, ‖X w*Y w‖^4 ∂μ) ≤ Real.sqrt (∫ w, ‖X w‖^8 ∂μ)*Real.sqrt (∫ w, ‖Y w‖^8 ∂μ) := by
  let _ : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hx : MemLp (fun w => X w^2) 4 μ := by simpa only [pow_two] using hX.fun_mul hX (r := 4)
  have hy : MemLp (fun w => Y w^2) 4 μ := by simpa only [pow_two] using hY.fun_mul hY (r := 4)
  simpa only [norm_mul,norm_pow,mul_pow,← pow_mul] using integral_norm_sq_mul_le_sqrt_fourthMoments hx hy

end LevyProbe
