module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The square-mean bound for the weighted phase and cavity products. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- A complex expectation dominated by a product has the product of the
two root second moments as an upper bound. -/
theorem norm_integral_le_sqrt_integral_sq_mul_of_bound
    {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure Ω} {A : Ω → E} {B : Ω → F} {Z : Ω → ℂ}
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hZ : ∀ᵐ w ∂μ, ‖Z w‖ ≤ ‖A w‖*‖B w‖) :
    ‖∫ w, Z w ∂μ‖ ≤ Real.sqrt (∫ w, ‖A w‖^2 ∂μ)*Real.sqrt (∫ w, ‖B w‖^2 ∂μ) := by
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hI := memLp_one_iff_integrable.1 (hA.norm.fun_mul hB.norm (r := 1))
  refine (norm_integral_le_of_norm_le hI hZ).trans ?_
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun w => ‖A w‖) (g := fun w => ‖B w‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using hA.norm)
    (by simpa only [ENNReal.ofReal_ofNat] using hB.norm)
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow] using hH

end LevyProbe
