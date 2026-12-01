module

public import Gaussian.LSYShiftFourierFubini
public import Gaussian.LSYShiftFourierRates

/-! Combine the exact ordered-factorial coupling with the common Fourier amplitude. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- LSY (7.16)--(7.24). The two actual real factorial expectations may
come from different coupled probability spaces. The representation
in one Fourier amplitude gives the comparison with the sum of the
two original coupling errors and the Fourier error. -/
theorem norm_factorialTest_sub_le_of_shiftFourier_comparison
    {n k : ℕ} {Ωₓ Ωz : Type*} [MeasurableSpace Ωₓ] [MeasurableSpace Ωz]
    (Pₓ : Measure Ωₓ) (Pz : Measure Ωz) (μₓ μz : Measure (UpperEntries n))
    (Eₓ Ez ρₓ ρz : ℝ) (F : (Fin k → ℝ) → ℝ)
    (J : Finset (Fin k ↪ Fin n)) (u : Ωₓ → Fin n → ℝ) (v : Ωz → Fin n → ℝ)
    {q : ℝ → ℂ} (νₓ νz : Measure ℝ) (sₓ sz : ℝ) (eₓ ez e : ℝ)
    (hₓ : ‖factorialTest μₓ Eₓ ρₓ F-(∫ w, ∑ j ∈ J, F (fun i => u w (j i)) ∂Pₓ)‖ ≤ eₓ)
    (hz : ‖factorialTest μz Ez ρz F-(∫ w, ∑ j ∈ J, F (fun i => v w (j i)) ∂Pz)‖ ≤ ez)
    (hRepₓ : (∫ w, ∑ j ∈ J, (F (fun i => u w (j i)):ℂ) ∂Pₓ) =
      ∫ y, shiftFourierEval q (sₓ+y) ∂νₓ)
    (hRepz : (∫ w, ∑ j ∈ J, (F (fun i => v w (j i)):ℂ) ∂Pz) =
      ∫ y, shiftFourierEval q (sz+y) ∂νz)
    (hFourier : ‖(∫ y, shiftFourierEval q (sₓ+y) ∂νₓ)-
      (∫ y, shiftFourierEval q (sz+y) ∂νz)‖ ≤ e) :
    ‖factorialTest μₓ Eₓ ρₓ F-factorialTest μz Ez ρz F‖ ≤ eₓ+e+ez := by
  let a := factorialTest μₓ Eₓ ρₓ F
  let b := factorialTest μz Ez ρz F
  let x := ∫ w, ∑ j ∈ J, F (fun i => u w (j i)) ∂Pₓ
  let z := ∫ w, ∑ j ∈ J, F (fun i => v w (j i)) ∂Pz
  have hMid : ‖x-z‖ ≤ e := by
    rw [← hRepₓ,← hRepz] at hFourier
    simp only [← Complex.ofReal_sum,integral_complex_ofReal] at hFourier
    change ‖(x:ℂ)-(z:ℂ)‖ ≤ e at hFourier
    simpa only [← Complex.ofReal_sub,Complex.norm_real,← Real.norm_eq_abs] using hFourier
  change ‖a-b‖ ≤ _
  rw [show a-b = ((a-x)+(x-z))+(z-b) by ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hₓ hMid)) ?_)
  rwa [norm_sub_rev]

end LevyProbe
