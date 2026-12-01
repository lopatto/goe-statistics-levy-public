module

public import Limiting.AngularBetaMeasure

/-! The compensated linear operator on normalized angular values. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- The reflected convex combination appearing in the angular increment. -/
def angularBetaArgument (x v l : ℝ) : ℝ := (1 - l) * v + l * (1 - x)

/-- The compensated increment, before averaging against the symmetric beta density. -/
def angularBetaIncrement (β : ℝ) (K : ℝ → ℂ) (x v : ℝ) : ℂ :=
  ∫ l in Ioo (0 : ℝ) 1, (l ^ (-1 - β) * (1 - l) ^ (β - 1) : ℝ) •
    (K v - ((1 - l) ^ β : ℝ) • K (angularBetaArgument x v l))

/-- The normalized beta operator, retaining the reflection in the argument. -/
def angularBetaOperator (β : ℝ) (K : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((Real.Gamma β : ℂ) ^ 2)⁻¹ * ∫ v in Ioo (0 : ℝ) 1,
    (v ^ (β - 1) * (1 - v) ^ (β - 1) : ℝ) • angularBetaIncrement β K x v

theorem angularBetaOperator_scale (β : ℝ) (K : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    angularBetaOperator β (fun v => c * K v) x = c * angularBetaOperator β K x := by
  have hInner (v : ℝ) : angularBetaIncrement β (fun u => c * K u) x v =
      c * angularBetaIncrement β K x v := by
    unfold angularBetaIncrement
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro l _
    dsimp only
    simp only [Complex.real_smul]
    ring
  unfold angularBetaOperator
  simp_rw [hInner, Complex.real_smul]
  have hOuter (v : ℝ) : ((↑(v ^ (β - 1) * (1 - v) ^ (β - 1)) : ℂ)) *
      (c * angularBetaIncrement β K x v) =
      c * ((↑(v ^ (β - 1) * (1 - v) ^ (β - 1)) : ℂ) * angularBetaIncrement β K x v) := by ring
  simp_rw [hOuter, integral_const_mul]
  ring

end LevyProbe
