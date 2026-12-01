module

public import Gaussian.GOEHermiteSign

/-! The scalar, derivative and integrated Hermite blocks at odd GOE size. -/

@[expose] public section

noncomputable section

open MeasureTheory TauCeti
open scoped BigOperators

namespace LevyProbe

/-- The scalar odd GOE kernel at size `p + 1`, with `p` even. -/
def goeOddHermiteS (p : ℕ) (x y : ℝ) : ℝ :=
  (∑ j ∈ Finset.range p, hermiteFunction j x * hermiteFunction j y) +
  hermiteFunction p x * (Real.sqrt ((p : ℝ) / 2) * hermiteSignPrimitive (p - 1) y +
    (∫ z, hermiteFunction p z)⁻¹)

/-- The upper-right block at odd size, given by the negative right derivative. -/
def goeOddHermiteSD (p : ℕ) (x y : ℝ) : ℝ :=
  -((∑ j ∈ Finset.range p, hermiteFunction j x * deriv (hermiteFunction j) y) +
    hermiteFunction p x * (Real.sqrt ((p : ℝ) / 2) * hermiteFunction (p - 1) y))

theorem hasDerivAt_goeOddHermiteS_right (p : ℕ) (x y : ℝ) :
    HasDerivAt (goeOddHermiteS p x) (-goeOddHermiteSD p x y) y := by
  unfold goeOddHermiteS goeOddHermiteSD
  rw [neg_neg]
  have hSum : HasDerivAt (fun t => ∑ j ∈ Finset.range p, hermiteFunction j x * hermiteFunction j t)
      (∑ j ∈ Finset.range p, hermiteFunction j x * deriv (hermiteFunction j) y) y := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_hermiteFunction j y).differentiableAt.hasDerivAt.const_mul _
  exact hSum.add ((((hasDerivAt_hermiteSignPrimitive (p - 1) y).const_mul _).add_const _).const_mul _)

theorem continuous_goeOddHermiteS_left (p : ℕ) (y : ℝ) : Continuous (fun x => goeOddHermiteS p x y) := by
  unfold goeOddHermiteS
  exact (continuous_finsetSum _ (fun j _ => (continuous_hermiteFunction j).mul continuous_const)).add
    ((continuous_hermiteFunction p).mul continuous_const)

/-- The integrated odd GOE block, with its value fixed to zero on the diagonal. -/
def goeOddHermiteIS (p : ℕ) (x y : ℝ) : ℝ :=
  ∫ z in y..x, goeOddHermiteS p z y

/-- `universalityperturbation2`: the odd GOE matrix kernel in oscillator coordinates. -/
def goeOddHermiteRawKernel (p : ℕ) (x y : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 then
    if j = 0 then goeOddHermiteS p x y else goeOddHermiteSD p x y
  else
    if j = 0 then goeOddHermiteIS p x y - goeKernelSign x y else goeOddHermiteS p y x

/-- `universalityperturbation2`: the odd matrix kernel in unfolded coordinates, with the
derivative and primitive blocks balanced by a diagonal conjugation. -/
def goeOddHermiteUnfoldedKernel (p : ℕ) (x y : ℝ) (i j : Fin 2) : ℝ :=
  let d := goeHermiteMicroscopicScale (p + 1)
  if i = 0 then
    if j = 0 then d * goeOddHermiteS p (d * x) (d * y) else d ^ 2 * goeOddHermiteSD p (d * x) (d * y)
  else
    if j = 0 then goeOddHermiteIS p (d * x) (d * y) - goeKernelSign x y
    else d * goeOddHermiteS p (d * y) (d * x)

end LevyProbe
