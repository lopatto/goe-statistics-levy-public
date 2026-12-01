module

public import Gaussian.GOEHermiteCrossBoundary
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

/-! Exact diagonal and scalar differential equation for the finite Hermite projection. -/

@[expose] public section

noncomputable section

open Filter Set TauCeti
open scoped BigOperators

namespace LevyProbe

/-- The diagonal of the finite unitary Hermite projection, in oscillator coordinates. -/
def hermiteProjectionDiagonal (n : ℕ) (x : ℝ) : ℝ := hermiteProjectionKernel n x x

private theorem sqrt_half_cast_eq_sqrt_twice_div_two (n : ℕ) :
    Real.sqrt ((n : ℝ) / 2) = Real.sqrt (2 * (n : ℝ)) / 2 := by
  rw [show (n : ℝ) / 2 = (2 * (n : ℝ)) / 4 by ring, Real.sqrt_div (by positivity)]
  rw [show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

private theorem hermiteProjectionDiagonal_eq_wronskian {n : ℕ} (hn : 0 < n) (x : ℝ) :
    hermiteProjectionDiagonal n x = Real.sqrt ((n : ℝ) / 2) *
      (deriv (hermiteFunction n) x * hermiteFunction (n - 1) x -
        deriv (hermiteFunction (n - 1)) x * hermiteFunction n x) := by
  have hD (i : ℕ) := (hasDerivAt_hermiteFunction i x).differentiableAt.hasDerivAt
  have hK : DifferentiableAt ℝ (fun y => hermiteProjectionKernel n y x) x := by
    unfold hermiteProjectionKernel
    exact (HasDerivAt.fun_sum fun i _ => (hD i).mul_const (hermiteFunction i x)).differentiableAt
  have hL := ((hasDerivAt_id x).sub_const x).mul hK.hasDerivAt
  have hLeft : HasDerivAt (fun y => (y - x) * hermiteProjectionKernel n y x)
      (hermiteProjectionDiagonal n x) x := by
    convert hL using 1
    · rfl
    · simp [hermiteProjectionDiagonal]
  have hCD : (fun y => (y - x) * hermiteProjectionKernel n y x) =
      (fun y => Real.sqrt ((n : ℝ) / 2) * (hermiteFunction n y * hermiteFunction (n - 1) x -
        hermiteFunction (n - 1) y * hermiteFunction n x)) := by
    funext y
    exact sub_mul_hermiteProjection_eq_boundary n y x
  have hR := (((hD n).mul_const (hermiteFunction (n - 1) x)).sub
    ((hD (n - 1)).mul_const (hermiteFunction n x))).const_mul (Real.sqrt ((n : ℝ) / 2))
  rw [hCD] at hLeft
  exact hLeft.unique hR

/-- The projection diagonal is the modified energy of its upper mode. -/
theorem hermiteProjectionDiagonal_eq_hermiteFunction_energy {n : ℕ} (hn : 0 < n) (x : ℝ) :
    hermiteProjectionDiagonal n x =
      (deriv (hermiteFunction n) x ^ 2 + (2 * (n : ℝ) - x ^ 2) * hermiteFunction n x ^ 2) / 2 := by
  let f := hermiteFunction n
  let u := hermiteFunction (n - 1)
  let a := Real.sqrt (2 * (n : ℝ))
  have hLadder (y : ℝ) : y * f y + deriv f y = a * u y := mul_add_deriv_hermiteFunction n y
  have hF := (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt
  have hF' := hasDerivAt_deriv_hermiteFunction n x
  have hU := (hasDerivAt_hermiteFunction (n - 1) x).differentiableAt.hasDerivAt
  have hDA := (((hasDerivAt_id x).mul hF).add hF').congr_of_eventuallyEq
    (Eventually.of_forall fun y => (hLadder y).symm)
  have hDB := hU.const_mul a
  have hD : f x + x * deriv f x + (x ^ 2 - (2 * (n : ℝ) + 1)) * f x = a * deriv u x := by
    have h := hDA.unique hDB
    change 1 * f x + x * deriv f x + (x ^ 2 - (2 * (n : ℝ) + 1)) * f x = a * deriv u x at h
    simpa only [one_mul] using h
  rw [hermiteProjectionDiagonal_eq_wronskian hn x, sqrt_half_cast_eq_sqrt_twice_div_two]
  change (a / 2) * (deriv f x * u x - deriv u x * f x) = _
  calc
    _ = (deriv f x * (a * u x) - (a * deriv u x) * f x) / 2 := by ring
    _ = _ := by rw [← hLadder x, ← hD]; unfold f; ring

private theorem hasDerivAt_hermiteFunction_quadratic_potential (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * (n : ℝ) - y ^ 2) (-2 * x) x := by
  convert (hasDerivAt_const x (2 * (n : ℝ))).sub ((hasDerivAt_id x).pow 2) using 1
  · rfl
  · norm_num

/-- The first diagonal derivative uses the upper Hermite mode alone. -/
theorem hasDerivAt_hermiteProjectionDiagonal {n : ℕ} (hn : 0 < n) (x : ℝ) :
    HasDerivAt (hermiteProjectionDiagonal n)
      (-hermiteFunction n x * deriv (hermiteFunction n) x - x * hermiteFunction n x ^ 2) x := by
  have hF := (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt
  have hD := hasDerivAt_deriv_hermiteFunction n x
  have hG := hasDerivAt_hermiteFunction_quadratic_potential n x
  have h := (((hD.pow 2).add (hG.mul (hF.pow 2))).div_const 2).congr_of_eventuallyEq
    (Eventually.of_forall (hermiteProjectionDiagonal_eq_hermiteFunction_energy hn))
  convert h using 1
  norm_num [Pi.pow_apply]
  ring

/-- The derivative of the first diagonal derivative is explicit. -/
theorem hasDerivAt_deriv_hermiteProjectionDiagonal {n : ℕ} (hn : 0 < n) (x : ℝ) :
    HasDerivAt (deriv (hermiteProjectionDiagonal n))
      ((2 * (n : ℝ) - x ^ 2) * hermiteFunction n x ^ 2 - deriv (hermiteFunction n) x ^ 2 -
        2 * x * hermiteFunction n x * deriv (hermiteFunction n) x) x := by
  have hF := (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt
  have hD := hasDerivAt_deriv_hermiteFunction n x
  have h := (((hF.neg).mul hD).sub ((hasDerivAt_id x).mul (hF.pow 2))).congr_of_eventuallyEq
    (Eventually.of_forall fun y => (hasDerivAt_hermiteProjectionDiagonal hn y).deriv)
  convert h using 1
  norm_num [Pi.pow_apply, Pi.neg_apply]
  ring

/-- The third derivative gives the closed oscillator equation for the GUE diagonal. -/
theorem hasDerivAt_deriv_deriv_hermiteProjectionDiagonal {n : ℕ} (hn : 0 < n) (x : ℝ) :
    HasDerivAt (deriv (deriv (hermiteProjectionDiagonal n)))
      (-4 * (2 * (n : ℝ) - x ^ 2) * deriv (hermiteProjectionDiagonal n) x -
        4 * x * hermiteProjectionDiagonal n x) x := by
  have hF := (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt
  have hD := hasDerivAt_deriv_hermiteFunction n x
  have hG := hasDerivAt_hermiteFunction_quadratic_potential n x
  have hX := (hasDerivAt_id x).const_mul (2 : ℝ)
  have h := (((hG.mul (hF.pow 2)).sub (hD.pow 2)).sub ((hX.mul hF).mul hD)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => (hasDerivAt_deriv_hermiteProjectionDiagonal hn y).deriv)
  convert h using 1
  rw [(hasDerivAt_hermiteProjectionDiagonal hn x).deriv,
    hermiteProjectionDiagonal_eq_hermiteFunction_energy hn]
  norm_num [Pi.pow_apply, Pi.mul_apply]
  ring

end LevyProbe
