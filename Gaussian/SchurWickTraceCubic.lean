module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic

/-! Cubic trace polarization for complex Gaussian quadratic coefficients. -/

@[expose] public section

noncomputable section

open scoped Matrix

namespace LevyProbe

/-- The cubic trace of an affine matrix pencil has the two mixed trace
coefficients, with their multiplicities from cyclicity. -/
theorem trace_cube_matrix_add_smul
    {J : Type*} [Fintype J] [DecidableEq J]
    (X Y : Matrix J J ℂ) (s : ℂ) :
    ((X+s • Y)^3).trace =
      (X^3).trace+3*s*(X*X*Y).trace+3*s^2*(X*Y*Y).trace+s^3*(Y^3).trace := by
  have hxyx : (X*Y*X).trace = (X*X*Y).trace := Matrix.trace_mul_cycle X Y X
  have hyxx : (Y*X*X).trace = (X*X*Y).trace := (Matrix.trace_mul_cycle Y X X).trans hxyx
  have hyyx : (Y*Y*X).trace = (X*Y*Y).trace := Matrix.trace_mul_cycle Y Y X
  have hyxy : (Y*X*Y).trace = (X*Y*Y).trace := (Matrix.trace_mul_cycle Y X Y).trans hyyx
  simp only [pow_succ,pow_zero,one_mul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,hxyx,hyxx,hyyx,hyxy]
  ring

/-- The cubic value at i is reconstructed from the two real affine
evaluations and the two pure cubes. -/
theorem trace_cube_matrix_complex_polarization
    {J : Type*} [Fintype J] [DecidableEq J]
    (X Y : Matrix J J ℂ) :
    ((X+Complex.I • Y)^3).trace =
      2*(X^3).trace-(((X+Y)^3).trace+((X-Y)^3).trace)/2+
        Complex.I*((((X+Y)^3).trace-((X-Y)^3).trace)/2-2*(Y^3).trace) := by
  have hp := trace_cube_matrix_add_smul X Y (1 : ℂ)
  have hm := trace_cube_matrix_add_smul X Y (-1 : ℂ)
  rw [one_smul] at hp
  rw [neg_one_smul,← sub_eq_add_neg] at hm
  have hI : Complex.I^2 = -1 := by rw [pow_two,Complex.I_mul_I]
  rw [trace_cube_matrix_add_smul X Y Complex.I,hp,hm,hI,
    show Complex.I^3 = -Complex.I by rw [pow_succ,hI,neg_one_mul]]
  ring

end LevyProbe
