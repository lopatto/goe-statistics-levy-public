module

public import Gaussian.DeformedRowConcentration
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Gaussian Schur fluctuations with one or more additional deleted sites. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate

namespace LevyProbe

private theorem zeroSites_zeroSites_union {n : ℕ} (y : UpperEntries n) (S T : Finset (Fin n)) :
    zeroSites (zeroSites y S) T = zeroSites y (S ∪ T) := by
  funext a
  unfold zeroSites
  simp only [Finset.mem_union]
  split <;> split <;> simp_all

/-- The genuine active resolvent coefficients, padded by zero only at
the additional deleted sites. The row index is already excluded by the type. -/
def excludedSchurCoefficient {n : ℕ} (y : UpperEntries n) (i : Fin n) (S : Finset (Fin n))
    (E η : ℝ) : Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℂ :=
  Matrix.of fun j k =>
    if j.val ∈ S ∨ k.val ∈ S then 0
    else resolventEntry (zeroSites y (insert i S)) j k E η

theorem measurable_excludedSchurCoefficient {n : ℕ} (i : Fin n) (S : Finset (Fin n))
    (j k : {j : Fin n // j ≠ i}) (E η : ℝ) (hη : η ≠ 0) :
    Measurable (fun y : UpperEntries n => excludedSchurCoefficient y i S E η j k) := by
  by_cases h : j.val ∈ S ∨ k.val ∈ S
  · simp [excludedSchurCoefficient,h]
  · simp only [excludedSchurCoefficient,Matrix.of_apply,ite_eq_right h]
    exact (continuous_resolventEntry j.val k.val E η hη).measurable.comp
      (measurable_zeroSites (insert i S))

private theorem excludedSchurCoefficient_zeroSites {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S T : Finset (Fin n)) (hT : T ⊆ insert i S) (E η : ℝ) :
    excludedSchurCoefficient (zeroSites y T) i S E η = excludedSchurCoefficient y i S E η := by
  simp only [excludedSchurCoefficient,zeroSites_zeroSites_union,Finset.union_eq_right.mpr hT]

/-- The centered quadratic Schur fluctuation with the actual Gaussian
variance and original dimension. -/
def gaussianSchurFluctuation {n : ℕ} (y : UpperEntries n) (s : ℝ)
    (i : Fin n) (S : Finset (Fin n)) (E η : ℝ) : ℂ :=
  let A := excludedSchurCoefficient y i S E η
  realRowQuadraticForm A (fun j => symmetricFill y i j) -
    ((s/(n : ℝ) : ℝ) : ℂ)*A.trace

/-- Without extra deletions, the coefficient is the exact one-site Schur minor. -/
theorem excludedSchurCoefficient_empty {n : ℕ} (y : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : η ≠ 0) :
    excludedSchurCoefficient y i ∅ E η = minorResolvent y i E η := by
  ext j k
  simp only [excludedSchurCoefficient,Matrix.of_apply,Finset.notMem_empty,or_false,ite_false]
  exact (minorResolvent_apply_eq_padded y i j k E η hη).symm

/-- A double-deletion Schur fluctuation is measurable in the matrix law. -/
theorem measurable_gaussianSchurFluctuation {n : ℕ} (s : ℝ) (i : Fin n)
    (S : Finset (Fin n)) (E η : ℝ) (hη : η ≠ 0) :
    Measurable (fun y : UpperEntries n => gaussianSchurFluctuation y s i S E η) := by
  let J := {j : Fin n // j ≠ i}
  let A (y : UpperEntries n) := excludedSchurCoefficient y i S E η
  let r (j : J) (y : UpperEntries n) : ℂ := symmetricFill y i j
  have hr (j : J) : Measurable (r j) :=
    Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (rowUpperIndex i j.val))
  have hA (j k : J) : Measurable (fun y => A y j k) :=
    measurable_excludedSchurCoefficient i S j k E η hη
  have hT : Measurable (fun y => (A y).trace) := by
    unfold Matrix.trace
    exact Finset.measurable_fun_sum _ fun j _ => hA j j
  have hQ : Measurable (fun y : UpperEntries n =>
      realRowQuadraticForm (A y) (fun j => symmetricFill y i j)) := by
    unfold realRowQuadraticForm dotProduct Matrix.mulVec
    exact Finset.measurable_fun_sum _ fun j _ => (hr j).mul
      (Finset.measurable_fun_sum _ fun k _ => (hA j k).mul (hr k))
  exact hQ.sub (hT.const_mul _)

/-- A fluctuation with an extra deletion depends only on coordinates
outside those deleted sites. -/
theorem gaussianSchurFluctuation_zeroSites {n : ℕ} (y : UpperEntries n) (s : ℝ)
    (i : Fin n) (S T : Finset (Fin n)) (hi : i ∉ T) (hT : T ⊆ S) (E η : ℝ) :
    gaussianSchurFluctuation (zeroSites y T) s i S E η = gaussianSchurFluctuation y s i S E η := by
  have hsub : T ⊆ insert i S := hT.trans (Finset.subset_insert _ _)
  let A := excludedSchurCoefficient y i S E η
  have hQuad : realRowQuadraticForm A (fun j => symmetricFill (zeroSites y T) i j) =
      realRowQuadraticForm A (fun j => symmetricFill y i j) := by
    simp only [realRowQuadraticForm,dotProduct,Matrix.mulVec,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hj : j.val ∈ T
    · have h : j.val ∈ S ∨ k.val ∈ S := Or.inl (hT hj)
      simp [A,excludedSchurCoefficient,h]
    by_cases hk : k.val ∈ T
    · have h : j.val ∈ S ∨ k.val ∈ S := Or.inr (hT hk)
      simp [A,excludedSchurCoefficient,h]
    simp [symmetricFill_zeroSites,hi,hj,hk]
  simp only [gaussianSchurFluctuation,excludedSchurCoefficient_zeroSites y i S T hsub E η]
  exact congrArg (fun z => z-((s/(n : ℝ) : ℝ) : ℂ)*A.trace) hQuad

/-- All finitely deleted Gaussian Schur fluctuations are orthogonal to a
measurable test of the complementary matrix when the tested product is integrable. -/
theorem integral_mul_gaussianSchurFluctuation_eq_zero {n : ℕ} (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0) {s : ℝ} (hs : 0 ≤ s)
    (i : Fin n) (S : Finset (Fin n)) (E η : ℝ) (hη : η ≠ 0)
    (T : UpperEntries n → ℂ) (hT : Measurable T)
    (hInt : Integrable (fun y => T (zeroSites y {i})*gaussianSchurFluctuation y s i S E η)
      (gaussianFrom u s)) :
    (∫ y, T (zeroSites y {i})*gaussianSchurFluctuation y s i S E η ∂(gaussianFrom u s)) = 0 := by
  let A (y : UpperEntries n) := excludedSchurCoefficient y i S E η
  have hA (j k : {a : Fin n // a ≠ i}) : Measurable (fun y => A y j k) :=
    measurable_excludedSchurCoefficient i S j k E η hη
  have hEq (y : UpperEntries n) : A (zeroSites y {i}) = A y :=
    excludedSchurCoefficient_zeroSites y i S {i}
      (by simp [Finset.singleton_subset_iff]) E η
  have hInt' : Integrable (fun y =>
      let A' := A (zeroSites y {i})
      T (zeroSites y {i})*(realRowQuadraticForm A' (fun j => symmetricFill y i j) -
        ((s/(n : ℝ) : ℝ) : ℂ)*A'.trace)) (gaussianFrom u s) := by
    simpa only [hEq,gaussianSchurFluctuation] using hInt
  have h := integral_mul_gaussianMinorRowCentered_eq_zero u hu i hs A hA T hT hInt'
  simpa only [hEq,gaussianSchurFluctuation] using h

end LevyProbe
