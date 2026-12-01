module

public import Gaussian.GOEHermiteSign
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The even-GOE skew Gram matrix is inverted by the finite derivative ladder. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory TauCeti
open scoped BigOperators Interval

namespace LevyProbe

/-- `universalityperturbation3`: the skew Hermite moments of the sign kernel. -/
def hermiteSkewMomentMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x, hermiteFunction i x * hermiteSignPrimitive j x

/-- `universalityperturbation3`: the derivative on the Hermite basis, truncated to the first `n` modes. -/
def hermiteDerivativeMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i.val + 1 = j.val then Real.sqrt ((j.val : ℝ) / 2) else 0) -
      (if j.val + 1 = i.val then Real.sqrt (((j.val : ℝ) + 1) / 2) else 0)

/-- `universalityperturbation3`: the derivative matrix is skew-symmetric. -/
theorem hermiteDerivativeMatrix_skew (n : ℕ) (i j : Fin n) :
    hermiteDerivativeMatrix n i j = -hermiteDerivativeMatrix n j i := by
  unfold hermiteDerivativeMatrix
  simp only [Matrix.of_apply]
  by_cases h₁ : i.val + 1 = j.val
  · have h₂ : ¬j.val + 1 = i.val := by omega
    have hcast : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast h₁.symm
    simp [h₁, h₂, hcast]
  · by_cases h₂ : j.val + 1 = i.val
    · have hcast : (i.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast h₂.symm
      simp [h₁, h₂, hcast]
    · simp [h₁, h₂]

private theorem sum_fin_val_ite {n : ℕ} (m : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin n, if i.val = m then f i.val else 0) = if m < n then f m else 0 := by
  classical
  split_ifs with hm
  · let i₀ : Fin n := ⟨m, hm⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hi
      have hne : i.val ≠ m := fun h => hi (Fin.ext h)
      simp [hne]
    · simp
  · exact Finset.sum_eq_zero fun i _ => by
      have hne : i.val ≠ m := fun h => hm (h ▸ i.isLt)
      simp [hne]

private theorem sum_hermiteDerivativeMatrix_mul {n : ℕ} (j : Fin n) (v : ℕ → ℝ) :
    (∑ i : Fin n, hermiteDerivativeMatrix n i j * v i) =
      Real.sqrt ((j.val : ℝ) / 2) * v (j.val - 1) -
        if j.val + 1 < n then Real.sqrt (((j.val : ℝ) + 1) / 2) * v (j.val + 1) else 0 := by
  simp only [hermiteDerivativeMatrix, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  congr 1
  · by_cases hj : j.val = 0
    · simp [hj]
    · have heq (i : Fin n) : i.val + 1 = j.val ↔ i.val = j.val - 1 := by omega
      simp_rw [heq]
      have h := sum_fin_val_ite (n := n) (j.val - 1) (fun i => Real.sqrt ((j.val : ℝ) / 2) * v i)
      rw [ite_eq_left (by have := j.isLt; omega : j.val - 1 < n)] at h
      exact h
  · have heq (i : Fin n) : j.val + 1 = i.val ↔ i.val = j.val + 1 := eq_comm
    simp_rw [heq]
    exact sum_fin_val_ite (j.val + 1) (fun i => Real.sqrt (((j.val : ℝ) + 1) / 2) * v i)

private theorem hermiteSignPrimitive_ladder (j : ℕ) (y : ℝ) :
    hermiteFunction j y = Real.sqrt ((j : ℝ) / 2) * hermiteSignPrimitive (j - 1) y -
      Real.sqrt (((j : ℝ) + 1) / 2) * hermiteSignPrimitive (j + 1) y := by
  rw [← goeSignPrimitive_deriv_hermiteFunction j y,
    show deriv (hermiteFunction j) = fun x => Real.sqrt ((j : ℝ) / 2) * hermiteFunction (j - 1) x -
      Real.sqrt (((j : ℝ) + 1) / 2) * hermiteFunction (j + 1) x from funext (deriv_hermiteFunction j)]
  rw [goeSignPrimitive_sub ((integrable_hermiteFunction _).const_mul _)
      ((integrable_hermiteFunction _).const_mul _), goeSignPrimitive_const_mul, goeSignPrimitive_const_mul]
  rfl

/-- `universalityperturbation3`: the derivative ladder applied to the sign primitives yields the
original Hermite mode and precisely the single truncated boundary term. -/
theorem sum_hermiteDerivativeMatrix_mul_sign {n : ℕ} (j : Fin n) (y : ℝ) :
    (∑ i : Fin n, hermiteDerivativeMatrix n i j * hermiteSignPrimitive i y) =
      hermiteFunction j y + if j.val + 1 = n then Real.sqrt ((n : ℝ) / 2) * hermiteSignPrimitive n y else 0 := by
  rw [sum_hermiteDerivativeMatrix_mul j (fun i => hermiteSignPrimitive i y)]
  by_cases hj : j.val + 1 < n
  · rw [ite_eq_left hj, ite_eq_right (ne_of_lt hj), add_zero]
    exact (hermiteSignPrimitive_ladder j y).symm
  · have heq : j.val + 1 = n := by have := j.isLt; omega
    rw [ite_eq_right hj, ite_eq_left heq, hermiteSignPrimitive_ladder]
    have hn : (j.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq
    rw [hn, heq]
    ring

/-- `universalityperturbation3`: in even dimension the truncated derivative matrix is the
right inverse of the skew moment matrix. -/
theorem hermiteSkewMomentMatrix_mul_derivative {n : ℕ} (hn : Even n) :
    hermiteSkewMomentMatrix n * hermiteDerivativeMatrix n = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [hermiteSkewMomentMatrix, Matrix.of_apply]
  have hs (a : Fin n) : (∫ x, hermiteFunction i x * hermiteSignPrimitive a x) * hermiteDerivativeMatrix n a j =
      ∫ x, hermiteDerivativeMatrix n a j * (hermiteFunction i x * hermiteSignPrimitive a x) := by
    rw [integral_const_mul, mul_comm]
  simp_rw [hs]
  have hInt := integral_finsetSum (μ := (volume : Measure ℝ)) (Finset.univ : Finset (Fin n))
    (f := fun a x => hermiteDerivativeMatrix n a j * (hermiteFunction i x * hermiteSignPrimitive a x))
    (fun a _ => (integrable_mul_hermiteSignPrimitive (integrable_hermiteFunction i) a).const_mul _)
  rw [← hInt]
  have hsum (x : ℝ) : (∑ a : Fin n,
      hermiteDerivativeMatrix n a j * (hermiteFunction i x * hermiteSignPrimitive a x)) =
      hermiteFunction i x * (∑ a : Fin n, hermiteDerivativeMatrix n a j * hermiteSignPrimitive a x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hsum, sum_hermiteDerivativeMatrix_mul_sign]
  have horth : (∫ x, hermiteFunction i x * hermiteFunction j x) = if i = j then 1 else 0 := by
    rw [integral_hermiteFunction_mul_hermiteFunction]
    simp only [Fin.val_inj]
  by_cases hj : j.val + 1 = n
  · simp only [ite_eq_left hj, mul_add]
    have htail (x : ℝ) : hermiteFunction i x * (Real.sqrt ((n : ℝ) / 2) * hermiteSignPrimitive n x) =
        Real.sqrt ((n : ℝ) / 2) * (hermiteFunction i x * hermiteSignPrimitive n x) := by ring
    simp_rw [htail]
    rw [integral_add (integrable_hermiteFunction_mul i j)
      ((integrable_mul_hermiteSignPrimitive (integrable_hermiteFunction i) n).const_mul _),
      integral_const_mul, integral_hermite_mul_signPrimitive_eq_zero_of_even hn i i.isLt, mul_zero, add_zero]
    exact horth
  · simp only [ite_eq_right hj, add_zero]
    exact horth

/-- `universalityperturbation3`: the even Hermite skew moment inverse is the derivative ladder. -/
theorem inv_hermiteSkewMomentMatrix {n : ℕ} (hn : Even n) :
    (hermiteSkewMomentMatrix n)⁻¹ = hermiteDerivativeMatrix n :=
  Matrix.inv_eq_right_inv (hermiteSkewMomentMatrix_mul_derivative hn)

/-- `universalityperturbation3`: the scalar kernel expressed using the inverse skew moments. -/
def hermiteSkewMomentS (n : ℕ) (x y : ℝ) : ℝ :=
  -(∑ i : Fin n, ∑ j : Fin n,
    hermiteFunction i x * (hermiteSkewMomentMatrix n)⁻¹ i j * hermiteSignPrimitive j y)

private theorem neg_sum_mul_hermiteDerivativeMatrix (n : ℕ) (u v : Fin n → ℝ) :
    -(∑ i : Fin n, ∑ j : Fin n, u i * hermiteDerivativeMatrix n i j * v j) =
      ∑ i : Fin n, u i * (∑ j : Fin n, hermiteDerivativeMatrix n j i * v j) := by
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, -(u i * hermiteDerivativeMatrix n i j * v j) := by
      simp only [Finset.sum_neg_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hermiteDerivativeMatrix_skew n i j]
      ring

/-- `universalityperturbation3`: the scalar finite even-GOE kernel is the projection sum plus
its last-mode correction, with the sign primitive based at the origin. -/
theorem hermiteSkewMomentS_eq_goeHermiteS {n : ℕ} (hn : 0 < n) (hEven : Even n) (x y : ℝ) :
    hermiteSkewMomentS n x y = goeHermiteS n x y := by
  unfold hermiteSkewMomentS goeHermiteS
  rw [inv_hermiteSkewMomentMatrix hEven, neg_sum_mul_hermiteDerivativeMatrix]
  simp_rw [sum_hermiteDerivativeMatrix_mul_sign, mul_add, Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => hermiteFunction i x * hermiteFunction i y)]
  congr 1
  have heq (i : Fin n) : i.val + 1 = n ↔ i.val = n - 1 := by omega
  simp_rw [mul_ite, mul_zero, heq]
  have hs := sum_fin_val_ite (n := n) (n - 1)
    (fun i => hermiteFunction i x * (Real.sqrt ((n : ℝ) / 2) * hermiteSignPrimitive n y))
  rw [ite_eq_left (by omega : n - 1 < n)] at hs
  rw [hs, hermiteSignPrimitive_eq_primitive_of_even hEven]
  ring

/-- `universalityperturbation3`: the integrated block expressed by the inverse skew moments. -/
def hermiteSkewMomentIS (n : ℕ) (x y : ℝ) : ℝ :=
  -(∑ i : Fin n, ∑ j : Fin n,
    hermiteSignPrimitive i x * (hermiteSkewMomentMatrix n)⁻¹ i j * hermiteSignPrimitive j y)

/-- `universalityperturbation3`: the integrated skew block has zero diagonal. -/
theorem hermiteSkewMomentIS_diag {n : ℕ} (hEven : Even n) (x : ℝ) : hermiteSkewMomentIS n x x = 0 := by
  unfold hermiteSkewMomentIS
  rw [inv_hermiteSkewMomentMatrix hEven]
  let a (i : Fin n) := hermiteSignPrimitive i x
  let D := hermiteDerivativeMatrix n
  have h : (∑ i : Fin n, ∑ j : Fin n, a i * D i j * a j) =
      -(∑ i : Fin n, ∑ j : Fin n, a i * D i j * a j) := by
    calc
      _ = ∑ j : Fin n, ∑ i : Fin n, a i * D i j * a j := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, -(a j * D j i * a i) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [show D i j = -D j i from hermiteDerivativeMatrix_skew n i j]
        ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  change -(∑ i : Fin n, ∑ j : Fin n, a i * D i j * a j) = 0
  linarith only [h]

private theorem hasDerivAt_hermiteSkewMomentIS (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun v => hermiteSkewMomentIS n v y) (hermiteSkewMomentS n x y) x := by
  unfold hermiteSkewMomentIS hermiteSkewMomentS
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_).neg
  exact ((hasDerivAt_hermiteSignPrimitive i x).mul_const ((hermiteSkewMomentMatrix n)⁻¹ i j)).mul_const _

/-- `universalityperturbation3`: the skew primitive equals the interval-integral block. -/
theorem hermiteSkewMomentIS_eq_goeHermiteIS {n : ℕ} (hn : 0 < n) (hEven : Even n) (x y : ℝ) :
    hermiteSkewMomentIS n x y = goeHermiteIS n x y := by
  have hc : Continuous (fun t => goeHermiteS n t y) := by
    unfold goeHermiteS
    exact (continuous_finsetSum _ (fun j _ => (continuous_hermiteFunction j).mul continuous_const)).add
      ((continuous_const.mul (continuous_hermiteFunction (n - 1))).mul continuous_const)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => by
    rw [← hermiteSkewMomentS_eq_goeHermiteS hn hEven]
    exact hasDerivAt_hermiteSkewMomentIS n t y) (hc.intervalIntegrable y x)
  rw [hermiteSkewMomentIS_diag hEven, sub_zero] at h
  exact h.symm

end LevyProbe
