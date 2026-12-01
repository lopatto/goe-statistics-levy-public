module

public import EntryLaw.WeightedGaussian

/-! Gaussian diagonal covariance, including the lower-tail input for the
denominator induction. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace LevyProbe

/-- The square root of a nonnegative diagonal covariance acts coordinatewise. -/
theorem map_standardGaussian_diag_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ j, 0 ≤ d j) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
      (fun x => toLp 2 (fun j => Real.sqrt (d j) * x j)) =
        multivariateGaussian (0 : EuclideanSpace ℝ ι) (Matrix.diagonal d) := by
  let B := Matrix.diagonal (fun j => Real.sqrt (d j))
  have hB : 0 ≤ B := (Matrix.nonneg_iff_posSemidef).mpr
    (Matrix.posSemidef_diagonal_iff.mpr (fun j => Real.sqrt_nonneg _))
  have hBsq : B * B = Matrix.diagonal d := by
    dsimp only [B]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    rw [← sq, Real.sq_sqrt (hd j)]
  have hRoot : CFC.sqrt (Matrix.diagonal d) = B := CFC.sqrt_unique hBsq hB
  rw [multivariateGaussian, hRoot, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, zero_add, Matrix.toEuclideanCLM_toLp]
  congr 1
  funext j
  simp [B, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul]

/-- The lower concentration estimate with the true mean for a diagonal Gaussian
covariance. The weights and the dimension may come from a fixed minor. -/
theorem measureReal_diagonalGaussian_absPower_small_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α η : ℝ} (hα : α ∈ Ioo 0 2) (hη : 0 < η)
    {N : ℕ} (hN : 0 < N) (hDim : Fintype.card ι ≤ N) (hLog : 2 ≤ Real.log N)
    (d : ι → ℝ) (hd : ∀ j, 0 ≤ d j) (hcap : ∀ j, d j ≤ η⁻¹) :
    (multivariateGaussian 0 (Matrix.diagonal d)).real
      {w : EuclideanSpace ℝ ι |
        (∑ j, |w j|^α) / (N : ℝ) <
          (∫ y : ℝ, |y|^α ∂gaussianReal 0 1) * (∑ j, (d j)^(α/2)) / (N : ℝ) -
            (Real.log N)^4/(Real.sqrt N*η^(α/2))} ≤
      2 * Real.exp (-(Real.log N)^2/6560) := by
  let P := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (Matrix.diagonal d)
  let f (x : ι → ℝ) := toLp 2 (fun j => Real.sqrt (d j) * x j)
  let m := ∫ y : ℝ, |y|^α ∂gaussianReal 0 1
  let Δ := (Real.log N)^4/(Real.sqrt N*η^(α/2))
  let S : Set (EuclideanSpace ℝ ι) :=
    {w | (∑ j, |w j|^α)/(N : ℝ) < m*(∑ j, (d j)^(α/2))/(N : ℝ) - Δ}
  have hf : Measurable f := by unfold f; fun_prop
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hMap : P.map f = γ := map_standardGaussian_diag_scale d hd
  change γ.real S ≤ _
  rw [← hMap, map_measureReal_apply hf hS]
  have hSub : f ⁻¹' S ⊆
      {x | Δ < |(∑ j, (d j)^(α/2) * (|x j|^α - m))/(N : ℝ)|} := by
    intro x hx
    have hPoint (j : ι) : |f x j|^α = (d j)^(α/2)*|x j|^α := by
      change |Real.sqrt (d j) * x j|^α = _
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (hd j), show (1/2 : ℝ)*α = α/2 by ring]
    have hx' : (∑ j, |f x j|^α)/(N : ℝ) < m*(∑ j, (d j)^(α/2))/(N : ℝ) - Δ := hx
    simp_rw [hPoint] at hx'
    have hCenter :
        (∑ j, (d j)^(α/2) * (|x j|^α - m))/(N : ℝ) =
          (∑ j, (d j)^(α/2)*|x j|^α)/(N : ℝ) - m*(∑ j, (d j)^(α/2))/(N : ℝ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_div]
      rw [mul_comm (∑ i, (d i)^(α/2))]
    change Δ < |(∑ j, (d j)^(α/2) * (|x j|^α - m))/(N : ℝ)|
    rw [hCenter]
    have h := neg_le_abs ((∑ j, (d j)^(α/2)*|x j|^α)/(N : ℝ) - m*(∑ j, (d j)^(α/2))/(N : ℝ))
    linarith only [hx', h]
  exact (measureReal_mono hSub).trans
    (measureReal_weighted_absPower_standardGaussian_log_tail_le hα hη hN hDim hLog d hd hcap)

end LevyProbe
