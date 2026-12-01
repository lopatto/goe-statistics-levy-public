module

public import Gaussian.GOEGUECount
public import Gaussian.GOEDecimationMoments
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.Matrix

/-! The normalized unitary determinant density is a constant times the squared
Vandermonde–Gaussian weight on the oscillator scale. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Polynomial Set TauCeti
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The unnormalized Gaussian unitary oscillator weight. -/
def gaussianSquaredVandermondeWeight {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ((∏ i, decimationGaussian (a i)) * (Matrix.vandermonde a).det) ^ 2

private theorem det_vandermonde_scaled {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    (Matrix.vandermonde (fun i => c * a i)).det =
      (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, c) * (Matrix.vandermonde a).det := by
  simp only [Matrix.det_vandermonde, ← mul_sub, Finset.prod_mul_distrib]

/-- The Hermite evaluation determinant is the Gaussian-weighted Vandermonde
with a positive normalization constant. -/
theorem hermiteEvaluationMatrix_det_eq_pos_mul_vandermonde (n : ℕ) :
    ∃ c > 0, ∀ a : Fin n → ℝ, (hermiteEvaluationMatrix n a).det =
      c * ((∏ i, decimationGaussian (a i)) * (Matrix.vandermonde a).det) := by
  let d (j : Fin n) := (Real.sqrt ((j.val.factorial : ℝ) * Real.sqrt Real.pi))⁻¹
  let s := Real.sqrt 2
  let C : ℝ := (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, s) * ∏ i : Fin n, d i
  have hd (i : Fin n) : 0 < d i := by
    unfold d
    apply inv_pos.mpr
    have hfact : 0 < (i.val.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact Real.sqrt_pos.mpr (mul_pos hfact (Real.sqrt_pos.mpr Real.pi_pos))
  have hs : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hC : 0 < C := mul_pos (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => hs)
    (Finset.prod_pos fun i _ => hd i)
  refine ⟨C, hC, ?_⟩
  intro a
  have hEntry (i j : Fin n) : ((hermiteEvaluationMatrix n a).transpose) i j =
      d j * (decimationGaussian (a i) * aeval (s * a i) (hermite j.val)) := by
    rw [Matrix.transpose_apply]
    change hermiteFunction j.val (a i) = _
    rw [hermiteFunction_def]
    have hexp : Real.exp (-(a i ^ 2 / 2)) = decimationGaussian (a i) := by
      unfold decimationGaussian
      congr 1
      ring
    rw [hexp, div_eq_mul_inv]
    simp only [d, s, mul_comm (a i) (Real.sqrt 2)]
    ring
  have hMat : (hermiteEvaluationMatrix n a).transpose = Matrix.of (fun i j : Fin n =>
      d j * (Matrix.of fun i j : Fin n => decimationGaussian (a i) * aeval (s * a i) (hermite j.val)) i j) :=
    Matrix.ext hEntry
  rw [← det_transpose (hermiteEvaluationMatrix n a), hMat, Matrix.det_mul_row,
    det_hermiteEval_scaled (fun i => s * a i) (fun i => decimationGaussian (a i)),
    det_vandermonde_scaled]
  unfold C
  ring

/-- The normalized unitary density has the squared Vandermonde form, with a positive
normalization constant depending only on the number of coordinates. -/
theorem gueOscillatorDensity_eq_pos_mul_vandermonde (n : ℕ) :
    ∃ c > 0, ∀ a : Fin n → ℝ, gueOscillatorDensity n a = c * gaussianSquaredVandermondeWeight a := by
  obtain ⟨C, hC, hDet⟩ := hermiteEvaluationMatrix_det_eq_pos_mul_vandermonde n
  refine ⟨C ^ 2 / (n.factorial : ℝ), div_pos (pow_pos hC _) (Nat.cast_pos.mpr (Nat.factorial_pos _)), ?_⟩
  intro a
  rw [gueOscillatorDensity, hDet, gaussianSquaredVandermondeWeight, mul_pow, ← div_mul_eq_mul_div]

/-- The oscillator density itself is invariant under all permutations of the coordinates. -/
theorem gueOscillatorDensity_comp_perm {n : ℕ} (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    gueOscillatorDensity n (a ∘ σ) = gueOscillatorDensity n a := by
  unfold gueOscillatorDensity
  have hM : hermiteEvaluationMatrix n (a ∘ σ) = (hermiteEvaluationMatrix n a).submatrix id σ := rfl
  have hA : |(hermiteEvaluationMatrix n (a ∘ σ)).det| = |(hermiteEvaluationMatrix n a).det| := by
    rw [hM]
    exact Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) σ _
  rw [← sq_abs (Matrix.det _), hA, sq_abs]

/-- The unitary oscillator density is Borel measurable. -/
theorem measurable_gueOscillatorDensity (n : ℕ) : Measurable (gueOscillatorDensity n) := by
  have h : Continuous (hermiteEvaluationMatrix n) := by
    unfold hermiteEvaluationMatrix evaluationMatrix
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_hermiteFunction i.val).comp (continuous_apply j)
  unfold gueOscillatorDensity
  exact ((h.matrix_det.pow 2).div_const _).measurable

private theorem integrable_gueOscillatorDensity (n : ℕ) : Integrable (gueOscillatorDensity n) := by
  let f (i : Fin n) := hermiteFunction i.val
  have h := integrable_det_evaluationMatrix_mul (μ := (volume : Measure ℝ)) f f
    (fun i j => integrable_hermiteFunction_mul i j)
  unfold gueOscillatorDensity hermiteEvaluationMatrix
  simp only [pow_two, div_eq_mul_inv]
  exact h.mul_const _

/-- Probability measure of the unordered Gaussian unitary oscillator coordinates. -/
def gueOscillatorModel (n : ℕ) : Measure (Fin n → ℝ) :=
  volume.withDensity fun a => ENNReal.ofReal (gueOscillatorDensity n a)

/-- The unitary oscillator density is nonnegative. -/
theorem gueOscillatorDensity_nonneg (n : ℕ) (a : Fin n → ℝ) : 0 ≤ gueOscillatorDensity n a := by
  unfold gueOscillatorDensity
  positivity

instance gueOscillatorModel_probability (n : ℕ) : IsProbabilityMeasure (gueOscillatorModel n) := by
  constructor
  rw [gueOscillatorModel, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gueOscillatorDensity n)
      (ae_of_all _ (gueOscillatorDensity_nonneg n)), integral_gueOscillatorDensity, ENNReal.ofReal_one]

/-- Integrals against the probability model are the corresponding weighted integrals. -/
theorem integral_gueOscillatorModel (n : ℕ) (g : (Fin n → ℝ) → ℝ) :
    (∫ x, g x ∂(gueOscillatorModel n)) = ∫ x, g x * gueOscillatorDensity n x := by
  rw [gueOscillatorModel, integral_withDensity_eq_integral_toReal_smul (measurable_gueOscillatorDensity n).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (gueOscillatorDensity_nonneg n x), smul_eq_mul, mul_comm]

end LevyProbe
