module

public import Limiting.StableRowInverseMoment
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! The joint Gaussian and positive stable realization of a frozen stable row. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace LevyProbe

/-- The whole scaled stable row as a coordinatewise function of the positive stable and Gaussian marks. -/
def stableRowMixtureSample {ι : Type*} (α σ : ℝ) (N : ℕ)
    (x : (ι → ℝ) × (ι → ℝ)) (j : ι) : ℝ :=
  (N : ℝ) ^ (-1 / α) * stableGaussianSample (α / 2) (σ ^ α) (x.1 j, x.2 j)

/-- The distribution of the realized row is the product of the scaled stable marginal. -/
theorem measurePreserving_stableRowMixtureSample {ι : Type*} [Fintype ι] {α σ : ℝ}
    (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) {μ : Measure ℝ}
    (hμ : IsStableLaw α σ μ) (N : ℕ) :
    MeasurePreserving (stableRowMixtureSample (ι := ι) α σ N)
      ((Measure.pi (fun _ => positiveStableMeasure (α / 2))).prod
        (Measure.pi (fun _ => gaussianReal 0 1)))
      (Measure.pi (fun _ => scaledStableMarginal α N μ)) := by
  let p := α / 2
  let c := (N : ℝ) ^ (-1 / α)
  let L := positiveStableMeasure p
  let G := gaussianReal 0 1
  let S := scaledStableMarginal α N μ
  let f (x : ℝ × ℝ) := c * stableGaussianSample p (σ ^ α) x
  have hp : 0 < p := half_pos hα
  have hp₁ : p < 1 := by dsimp [p]; linarith
  let : IsProbabilityMeasure L := isProbabilityMeasure_positiveStableMeasure hp hp₁
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure S := isProbabilityMeasure_scaledStableMarginal α N μ
  have hf : Measurable (fun x : ℝ × ℝ => stableGaussianSample p (σ ^ α) x) := by
    unfold stableGaussianSample
    fun_prop
  have hc : Measurable (fun x : ℝ => c * x) := by fun_prop
  have hOne : MeasurePreserving f (L.prod G) S := by
    refine ⟨hc.comp hf, ?_⟩
    have hs := stableGaussianMixture_eq_of_isStableLaw hα hα₂ hσ hμ
    change Measure.map ((fun x => c * x) ∘ (stableGaussianSample p (σ ^ α))) (L.prod G) = _
    rw [← Measure.map_map hc hf]
    change Measure.map (fun x => c * x) (stableGaussianMixture p (σ ^ α)) = _
    rw [hs]
    rfl
  have hP : MeasurePreserving (fun x : ι → ℝ × ℝ => fun j => f (x j))
      (Measure.pi (fun _ => L.prod G)) (Measure.pi (fun _ => S)) :=
    measurePreserving_pi _ _ (fun _ => hOne)
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  have he : MeasurePreserving e (Measure.pi (fun _ => L.prod G))
      ((Measure.pi (fun _ : ι => L)).prod (Measure.pi (fun _ : ι => G))) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => L) (fun _ => G)
  exact hP.comp he.symm

theorem ae_nonneg_positiveStablePi {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    ∀ᵐ x : ι → ℝ ∂Measure.pi (fun _ => positiveStableMeasure p), ∀ j, 0 ≤ x j := by
  let : IsProbabilityMeasure (positiveStableMeasure p) := isProbabilityMeasure_positiveStableMeasure hp hp₁
  rw [ae_all_iff]
  intro j
  exact (measurePreserving_eval (fun _ : ι => positiveStableMeasure p) j).quasiMeasurePreserving.ae
    (ae_nonneg_positiveStableMeasure hp hp₁)

/-- Coefficient of one positive stable mark after the Gaussian row has been frozen. -/
def stableRowMixtureWeight (α σ : ℝ) (N : ℕ) (g : ℝ) : ℝ :=
  2 * mixtureScale (α / 2) (σ ^ α) * ((N : ℝ) ^ (-1 / α)) ^ 2 * g ^ 2

theorem stableRowMixtureWeight_nonneg {α σ : ℝ} (hα₂ : α < 2) (hσ : 0 < σ)
    (N : ℕ) (g : ℝ) : 0 ≤ stableRowMixtureWeight α σ N g := by
  have hM := mixtureScale_pos (show α / 2 < 1 by linarith) (Real.rpow_pos_of_pos hσ α)
  unfold stableRowMixtureWeight
  positivity

theorem stableRowMixtureSample_sq {ι : Type*} {α σ : ℝ} (hα₂ : α < 2) (hσ : 0 < σ)
    (N : ℕ) (l g : ι → ℝ) (j : ι) (hl : 0 ≤ l j) :
    (stableRowMixtureSample α σ N (l, g) j) ^ 2 =
      stableRowMixtureWeight α σ N (g j) * l j := by
  have hMix := mixtureScale_pos (show α / 2 < 1 by linarith) (Real.rpow_pos_of_pos hσ α)
  unfold stableRowMixtureSample stableGaussianSample stableRowMixtureWeight
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * mixtureScale (α / 2) (σ ^ α) * l j)]
  ring

/-- The unshifted denominator after fixing the Gaussian marks. -/
def stableRowMixtureSum {ι : Type*} [Fintype ι] (α σ : ℝ) (N : ℕ)
    (A : ι → ℂ) (g l : ι → ℝ) : ℂ :=
  ∑ j, A j * ((stableRowMixtureWeight α σ N (g j) * l j : ℝ) : ℂ)

theorem measurable_stableRowMixtureSum {ι : Type*} [Fintype ι] (α σ : ℝ) (N : ℕ)
    (A : ι → ℂ) (g : ι → ℝ) : Measurable (stableRowMixtureSum α σ N A g) := by
  unfold stableRowMixtureSum
  fun_prop

theorem stableRowDenominator_stableRowMixtureSample {ι : Type*} [Fintype ι]
    {α σ : ℝ} (hα₂ : α < 2) (hσ : 0 < σ) (N : ℕ) (z : ℂ) (A : ι → ℂ)
    (l g : ι → ℝ) (hl : ∀ j, 0 ≤ l j) :
    stableRowDenominator z A (stableRowMixtureSample α σ N (l, g)) =
      -Complex.I * z + stableRowMixtureSum α σ N A g l := by
  unfold stableRowDenominator stableRowMixtureSum
  simp_rw [stableRowMixtureSample_sq hα₂ hσ N l g _ (hl _)]

private theorem gamma_mul_stableRowMixtureWeight_rpow {α σ : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    (hσ : 0 < σ) {N : ℕ} (hN : 0 < N) (g : ℝ) :
    Real.Gamma (1 - α / 2) * stableRowMixtureWeight α σ N g ^ (α / 2) =
      ((2 : ℝ) ^ (α / 2) * σ ^ α / (N : ℝ)) * |g| ^ α := by
  let p := α / 2
  let a := mixtureScale p (σ ^ α)
  let c := (N : ℝ) ^ (-1 / α)
  have hp : 0 < p := half_pos hα
  have hp₁ : p < 1 := by dsimp [p]; linarith
  have hκ : 0 < σ ^ α := Real.rpow_pos_of_pos hσ _
  have ha : 0 < a := mixtureScale_pos hp₁ hκ
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hc : 0 < c := Real.rpow_pos_of_pos hN' _
  have hTwo : 2 * p = α := by dsimp [p]; ring
  have hScale : (c ^ 2) ^ p = (N : ℝ)⁻¹ := by
    rw [rpow_sq_eq_abs_rpow, abs_of_pos hc, hTwo]
    unfold c
    rw [← Real.rpow_mul hN'.le, neg_div, neg_mul, one_div_mul_cancel hα.ne', Real.rpow_neg_one]
  change Real.Gamma (1 - p) * (2 * a * c ^ 2 * g ^ 2) ^ p = (2 ^ p * σ ^ α / (N : ℝ)) * |g| ^ α
  rw [Real.mul_rpow (by positivity : 0 ≤ 2 * a * c ^ 2) (sq_nonneg g),
    Real.mul_rpow (by positivity : 0 ≤ 2 * a) (sq_nonneg c),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.le, hScale, rpow_sq_eq_abs_rpow, hTwo]
  calc
    _ = (Real.Gamma (1 - p) * a ^ p) * 2 ^ p * (N : ℝ)⁻¹ * |g| ^ α := by ring
    _ = _ := by rw [show Real.Gamma (1 - p) * a ^ p = σ ^ α from gamma_mul_mixtureScale_rpow hp hp₁ hκ]; ring

/-- Conditional on Gaussian marks, the positive stable row has the exact paired Laplace profile. -/
theorem integral_cexp_neg_angularPairing_stableRowMixtureSum {ι : Type*} [Fintype ι]
    {α σ : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) {N : ℕ} (hN : 0 < N)
    (A : ι → ℂ) (hA : ∀ j, 0 ≤ (A j).re) (g : ι → ℝ) {u : ℂ}
    (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) :
    (∫ l : ι → ℝ, Complex.exp (-(angularPairing (stableRowMixtureSum α σ N A g l) u))
      ∂Measure.pi (fun _ => positiveStableMeasure (α / 2))) =
      Complex.exp (-stableRowGaussianArgument α σ N (fun j => angularPairing (A j) u) g) := by
  let p := α / 2
  let L := positiveStableMeasure p
  let b (j : ι) := stableRowMixtureWeight α σ N (g j)
  let v (j : ι) := angularPairing (A j) u
  let q (j : ι) := (b j : ℂ) * v j
  have hp : 0 < p := half_pos hα
  have hp₁ : p < 1 := by dsimp [p]; linarith
  let : IsProbabilityMeasure L := isProbabilityMeasure_positiveStableMeasure hp hp₁
  have hb (j : ι) : 0 ≤ b j := stableRowMixtureWeight_nonneg hα₂ hσ N (g j)
  have hq (j : ι) : 0 ≤ (q j).re := by
    change 0 ≤ ((b j : ℂ) * v j).re
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (hb j) (angularPairing_nonneg_re (hA j) hu hu')
  have hSum (l : ι → ℝ) :
      angularPairing (stableRowMixtureSum α σ N A g l) u = ∑ j, q j * (l j : ℂ) := by
    unfold stableRowMixtureSum
    rw [angularPairing_sum_left]
    apply Finset.sum_congr rfl
    intro j _
    change angularPairing (A j * ((b j * l j : ℝ) : ℂ)) u = q j * (l j : ℂ)
    rw [mul_comm (A j), angularPairing_real_mul_left, Complex.ofReal_mul]
    dsimp only [q, v]
    ring
  simp_rw [hSum, ← Finset.sum_neg_distrib, Complex.exp_sum]
  let f (j : ι) (l : ℝ) := Complex.exp (-(q j * (l : ℂ)))
  change (∫ l : ι → ℝ, ∏ j, f j (l j) ∂Measure.pi (fun _ => L)) = _
  rw [integral_fintype_prod_eq_prod f]
  have hLap (j : ι) : (∫ l, f j l ∂L) =
      Complex.exp (-(Real.Gamma (1 - p) : ℂ) * (q j) ^ (p : ℂ)) := by
    simpa only [f, L, neg_mul] using integral_cexp_neg_mul_positiveStableMeasure hp hp₁ (hq j)
  simp_rw [hLap]
  rw [← Complex.exp_sum]
  congr 1
  unfold stableRowGaussianArgument
  rw [← neg_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change -(Real.Gamma (1 - p) : ℂ) * ((b j : ℂ) * v j) ^ (p : ℂ) =
    -(((2 : ℝ) ^ p * σ ^ α / (N : ℝ) : ℝ) : ℂ) *
      (v j ^ (p : ℂ) * ((|g j| ^ α : ℝ) : ℂ))
  rw [cpow_nonneg_real_mul (hb j)]
  have hc : (Real.Gamma (1 - p) : ℂ) * ((b j ^ p : ℝ) : ℂ) =
      ((((2 : ℝ) ^ p * σ ^ α / (N : ℝ)) * |g j| ^ α : ℝ) : ℂ) := by
    exact_mod_cast gamma_mul_stableRowMixtureWeight_rpow hα hα₂ hσ hN (g j)
  rw [← mul_assoc, neg_mul, hc]
  push_cast
  ring

end LevyProbe
