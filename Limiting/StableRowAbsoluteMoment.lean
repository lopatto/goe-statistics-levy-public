module

public import Limiting.AbsoluteMomentTransform
public import Limiting.StableRowInverseMoment
import Mathlib.MeasureTheory.Integral.Prod

/-! Absolute inverse moments for frozen stable rows in Cartesian angular coordinates. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- The paired Laplace integrand after the stable row has been integrated out. -/
def stableRowPairedExponential {ι : Type*} [Fintype ι] (α σ : ℝ) (N : ℕ)
    (z : ℂ) (A : ι → ℂ) (g : ι → ℝ) (u : ℂ) : ℂ :=
  Complex.exp (-angularPairing (-Complex.I * z) u -
    stableRowGaussianArgument α σ N (fun j => angularPairing (A j) u) g)

private theorem norm_pairedExponential_weight_le {ι : Type*} [Fintype ι] {α σ : ℝ}
    (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) (N : ℕ) (z : ℂ) {A : ι → ℂ}
    (hA : ∀ j, 0 ≤ (A j).re) (g : ι → ℝ) (s : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ‖((x ^ (s - 1) * y ^ (s - 1) : ℝ) : ℂ) * stableRowPairedExponential α σ N z A g ⟨x, y⟩‖ ≤
      (x ^ (s - 1) * Real.exp (-(z.im * x))) * (y ^ (s - 1) * Real.exp (-(z.im * y))) := by
  let u : ℂ := ⟨x, y⟩
  let M := stableRowGaussianArgument α σ N (fun j => angularPairing (A j) u) g
  have hM : 0 ≤ M.re := re_nonneg_stableRowGaussianArgument hα hα₂ hσ N
    (fun j => angularPairing_nonneg_re (hA j) hx.le hy.le) g
  have hDamp : (angularPairing (-Complex.I * z) u).re = z.im * (x + y) := by
    rw [angularPairing_re, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  have hn₁ := Real.rpow_nonneg hx.le (s - 1)
  have hn₂ := Real.rpow_nonneg hy.le (s - 1)
  change ‖((x ^ (s - 1) * y ^ (s - 1) : ℝ) : ℂ) *
    Complex.exp (-angularPairing (-Complex.I * z) u - M)‖ ≤ _
  rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg hn₁ hn₂), Complex.norm_exp,
    Complex.sub_re, Complex.neg_re, hDamp]
  have hExp : Real.exp (-(z.im * (x + y)) - M.re) ≤
      Real.exp (-(z.im * x)) * Real.exp (-(z.im * y)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [mul_add z.im x y]
  have hProd := mul_le_mul_of_nonneg_left hExp (mul_nonneg hn₁ hn₂)
  simpa only [mul_mul_mul_comm] using hProd

private theorem integrable_prod_gammaDamping {s η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    let ν := volume.restrict (Ioi (0 : ℝ))
    Integrable (fun v : ℝ × ℝ => (v.1 ^ (s - 1) * Real.exp (-(η * v.1))) *
      (v.2 ^ (s - 1) * Real.exp (-(η * v.2)))) (ν.prod ν) := by
  dsimp only
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1)
    (by linarith) zero_lt_one hη
  have hb : IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-(η * t))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using h
  exact hb.mul_prod hb

/-- The Cartesian paired exponential is integrable against its Gamma weights at positive height. -/
theorem integrableOn_pairedExponential_weight {ι : Type*} [Fintype ι] {α σ q : ℝ}
    (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) (N : ℕ) {z : ℂ} (hz : 0 < z.im)
    {A : ι → ℂ} (hA : ∀ j, 0 ≤ (A j).re) (g : ι → ℝ) (hq : 0 < q) :
    IntegrableOn (fun v : ℝ × ℝ => ((v.1 ^ (q / 2 - 1) * v.2 ^ (q / 2 - 1) : ℝ) : ℂ) *
      stableRowPairedExponential α σ N z A g ⟨v.1, v.2⟩) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  change Integrable _ ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
  rw [← Measure.prod_restrict]
  have hMeas : Measurable (fun v : ℝ × ℝ => ((v.1 ^ (q / 2 - 1) * v.2 ^ (q / 2 - 1) : ℝ) : ℂ) *
      stableRowPairedExponential α σ N z A g ⟨v.1, v.2⟩) := by
    unfold stableRowPairedExponential stableRowGaussianArgument angularPairing
    fun_prop
  refine (integrable_prod_gammaDamping (half_pos hq) hz).mono' hMeas.aestronglyMeasurable ?_
  have hAE : ∀ᵐ v : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0)),
      0 < v.1 ∧ 0 < v.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
      ((ae_restrict_mem measurableSet_Ioi).mono fun a ha =>
        (ae_restrict_mem measurableSet_Ioi).mono fun b hb => ⟨ha, hb⟩)
  filter_upwards [hAE] with v hv
  exact norm_pairedExponential_weight_le hα hα₂ hσ N z hA g (q / 2) hv.1 hv.2

/-- The frozen row identity with the spectral shift included. -/
theorem integral_cexp_neg_angularPairing_scaledStableRow {ι : Type*} [Fintype ι]
    {α σ : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) {μ : Measure ℝ}
    (hμ : IsStableLaw α σ μ) {N : ℕ} (hN : 0 < N) (z : ℂ)
    (A : ι → ℂ) (hA : ∀ j, 0 ≤ (A j).re) {u : ℂ} (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) :
    (∫ x : ι → ℝ, Complex.exp (-(angularPairing (stableRowDenominator z A x) u))
      ∂Measure.pi (fun _ => scaledStableMarginal α N μ)) =
      ∫ g : ι → ℝ, stableRowPairedExponential α σ N z A g u
        ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  have hSplit (x : ι → ℝ) : angularPairing (stableRowDenominator z A x) u =
      angularPairing (-Complex.I * z) u + ∑ j, angularPairing (A j) u * ((x j ^ 2 : ℝ) : ℂ) := by
    unfold stableRowDenominator
    rw [angularPairing_add_left, angularPairing_sum_left]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (A j), angularPairing_real_mul_left, mul_comm]
  simp_rw [hSplit, neg_add, Complex.exp_add, integral_const_mul]
  have h := integral_cexp_neg_scaledStableRow_paired hα hα₂ hσ hμ hN (t := 1) zero_le_one A hA hu hu'
  simp only [Complex.ofReal_one, neg_one_mul, Real.one_rpow] at h
  rw [h]
  simp_rw [stableRowPairedExponential, sub_eq_add_neg, Complex.exp_add, integral_const_mul]

/-- `momentsi`: the exact absolute inverse moment after conditioning on Gaussian marks.
This is the Cartesian representation underlying `r_{p,z}`. -/
theorem integral_abs_inversePower_scaledStableRow {ι : Type*} [Fintype ι]
    {α σ : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) {μ : Measure ℝ}
    (hμ : IsStableLaw α σ μ) {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im)
    (A : ι → ℂ) (hA : ∀ j, 0 ≤ (A j).re) {q : ℝ} (hq : 0 < q) :
    let ν := volume.restrict (Ioi (0 : ℝ))
    (∫ x : ι → ℝ, ((‖stableRowDenominator z A x‖ ^ (-q) : ℝ) : ℂ)
      ∂Measure.pi (fun _ => scaledStableMarginal α N μ)) =
        ((Real.Gamma (q / 2) : ℂ) ^ 2)⁻¹ * ∫ g : ι → ℝ,
          (∫ v : ℝ × ℝ, ((v.1 ^ (q / 2 - 1) * v.2 ^ (q / 2 - 1) : ℝ) : ℂ) *
            stableRowPairedExponential α σ N z A g ⟨v.1, v.2⟩ ∂ν.prod ν)
              ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  dsimp only
  let ν := volume.restrict (Ioi (0 : ℝ))
  let P := Measure.pi (fun _ : ι => scaledStableMarginal α N μ)
  let G := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let D := stableRowDenominator z A
  let s := q / 2
  let W (v : ℝ × ℝ) := ((v.1 ^ (s - 1) * v.2 ^ (s - 1) : ℝ) : ℂ)
  let F (g : ι → ℝ) (v : ℝ × ℝ) := W v * stableRowPairedExponential α σ N z A g ⟨v.1, v.2⟩
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure (scaledStableMarginal α N μ) := isProbabilityMeasure_scaledStableMarginal α N μ
  let : IsProbabilityMeasure P := inferInstance
  let : IsProbabilityMeasure G := inferInstance
  have hAE : ∀ᵐ v : ℝ × ℝ ∂ν.prod ν, 0 < v.1 ∧ 0 < v.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
      ((ae_restrict_mem measurableSet_Ioi).mono fun a ha =>
        (ae_restrict_mem measurableSet_Ioi).mono fun b hb => ⟨ha, hb⟩)
  rw [integral_abs_inversePower_eq_gammaPairLaplace (measurable_stableRowDenominator z A) hz hq
    (ae_of_all _ (im_le_stableRowDenominator_re z hA))]
  let B (t : ℝ) := t ^ (s - 1) * Real.exp (-(z.im * t))
  have hBProd : Integrable (fun v : ℝ × ℝ => B v.1 * B v.2) (ν.prod ν) :=
    integrable_prod_gammaDamping (half_pos hq) hz
  have hFMeas : Measurable (uncurry F) := by
    unfold uncurry F W stableRowPairedExponential stableRowGaussianArgument angularPairing
    fun_prop
  have hF : Integrable (uncurry F) (G.prod (ν.prod ν)) := by
    refine (hBProd.comp_snd G).mono' hFMeas.aestronglyMeasurable ?_
    have hMeasSet : MeasurableSet {v : (ι → ℝ) × (ℝ × ℝ) | 0 < v.2.1 ∧ 0 < v.2.2} :=
      (measurableSet_Ioi.prod measurableSet_Ioi).preimage measurable_snd
    filter_upwards [(Measure.ae_prod_iff_ae_ae hMeasSet).mpr (ae_of_all _ fun _ => hAE)] with v hv
    exact norm_pairedExponential_weight_le hα hα₂ hσ N z hA v.1 s hv.1 hv.2
  congr 1
  calc
    _ = ∫ v, ∫ g, F g v ∂G ∂ν.prod ν := by
      apply integral_congr_ae
      filter_upwards [hAE] with v hv
      change W v * (∫ x, Complex.exp (-(angularPairing (D x) ⟨v.1, v.2⟩)) ∂P) = ∫ g, F g v ∂G
      rw [integral_cexp_neg_angularPairing_scaledStableRow hα hα₂ hσ hμ hN z A hA hv.1.le hv.2.le]
      change W v * (∫ g, stableRowPairedExponential α σ N z A g ⟨v.1, v.2⟩ ∂G) =
        ∫ g, W v * stableRowPairedExponential α σ N z A g ⟨v.1, v.2⟩ ∂G
      rw [integral_const_mul]
    _ = ∫ g, ∫ v, F g v ∂ν.prod ν ∂G := (integral_integral_swap hF).symm
    _ = _ := rfl

end LevyProbe
