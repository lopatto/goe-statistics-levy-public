module

public import Limiting.AngularStablePolar
public import Limiting.StableRowCoupling
public import Limiting.StableRowPolarMoment
import Mathlib.MeasureTheory.Integral.Prod

/-! The frozen-row angular inverse identity for the admissible resolvent coefficients. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

private theorem exists_coneRatio_of_finite {ι : Type*} [Fintype ι] {h : ℂ} (hh : 0 < h.re)
    {A : ι → ℂ} (hA : ∀ j, A j = 0 ∨ 0 < (A j).re) :
    ∃ K : ℝ, 0 ≤ K ∧ ‖h‖ ≤ K * h.re ∧ ∀ j, ‖A j‖ ≤ K * (A j).re := by
  classical
  let b (j : ι) := ‖A j‖ / (A j).re
  let c := ‖h‖ / h.re
  let K := c + ∑ j, b j
  have hb (j : ι) : 0 ≤ b j := div_nonneg (norm_nonneg _) (by rcases hA j with h₀ | h₁; simp [h₀]; exact h₁.le)
  have hc : 0 ≤ c := div_nonneg (norm_nonneg _) hh.le
  have hcs : 0 ≤ ∑ j, b j := Finset.sum_nonneg (fun j _ => hb j)
  refine ⟨K, add_nonneg hc hcs, (div_le_iff₀ hh).mp (le_add_of_nonneg_right hcs), ?_⟩
  intro j
  rcases hA j with hz | hj
  · simp [hz]
  · apply (div_le_iff₀ hj).mp
    change b j ≤ c + ∑ k, b k
    exact (Finset.single_le_sum (fun k _ => hb k) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left hc)

private theorem norm_add_nonneg_sum_le_mul_re {ι : Type*} [Fintype ι]
    {K : ℝ} {h : ℂ} {A : ι → ℂ} (hH : ‖h‖ ≤ K * h.re)
    (hA : ∀ j, ‖A j‖ ≤ K * (A j).re) (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j) :
    ‖h + ∑ j, A j * (b j : ℂ)‖ ≤ K * (h + ∑ j, A j * (b j : ℂ)).re := by
  have hRe : (h + ∑ j, A j * (b j : ℂ)).re = h.re + ∑ j, (A j).re * b j := by
    rw [Complex.add_re]
    change _ + Complex.reCLM (∑ j, A j * (b j : ℂ)) = _
    rw [map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [Complex.mul_re]
  calc
    _ ≤ ‖h‖ + ‖∑ j, A j * (b j : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖h‖ + ∑ j, ‖A j * (b j : ℂ)‖ := add_le_add_right (norm_sum_le _ _) _
    _ ≤ K * h.re + ∑ j, (K * (A j).re) * b j := by
      refine add_le_add hH (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_of_nonneg (hb j)]
      exact mul_le_mul_of_nonneg_right (hA j) (hb j)
    _ = _ := by rw [hRe, mul_add, Finset.mul_sum]; simp_rw [mul_assoc]

private theorem norm_inverseAngle_cpow_le {p η : ℝ} (hp : 0 ≤ p) (hη : 0 < η)
    {w u : ℂ} (hw : η ≤ w.re) (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) :
    ‖angularPairing w⁻¹ u ^ (p : ℂ)‖ ≤ (η⁻¹ * (u.re + u.im)) ^ p := by
  have hn : η ≤ ‖w‖ := hw.trans (Complex.re_le_norm w)
  rw [Complex.norm_cpow_real]
  apply Real.rpow_le_rpow (norm_nonneg _) _ hp
  refine (angularPairing_norm_le hu hu').trans ?_
  rw [norm_inv]
  exact mul_le_mul_of_nonneg_right (inv_le_inv₀ (hη.trans_le hn) hη |>.mpr hn) (add_nonneg hu hu')

/-- For each frozen Gaussian vector, the angular transform is an expectation over
the independent positive stable marks from the exact square mixture. -/
theorem integral_inverseAngle_frozenStableMixture_eq_angularUpsilonTransform {ι : Type*} [Fintype ι]
    {α σ : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ)
    {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) (A : ι → ℂ)
    (hA : ∀ j, A j = 0 ∨ 0 < (A j).re) (g : ι → ℝ) {u : ℂ}
    (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) (hu₀ : 0 < u.re + u.im) :
    (Real.Gamma (1 - α / 2) : ℂ) *
      (∫ l : ι → ℝ, angularPairing
        (stableRowDenominator z A (stableRowMixtureSample α σ N (l, g)))⁻¹ u ^ ((α / 2 : ℝ) : ℂ)
        ∂Measure.pi (fun _ => positiveStableMeasure (α / 2))) =
      angularUpsilonTransform (α / 2) z
        (fun v => stableRowGaussianArgument α σ N (fun j => angularPairing (A j) v) g) u := by
  let p := α / 2
  let h := -Complex.I * z
  let L := Measure.pi (fun _ : ι => positiveStableMeasure p)
  let Z (g : ι → ℝ) (v : ℂ) := stableRowGaussianArgument α σ N (fun j => angularPairing (A j) v) g
  let H (x : ι → ℝ) := angularPairing (stableRowDenominator z A x)⁻¹ u ^ (p : ℂ)
  let P := stableRowMixtureSample (ι := ι) α σ N
  have hp : 0 < p := half_pos hα
  have hp₁ : p < 1 := by dsimp [p]; linarith
  let : IsProbabilityMeasure (positiveStableMeasure p) := isProbabilityMeasure_positiveStableMeasure hp hp₁
  let : IsProbabilityMeasure L := inferInstance
  have hARe (j : ι) : 0 ≤ (A j).re := by
    rcases hA j with h₀ | h₁
    · simp [h₀]
    · exact h₁.le
  change (Real.Gamma (1 - p) : ℂ) * (∫ l, H (P (l, g)) ∂L) = angularUpsilonTransform p z (Z g) u
  have hh : h.re = z.im := by simp [h, neg_mul]
  obtain ⟨K, K₀, hK, hKA⟩ := exists_coneRatio_of_finite (hh ▸ hz) hA
  let D := stableRowMixtureSum α σ N A g
  have hD : Measurable D := measurable_stableRowMixtureSum α σ N A g
  have hL := ae_nonneg_positiveStablePi (ι := ι) hp hp₁
  have hDen : ∀ᵐ l ∂L, stableRowDenominator z A (P (l, g)) = h + D l :=
    hL.mono fun l hl => stableRowDenominator_stableRowMixtureSample hα₂ hσ N z A l g hl
  have hRe : ∀ᵐ l ∂L, z.im ≤ (h + D l).re :=
    hDen.mono fun l hl => hl ▸ im_le_stableRowDenominator_re z hARe (P (l, g))
  have hRatio : ∀ᵐ l ∂L, ‖h + D l‖ ≤ K * (h + D l).re := by
    filter_upwards [hL] with l hl
    exact norm_add_nonneg_sum_le_mul_re hK hKA _ (fun j => mul_nonneg
      (stableRowMixtureWeight_nonneg hα₂ hσ N (g j)) (hl j))
  have hInv : Integrable (fun l => (h + D l).re ^ (-p)) L := by
    have hMeas : Measurable (fun l => (h + D l).re ^ (-p)) := by fun_prop
    refine (integrable_const (z.im ^ (-p))).mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [hRe] with l hl
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hz.le.trans hl) _)]
    exact Real.rpow_le_rpow_of_nonpos hz hl (neg_nonpos.mpr hp.le)
  have hHom (a : ℝ) (ha : 0 < a) (v : ℂ) :
      Z g ((a : ℂ) * v) = ((a ^ p : ℝ) : ℂ) * Z g v :=
    stableRowGaussianArgument_pair_scale α σ N A g ha.le v
  have hLap (v : ℂ) (hv : 0 < v.re) (hv' : 0 < v.im) :
      (∫ l, Complex.exp (-(angularPairing (D l) v)) ∂L) = Complex.exp (-Z g v) :=
    integral_cexp_neg_angularPairing_stableRowMixtureSum hα hα₂ hσ hN A hARe g hv.le hv'.le
  rw [angularUpsilonTransform_eq_integral_inverseAngle hD hp hp₁ K₀ z
    (fun a ha v _ _ => hHom a ha v) hLap hu hu' hu₀ (hRe.mono fun _ hl => hz.trans_le hl) hRatio hInv]
  congr 1
  apply integral_congr_ae
  filter_upwards [hDen] with l hlg
  simp only [H, hlg, h]

/-- The angular part of the frozen-row identity on the diagonal-resolvent domain.
All retained coefficients have strictly positive real part; zero coefficients allow padding. -/
theorem integral_inverseAngle_scaledStableRow_eq_angularUpsilonTransform {ι : Type*} [Fintype ι]
    {α σ : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) {μ : Measure ℝ}
    (hμ : IsStableLaw α σ μ) {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im)
    (A : ι → ℂ) (hA : ∀ j, A j = 0 ∨ 0 < (A j).re) {u : ℂ}
    (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) (hu₀ : 0 < u.re + u.im) :
    (Real.Gamma (1 - α / 2) : ℂ) *
      (∫ x : ι → ℝ, angularPairing (stableRowDenominator z A x)⁻¹ u ^ ((α / 2 : ℝ) : ℂ)
        ∂Measure.pi (fun _ => scaledStableMarginal α N μ)) =
      ∫ g : ι → ℝ, angularUpsilonTransform (α / 2) z
        (fun v => stableRowGaussianArgument α σ N (fun j => angularPairing (A j) v) g) u
          ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  let p := α / 2
  let L := Measure.pi (fun _ : ι => positiveStableMeasure p)
  let G := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let R := Measure.pi (fun _ : ι => scaledStableMarginal α N μ)
  let Z (g : ι → ℝ) (v : ℂ) := stableRowGaussianArgument α σ N (fun j => angularPairing (A j) v) g
  let H (x : ι → ℝ) := angularPairing (stableRowDenominator z A x)⁻¹ u ^ (p : ℂ)
  let P := stableRowMixtureSample (ι := ι) α σ N
  have hp : 0 < p := half_pos hα
  have hp₁ : p < 1 := by dsimp [p]; linarith
  let : IsProbabilityMeasure (positiveStableMeasure p) := isProbabilityMeasure_positiveStableMeasure hp hp₁
  let : IsProbabilityMeasure L := inferInstance
  let : IsProbabilityMeasure G := inferInstance
  have hARe (j : ι) : 0 ≤ (A j).re := by
    rcases hA j with h₀ | h₁
    · simp [h₀]
    · exact h₁.le
  have hH : Measurable H := by unfold H stableRowDenominator angularPairing; fun_prop
  have hP : MeasurePreserving P (L.prod G) R := measurePreserving_stableRowMixtureSample hα hα₂ hσ hμ N
  have hHP : Integrable (H ∘ P) (L.prod G) := by
    refine (integrable_const ((z.im⁻¹ * (u.re + u.im)) ^ p)).mono'
      (hH.comp hP.measurable).aestronglyMeasurable ?_
    exact ae_of_all _ fun x =>
      norm_inverseAngle_cpow_le hp.le hz (im_le_stableRowDenominator_re z hARe (P x)) hu hu'
  have hMixture (g : ι → ℝ) :
      (Real.Gamma (1 - p) : ℂ) * (∫ l, H (P (l, g)) ∂L) = angularUpsilonTransform p z (Z g) u :=
    integral_inverseAngle_frozenStableMixture_eq_angularUpsilonTransform hα hα₂ hσ hN hz A hA g hu hu' hu₀
  change (Real.Gamma (1 - p) : ℂ) * (∫ x, H x ∂R) = ∫ g, angularUpsilonTransform p z (Z g) u ∂G
  rw [← hP.map_eq, integral_map hP.measurable.aemeasurable hH.aestronglyMeasurable]
  change _ * (∫ x, (H ∘ P) x ∂L.prod G) = _
  rw [integral_prod_symm _ hHP, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hMixture)

end LevyProbe
