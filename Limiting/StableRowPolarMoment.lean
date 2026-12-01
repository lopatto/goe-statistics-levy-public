module

public import Limiting.StableRowAbsoluteMoment
public import Limiting.PolarGammaKernel
import Mathlib.MeasureTheory.Integral.Prod

/-! Polar-coordinate absolute inverse moments for the conditional stable row. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Real

namespace LevyProbe

/-- The angular transform `r_{q,z}` on a supplied homogeneous Laplace exponent. -/
def angularAbsoluteMomentTransform (β q : ℝ) (z : ℂ) (f : ℂ → ℂ) : ℂ :=
  ((((2 : ℝ) ^ (1 - q / 2) / Real.Gamma (q / 2) ^ 2 : ℝ)) : ℂ) *
    ∫ θ in Ioo (0 : ℝ) (π / 2), ((sin (2 * θ) ^ (q / 2 - 1) : ℝ) : ℂ) *
      ∫ r in Ioi (0 : ℝ), ((r ^ (q - 1) : ℝ) : ℂ) *
        Complex.exp (-(r : ℂ) * angularPairing (-Complex.I * z) (Complex.exp (Complex.I * (θ : ℂ))) -
          ((r ^ β : ℝ) : ℂ) * f (Complex.exp (Complex.I * (θ : ℂ))))

theorem stableRowGaussianArgument_pair_scale {ι : Type*} [Fintype ι]
    (α σ : ℝ) (N : ℕ) (A : ι → ℂ) (g : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) (u : ℂ) :
    stableRowGaussianArgument α σ N (fun j => angularPairing (A j) ((r : ℂ) * u)) g =
      ((r ^ (α / 2) : ℝ) : ℂ) * stableRowGaussianArgument α σ N (fun j => angularPairing (A j) u) g := by
  unfold stableRowGaussianArgument
  simp_rw [angularPairing_real_mul_right, cpow_nonneg_real_mul hr, mul_assoc, ← Finset.mul_sum]
  ring

private theorem rowPairedExponential_polar {ι : Type*} [Fintype ι]
    (α σ : ℝ) (N : ℕ) (z : ℂ) (A : ι → ℂ) (g : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    let u := Complex.exp (Complex.I * (θ : ℂ))
    stableRowPairedExponential α σ N z A g ⟨r * cos θ, r * sin θ⟩ =
      Complex.exp (-(r : ℂ) * angularPairing (-Complex.I * z) u -
        ((r ^ (α / 2) : ℝ) : ℂ) * stableRowGaussianArgument α σ N (fun j => angularPairing (A j) u) g) := by
  let u := Complex.exp (Complex.I * (θ : ℂ))
  have hu : (⟨r * cos θ, r * sin θ⟩ : ℂ) = (r : ℂ) * u := by
    apply Complex.ext
    · simp [u, Complex.exp_re]
    · simp [u, Complex.exp_im]
  dsimp only
  rw [hu, stableRowPairedExponential, angularPairing_real_mul_right,
    stableRowGaussianArgument_pair_scale α σ N A g hr, ← neg_mul (r : ℂ) (angularPairing (-Complex.I * z) u)]

/-- `momentsi`: the conditional absolute inverse moment equals the exact polar transform
`r_{q,z}` averaged over the independent Gaussian marks. -/
theorem integral_abs_inversePower_scaledStableRow_eq_angularTransform {ι : Type*} [Fintype ι]
    {α σ : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) {μ : Measure ℝ}
    (hμ : IsStableLaw α σ μ) {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im)
    (A : ι → ℂ) (hA : ∀ j, 0 ≤ (A j).re) {q : ℝ} (hq : 0 < q) :
    (∫ x : ι → ℝ, ((‖stableRowDenominator z A x‖ ^ (-q) : ℝ) : ℂ)
      ∂Measure.pi (fun _ => scaledStableMarginal α N μ)) =
        ∫ g : ι → ℝ, angularAbsoluteMomentTransform (α / 2) q z
          (fun u => stableRowGaussianArgument α σ N (fun j => angularPairing (A j) u) g)
            ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let ξ := volume.restrict (Ioo (0 : ℝ) (π / 2))
  let s := q / 2
  let γ : ℂ := Real.Gamma s
  let c : ℂ := ((2 : ℝ) ^ (1 - s) : ℝ)
  let Z (g : ι → ℝ) (u : ℂ) := stableRowGaussianArgument α σ N (fun j => angularPairing (A j) u) g
  let K (g : ι → ℝ) (r θ : ℝ) : ℂ :=
    let u := Complex.exp (Complex.I * (θ : ℂ))
    Complex.exp (-(r : ℂ) * angularPairing (-Complex.I * z) u - ((r ^ (α / 2) : ℝ) : ℂ) * Z g u)
  let C (g : ι → ℝ) (v : ℝ × ℝ) := stableRowPairedExponential α σ N z A g ⟨v.1, v.2⟩
  let W (g : ι → ℝ) (v : ℝ × ℝ) := ((v.1 ^ (s - 1) * v.2 ^ (s - 1) : ℝ) : ℂ) * C g v
  let T (g : ι → ℝ) (v : ℝ × ℝ) :=
    ((v.1 ^ (q - 1) * sin (2 * v.2) ^ (s - 1) : ℝ) : ℂ) * K g v.1 v.2
  let J (g : ι → ℝ) : ℂ :=
    ∫ θ, ((sin (2 * θ) ^ (s - 1) : ℝ) : ℂ) * ∫ r, ((r ^ (q - 1) : ℝ) : ℂ) * K g r θ ∂ν ∂ξ
  have hPolar (g : ι → ℝ) : (∫ v, W g v ∂ν.prod ν) = c * J g := by
    have hEqPolar (v : ℝ × ℝ) (hv : 0 ≤ v.1) :
        C g (v.1 * cos v.2, v.1 * sin v.2) = K g v.1 v.2 :=
      rowPairedExponential_polar α σ N z A g hv v.2
    have hI : Integrable (T g) (ν.prod ξ) := by
      have h := integrableOn_pairGammaWeight_polar q (C g)
        (integrableOn_pairedExponential_weight hα hα₂ hσ N hz hA g hq)
      change Integrable _ ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (π / 2))) at h
      rw [← Measure.prod_restrict] at h
      refine h.congr ?_
      have hAE : ∀ᵐ v : ℝ × ℝ ∂ν.prod ξ, 0 < v.1 :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).mpr
          ((ae_restrict_mem measurableSet_Ioi).mono fun a ha => ae_of_all _ fun _ => ha)
      filter_upwards [hAE] with v hv
      rw [hEqPolar v hv.le]
    calc
      (∫ v, W g v ∂ν.prod ν) = ∫ v in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), W g v := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      _ = c * ∫ v, T g v ∂ν.prod ξ := by
        unfold W
        rw [integral_pairGammaWeight_eq_polar q (C g)]
        congr 1
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        have hAE : ∀ᵐ v : ℝ × ℝ ∂ν.prod ξ, 0 < v.1 :=
          (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).mpr
            ((ae_restrict_mem measurableSet_Ioi).mono fun a ha => ae_of_all _ fun _ => ha)
        apply integral_congr_ae
        filter_upwards [hAE] with v hv
        rw [hEqPolar v hv.le]
      _ = c * J g := by
        rw [integral_prod_symm (T g) hI]
        congr 1
        unfold J
        apply integral_congr_ae (ae_of_all _ fun θ => ?_)
        rw [← integral_const_mul]
        apply integral_congr_ae (ae_of_all _ fun r => ?_)
        dsimp [T]
        push_cast
        ring
  rw [integral_abs_inversePower_scaledStableRow hα hα₂ hσ hμ hN hz A hA hq]
  change (γ ^ 2)⁻¹ * (∫ g, ∫ v, W g v ∂ν.prod ν ∂Measure.pi (fun _ : ι => gaussianReal 0 1)) = _
  simp_rw [hPolar, integral_const_mul]
  have hT (g : ι → ℝ) : angularAbsoluteMomentTransform (α / 2) q z (Z g) = c / γ ^ 2 * J g := by
    unfold angularAbsoluteMomentTransform
    rw [Complex.ofReal_div, Complex.ofReal_pow]
  change _ = ∫ g, angularAbsoluteMomentTransform (α / 2) q z (Z g) ∂Measure.pi (fun _ : ι => gaussianReal 0 1)
  simp_rw [hT, integral_const_mul]
  ring

end LevyProbe
