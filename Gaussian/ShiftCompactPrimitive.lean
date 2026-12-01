module

public import Gaussian.ShiftMesoscopicProfile
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Compactifying the primitive away from the spectra in the shift statistic. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Interval Topology

namespace LevyProbe

/-- A distant spectral cutoff for the antiderivative in LSY v4 (7.13). -/
def compactCutoffShiftPrimitive (θ χ p : ℝ → ℝ) : ℝ → ℝ := θ * cutoffShiftPrimitive χ p

/-- The primitive has absolute value at most the total mass of the profile. -/
theorem abs_cutoffShiftPrimitive_le_integral_profile {χ p : ℝ → ℝ} (hχ : Measurable χ)
    (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hp : Integrable p) (hp₀ : ∀ x, 0 ≤ p x)
    (x : ℝ) : |cutoffShiftPrimitive χ p x| ≤ ∫ y, p y := by
  let q (y : ℝ) := χ y*p y
  have hq : Integrable q := integrable_mul_cutoffShiftProfile hχ hp hχRange
  change |∫ y in 0..x, q y| ≤ _
  calc
    _ ≤ ∫ y in uIoc 0 x, |q y| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := q) (a := 0) (b := x) (μ := volume))
    _ ≤ ∫ y in uIoc 0 x, p y := by
      refine setIntegral_mono_on hq.abs.integrableOn hp.integrableOn measurableSet_uIoc fun y _ => ?_
      change |χ y*p y| ≤ p y
      rw [abs_mul, abs_of_nonneg (hχRange y).1, abs_of_nonneg (hp₀ y)]
      exact mul_le_of_le_one_left (hp₀ y) (hχRange y).2
    _ ≤ _ := setIntegral_le_integral hp (ae_of_all _ hp₀)

/-- Multiplying by the distant cutoff leaves every spectral summand exactly
unchanged wherever that cutoff is one. -/
theorem sum_compactCutoffShiftPrimitive_sub_eq_of_one {ι : Type*} (sites : Finset ι)
    (θ χ p : ℝ → ℝ) (x y : ι → ℝ)
    (hx : ∀ i ∈ sites, θ (x i) = 1) (hy : ∀ i ∈ sites, θ (y i) = 1) :
    (∑ i ∈ sites, (compactCutoffShiftPrimitive θ χ p (x i)-compactCutoffShiftPrimitive θ χ p (y i))) =
      ∑ i ∈ sites, (cutoffShiftPrimitive χ p (x i)-cutoffShiftPrimitive χ p (y i)) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [compactCutoffShiftPrimitive, hx i hi, hy i hi]

theorem hasCompactSupport_compactCutoffShiftPrimitive {θ : ℝ → ℝ}
    (hθ : HasCompactSupport θ) (χ p : ℝ → ℝ) : HasCompactSupport (compactCutoffShiftPrimitive θ χ p) :=
  hθ.mul_right

theorem tsupport_compactCutoffShiftPrimitive_subset (θ χ p : ℝ → ℝ) :
    tsupport (compactCutoffShiftPrimitive θ χ p) ⊆ tsupport θ :=
  tsupport_mul_subset_left

theorem contDiff_compactCutoffShiftPrimitive {θ χ p : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hχ : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (compactCutoffShiftPrimitive θ χ p) := by
  apply hθ.mul
  rw [contDiff_infty_iff_deriv]
  have hG (x : ℝ) := hasDerivAt_cutoffShiftPrimitive hχ.continuous hp.continuous x
  refine ⟨fun x => (hG x).differentiableAt, ?_⟩
  rw [show deriv (cutoffShiftPrimitive χ p) = χ*p from funext fun x => (hG x).deriv]
  exact hχ.mul hp

theorem deriv_compactCutoffShiftPrimitive {θ χ p : ℝ → ℝ} (hθ : Differentiable ℝ θ)
    (hχ : Continuous χ) (hp : Continuous p) (x : ℝ) :
    deriv (compactCutoffShiftPrimitive θ χ p) x =
      deriv θ x*cutoffShiftPrimitive χ p x+θ x*(χ x*p x) :=
  (((hθ x).hasDerivAt).mul (hasDerivAt_cutoffShiftPrimitive hχ hp x)).deriv

theorem deriv_deriv_compactCutoffShiftPrimitive {θ χ p : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hχ : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ p) (x : ℝ) :
    deriv (deriv (compactCutoffShiftPrimitive θ χ p)) x =
      deriv (deriv θ) x*cutoffShiftPrimitive χ p x+
        2*deriv θ x*(χ x*p x)+θ x*(deriv χ x*p x+χ x*deriv p x) := by
  have hθD := contDiff_infty_iff_deriv.mp hθ
  have hχD := contDiff_infty_iff_deriv.mp hχ
  have hpD := contDiff_infty_iff_deriv.mp hp
  rw [funext (deriv_compactCutoffShiftPrimitive hθD.1 hχ.continuous hp.continuous)]
  have hFirst := ((((contDiff_infty_iff_deriv.mp hθD.2).1 x).hasDerivAt).mul
    (hasDerivAt_cutoffShiftPrimitive hχ.continuous hp.continuous x))
  have hSecond := ((hθD.1 x).hasDerivAt).mul (((hχD.1 x).hasDerivAt).mul (hpD.1 x).hasDerivAt)
  have hD := (hFirst.add hSecond).deriv
  change deriv (fun y => deriv θ y*cutoffShiftPrimitive χ p y+θ y*(χ y*p y)) x = _ at hD
  rw [hD]
  simp only [Pi.mul_apply]
  ring

/-- A neighborhood where the outer cutoff is one and the inner cutoff
vanishes makes both displayed derivatives zero. -/
theorem derivs_compactCutoffShiftPrimitive_eq_zero {θ χ p : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hχ : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ p) {x : ℝ}
    (hOuter : θ =ᶠ[𝓝 x] fun _ => 1) (hInner : χ =ᶠ[𝓝 x] fun _ => 0) :
    deriv (compactCutoffShiftPrimitive θ χ p) x = 0 ∧
      deriv (deriv (compactCutoffShiftPrimitive θ χ p)) x = 0 := by
  have hθ₁ : deriv θ x = 0 := hOuter.deriv_eq.trans (deriv_const x (1 : ℝ))
  have hθ₂ : deriv (deriv θ) x = 0 := hOuter.deriv.deriv_eq.trans (by simp)
  have hχ₀ : χ x = 0 := hInner.eq_of_nhds
  have hχ₁ : deriv χ x = 0 := hInner.deriv_eq.trans (deriv_const x (0 : ℝ))
  rw [deriv_compactCutoffShiftPrimitive (contDiff_infty_iff_deriv.mp hθ).1 hχ.continuous hp.continuous,
    deriv_deriv_compactCutoffShiftPrimitive hθ hχ hp, hθ₁, hθ₂, hχ₀, hχ₁]
  simp

end LevyProbe
