module

public import Limiting.AngularWeightedProfile
public import Limiting.StableRowLaplace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi

/-! The Gaussian-marked frozen profile and its exact Bochner mean. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- One normalized Gaussian absolute-power weight. -/
def normalizedGaussianPowerWeight (α : ℝ) (x : ℝ) : ℝ :=
  |x| ^ α / (∫ t : ℝ, |t| ^ α ∂gaussianReal 0 1)

private theorem gaussianPowerMean_pos {α : ℝ} (hα : 0 < α) :
    0 < ∫ t : ℝ, |t| ^ α ∂gaussianReal 0 1 := by
  rw [integral_abs_rpow_standardGaussian_eq hα]
  exact div_pos (Real.Gamma_pos_of_pos hα)
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (half_pos hα)))

private theorem integrable_normalizedGaussianPowerWeight {α : ℝ} (hα : 0 < α) :
    Integrable (normalizedGaussianPowerWeight α) (gaussianReal 0 1) := by
  let a : ℝ≥0 := ⟨α, hα.le⟩
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) a).integrable_norm_rpow'
  have hA : ((a : ℝ≥0∞).toReal) = α := rfl
  have hI : Integrable (fun x : ℝ => |x| ^ α) (gaussianReal 0 1) := by
    simpa only [hA, id_eq, Real.norm_eq_abs] using h
  exact hI.div_const _

private theorem integral_normalizedGaussianPowerWeight {α : ℝ} (hα : 0 < α) :
    (∫ x : ℝ, normalizedGaussianPowerWeight α x ∂gaussianReal 0 1) = 1 := by
  unfold normalizedGaussianPowerWeight
  rw [integral_div, div_self (gaussianPowerMean_pos hα).ne']

private theorem measurable_normalizedGaussianPowerWeight (α : ℝ) :
    Measurable (normalizedGaussianPowerWeight α) := by
  unfold normalizedGaussianPowerWeight
  fun_prop

/-- Frozen Gaussian marks times the exact weighted angular power coefficients. -/
def normalizedGaussianAngularProfilePair {ι : Type*} [Fintype ι] {α r : ℝ}
    (hα : 0 < α) (hP : α / 2 < 1) (hr : 0 < r) (hs : 0 < r + α / 2 - 1)
    (N : ℕ) (A : ι → AngularHalfPlane) (g : ι → ℝ) : AngularProfilePair :=
  ((Real.Gamma (1 - α / 2) / (N : ℝ) : ℝ) : ℂ) •
    ∑ j, (normalizedGaussianPowerWeight α (g j) : ℂ) • angularWeightedProfilePair (half_pos hα) hP hr hs (A j)

theorem integrable_normalizedGaussianAngularProfilePair {ι : Type*} [Fintype ι]
    {α r : ℝ} (hα : 0 < α) (hP : α / 2 < 1) (hr : 0 < r) (hs : 0 < r + α / 2 - 1)
    (N : ℕ) (A : ι → AngularHalfPlane) :
    Integrable (normalizedGaussianAngularProfilePair hα hP hr hs N A)
      (Measure.pi (fun _ => gaussianReal 0 1)) := by
  let w (g : ι → ℝ) (j : ι) := normalizedGaussianPowerWeight α (g j)
  let C (j : ι) := angularWeightedProfilePair (half_pos hα) hP hr hs (A j)
  let G := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let c : ℂ := ((Real.Gamma (1 - α / 2) / (N : ℝ) : ℝ) : ℂ)
  have hI : Integrable (fun g : ι → ℝ => ∑ j, (w g j : ℂ) • C j) G := by
    refine integrable_finsetSum (μ := G) (f := fun j g => (w g j : ℂ) • C j) Finset.univ ?_
    intro j _
    have h := (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) j).integrable_comp_of_integrable
      (integrable_normalizedGaussianPowerWeight hα)
    exact h.ofReal.smul_const (𝕜 := ℂ) (C j)
  change Integrable (c • fun g : ι → ℝ => ∑ j, (w g j : ℂ) • C j) G
  exact hI.smul c

/-- The frozen Gaussian-profile average replaces each mark by its mean one in both components. -/
theorem integral_normalizedGaussianAngularProfilePair {ι : Type*} [Fintype ι]
    {α r : ℝ} (hα : 0 < α) (hP : α / 2 < 1) (hr : 0 < r) (hs : 0 < r + α / 2 - 1)
    (N : ℕ) (A : ι → AngularHalfPlane) :
    (∫ g : ι → ℝ, normalizedGaussianAngularProfilePair hα hP hr hs N A g
      ∂Measure.pi (fun _ => gaussianReal 0 1)) =
      ((Real.Gamma (1 - α / 2) / (N : ℝ) : ℝ) : ℂ) •
        ∑ j, angularWeightedProfilePair (half_pos hα) hP hr hs (A j) := by
  let G := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let w := normalizedGaussianPowerWeight α
  let C (j : ι) := angularWeightedProfilePair (half_pos hα) hP hr hs (A j)
  have hI (j : ι) : Integrable (fun g : ι → ℝ => w (g j)) G :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) j).integrable_comp_of_integrable
      (integrable_normalizedGaussianPowerWeight hα)
  have hW (j : ι) : (∫ g : ι → ℝ, w (g j) ∂G) = 1 := by
    have hE := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) j
    have h := integral_map (μ := G) hE.measurable.aemeasurable
      (measurable_normalizedGaussianPowerWeight α).aestronglyMeasurable
    rw [hE.map_eq] at h
    rw [← h, integral_normalizedGaussianPowerWeight hα]
  change (∫ g, ((Real.Gamma (1 - α / 2) / (N : ℝ) : ℝ) : ℂ) • ∑ j, (w (g j) : ℂ) • C j ∂G) = _
  let c : ℂ := ((Real.Gamma (1 - α / 2) / (N : ℝ) : ℝ) : ℂ)
  calc
    _ = c • ∫ g, ∑ j, (w (g j) : ℂ) • C j ∂G :=
      integral_smul c (fun g : ι → ℝ => ∑ j, (w (g j) : ℂ) • C j)
    _ = _ := by
      rw [integral_finsetSum (μ := G) (f := fun j g => (w (g j) : ℂ) • C j) Finset.univ
        (fun j _ => (hI j).ofReal.smul_const (𝕜 := ℂ) (C j))]
      simp_rw [integral_smul_const, integral_complex_ofReal, hW, Complex.ofReal_one, one_smul]
      rfl

/-- The value component is precisely the manuscript's Gaussian-marked angular argument. -/
theorem angularProfileValueEval_normalizedGaussianAngularProfilePair {ι : Type*} [Fintype ι]
    {α r : ℝ} (hα : 0 < α) (hP : α / 2 < 1) (hr : 0 < r) (hs : 0 < r + α / 2 - 1)
    (N : ℕ) (A : ι → AngularHalfPlane) (g : ι → ℝ) (x : AngularSegment) :
    angularProfileValueEval x (normalizedGaussianAngularProfilePair hα hP hr hs N A g) =
      stableRowGaussianArgument α (stableScale α) N
        (fun j => angularPairing (A j : ℂ) (normalizedAngularDirection x)) g := by
  rw [stableRowGaussianArgument_normalized hα (by linarith) N]
  unfold normalizedGaussianAngularProfilePair
  rw [map_smul, map_sum]
  simp_rw [map_smul, angularProfileValueEval_apply]
  change ((Real.Gamma (1 - α / 2) / (N : ℝ) : ℝ) : ℂ) *
      (∑ j, (normalizedGaussianPowerWeight α (g j) : ℂ) *
        angularPairing (A j : ℂ) (normalizedAngularDirection x) ^ ((α / 2 : ℝ) : ℂ)) = _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  rfl

end LevyProbe
