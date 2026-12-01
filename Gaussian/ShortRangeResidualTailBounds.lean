module

public import Gaussian.ShortRangeResidualNorms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exterior-label estimates for the weighted comparison residual. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

private theorem scaled_sum_le_uniform_on {scale cap : ℝ}
    (hScale : 0 ≤ scale) (hCount : scale * (Fintype.card ι : ℝ) ≤ 1) (hCap : 0 ≤ cap)
    (S : Finset ι) (f : ι → ℝ) (hF : ∀ i ∈ S, f i ≤ cap) :
    scale * (∑ i ∈ S, f i) ≤ cap := by
  have hS : (S.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Finset.card_le_univ S
  calc
    _ ≤ scale * (∑ _i ∈ S, cap) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hF) hScale
    _ = cap * (scale * (S.card : ℝ)) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ cap * 1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hS hScale).trans hCount) hCap
    _ = _ := mul_one _

/-- `universalityperturbation2`: uniformly small exterior amplitudes
and derivatives make all three exterior residual sums negligible even
with a polynomial degree or rate bound. This is the deterministic use
of LSY v4 (3.119) and (3.150). -/
theorem shortRange_scaled_exterior_residual_norms_le [DecidableEq ι] (core : Finset ι)
    (v grad curvature degree generatorError driftError extra : ι → ℝ)
    {scale degreeMax vMax gradMax curvatureMax genMax driftMax extraMax : ℝ}
    (hScale : 0 ≤ scale) (hCount : scale * (Fintype.card ι : ℝ) ≤ 1)
    (hDegreeMax : 0 ≤ degreeMax) (hVMax : 0 ≤ vMax) (hGradMax : 0 ≤ gradMax)
    (hCurvatureMax : 0 ≤ curvatureMax) (hGenMax : 0 ≤ genMax) (hDriftMax : 0 ≤ driftMax) (hExtraMax : 0 ≤ extraMax)
    (hV : ∀ i ∉ core, |v i| ≤ vMax) (hG : ∀ i ∉ core, |grad i| ≤ gradMax)
    (hC : ∀ i ∉ core, curvature i ≤ curvatureMax) (hCNonneg : ∀ i ∉ core, 0 ≤ curvature i)
    (hD : ∀ i ∉ core, degree i ≤ degreeMax)
    (hQ : ∀ i ∉ core, generatorError i ≤ genMax) (hA : ∀ i ∉ core, driftError i ≤ driftMax)
    (hF : ∀ i ∉ core, |extra i| ≤ extraMax) :
    scale * (∑ i ∈ Finset.univ \ core, degree i * (grad i)^2) ≤ degreeMax * gradMax^2 ∧
    scale * (∑ i ∈ Finset.univ \ core, degree i * (|v i| * curvature i)) ≤
      degreeMax * vMax * curvatureMax ∧
    scale * (∑ i ∈ Finset.univ \ core,
      |v i| * (generatorError i + |grad i| * (scale * driftError i + |extra i|))) ≤
      vMax * (genMax + gradMax * (scale * driftMax + extraMax)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply scaled_sum_le_uniform_on hScale hCount (by positivity)
    intro i hi
    have h := Finset.mem_sdiff.mp hi |>.2
    apply (mul_le_mul_of_nonneg_right (hD i h) (sq_nonneg _)).trans
    apply mul_le_mul_of_nonneg_left _ hDegreeMax
    rw [← sq_abs (grad i)]
    exact (sq_le_sq₀ (abs_nonneg _) hGradMax).mpr (hG i h)
  · apply scaled_sum_le_uniform_on hScale hCount (by positivity)
    intro i hi
    have h := Finset.mem_sdiff.mp hi |>.2
    calc
      _ ≤ degreeMax * (|v i| * curvature i) := mul_le_mul_of_nonneg_right (hD i h)
        (mul_nonneg (abs_nonneg _) (hCNonneg i h))
      _ ≤ degreeMax * (vMax * curvatureMax) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hV i h) (hC i h) (hCNonneg i h) hVMax) hDegreeMax
      _ = _ := by ring
  · apply scaled_sum_le_uniform_on hScale hCount (by positivity)
    intro i hi
    have h := Finset.mem_sdiff.mp hi |>.2
    have hD' : scale * driftError i + |extra i| ≤ scale * driftMax + extraMax :=
      add_le_add (mul_le_mul_of_nonneg_left (hA i h) hScale) (hF i h)
    have hG' := (mul_le_mul_of_nonneg_left hD' (abs_nonneg (grad i))).trans
      (mul_le_mul_of_nonneg_right (hG i h) (by positivity))
    calc
      _ ≤ |v i| * (genMax + gradMax * (scale * driftMax + extraMax)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hQ i h) hG') (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hV i h) (by positivity)

end LevyProbe
