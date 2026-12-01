module

public import Gaussian.ShortRangeWeightedComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bulk norm estimates for the weighted short-range generator and drift residual. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*}

private theorem scaled_sum_le_of_local_norm {scale bound mass : ℝ}
    (hScale : 0 ≤ scale) (hBound : 0 ≤ bound) (core : Finset ι) (f norm : ι → ℝ)
    (hPoint : ∀ i ∈ core, f i ≤ bound * norm i)
    (hMass : scale * (∑ i ∈ core, norm i) ≤ mass) :
    scale * (∑ i ∈ core, f i) ≤ bound * mass := by
  calc
    _ ≤ scale * (∑ i ∈ core, bound * norm i) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hPoint) hScale
    _ = bound * (scale * (∑ i ∈ core, norm i)) := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass hBound

variable [Fintype ι] [DecidableEq ι]

private theorem scaled_sum_le_add_tail {scale coreBound tailBound : ℝ} (core : Finset ι) (f : ι → ℝ)
    (hCore : scale * (∑ i ∈ core, f i) ≤ coreBound)
    (hTail : scale * (∑ i ∈ Finset.univ \ core, f i) ≤ tailBound) :
    scale * (∑ i, f i) ≤ coreBound + tailBound := by
  rw [← Finset.sum_sdiff (Finset.subset_univ core), mul_add]
  exact add_le_add hTail hCore |>.trans_eq (add_comm _ _)

/-- `universalityperturbation2`: the weighted comparison residual is
controlled by the uniform bulk degree and derivative bounds, weighted
`L¹` masses, and the contribution from exterior labels. This is the
norm estimate behind LSY v4 (3.135), (3.136), and (3.154). -/
theorem abs_scaled_shortRangeResidual_le_of_local_norms (core : Finset ι)
    (v g curvature degree generatorError driftError extra : ι → ℝ)
    {scale ε energy raw : ℝ} (hScale : 0 ≤ scale) (hε : 0 < ε)
    (hRaw : |raw| ≤ ε * energy +
      scale * ((∑ i, degree i * (g i)^2) / (4 * ε) + 2 * (∑ i, degree i * (|v i| * curvature i))) +
      ∑ i, |v i| * (generatorError i + |g i| * (scale * driftError i + |extra i|)))
    {degreeMax gradMax valueMax genMax driftMax extraMax gradMass curvatureMass valueMass : ℝ}
    (hDegreeMax : 0 ≤ degreeMax) (hGradMax : 0 ≤ gradMax) (hValueMax : 0 ≤ valueMax)
    (hGenMax : 0 ≤ genMax) (hDriftMax : 0 ≤ driftMax) (hExtraMax : 0 ≤ extraMax)
    (hDegree : ∀ i ∈ core, degree i ≤ degreeMax) (hCurvature : ∀ i ∈ core, 0 ≤ curvature i)
    (hV : ∀ i ∈ core, |v i| ≤ valueMax) (hG : ∀ i ∈ core, |g i| ≤ gradMax)
    (hQ : ∀ i ∈ core, generatorError i ≤ genMax) (hA : ∀ i ∈ core, driftError i ≤ driftMax)
    (hF : ∀ i ∈ core, |extra i| ≤ extraMax)
    (hGMass : scale * (∑ i ∈ core, |g i|) ≤ gradMass)
    (hCMass : scale * (∑ i ∈ core, curvature i) ≤ curvatureMass)
    (hVMass : scale * (∑ i ∈ core, |v i|) ≤ valueMass) {gradTail curvatureTail residualTail : ℝ}
    (hGTail : scale * (∑ i ∈ Finset.univ \ core, degree i * (g i)^2) ≤ gradTail)
    (hCTail : scale * (∑ i ∈ Finset.univ \ core, degree i * (|v i| * curvature i)) ≤ curvatureTail)
    (hRTail : scale * (∑ i ∈ Finset.univ \ core,
      |v i| * (generatorError i + |g i| * (scale * driftError i + |extra i|))) ≤ residualTail) :
    |scale * raw| ≤ ε * (scale * energy) +
      scale * ((degreeMax * gradMax * gradMass + gradTail) / (4 * ε) +
        2 * (degreeMax * valueMax * curvatureMass + curvatureTail)) +
      (genMax + gradMax * (scale * driftMax + extraMax)) * valueMass + residualTail := by
  let G (i : ι) := degree i * (g i)^2
  let C (i : ι) := degree i * (|v i| * curvature i)
  let R (i : ι) := |v i| * (generatorError i + |g i| * (scale * driftError i + |extra i|))
  have hCoreG : scale * (∑ i ∈ core, G i) ≤ degreeMax * gradMax * gradMass := by
    apply scaled_sum_le_of_local_norm hScale (mul_nonneg hDegreeMax hGradMax) core G (fun i => |g i|) _ hGMass
    intro i hi
    have h' : (g i)^2 ≤ gradMax * |g i| := by
      rw [← sq_abs (g i), pow_two]
      exact mul_le_mul_of_nonneg_right (hG i hi) (abs_nonneg _)
    calc
      _ ≤ degreeMax * (g i)^2 := mul_le_mul_of_nonneg_right (hDegree i hi) (sq_nonneg _)
      _ ≤ degreeMax * (gradMax * |g i|) := mul_le_mul_of_nonneg_left h' hDegreeMax
      _ = _ := by ring
  have hCoreC : scale * (∑ i ∈ core, C i) ≤ degreeMax * valueMax * curvatureMass := by
    apply scaled_sum_le_of_local_norm hScale (mul_nonneg hDegreeMax hValueMax) core C curvature _ hCMass
    intro i hi
    have hC := hCurvature i hi
    calc
      _ ≤ degreeMax * (|v i| * curvature i) := mul_le_mul_of_nonneg_right (hDegree i hi)
        (mul_nonneg (abs_nonneg _) hC)
      _ ≤ degreeMax * (valueMax * curvature i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hV i hi) hC) hDegreeMax
      _ = _ := by ring
  let far := genMax + gradMax * (scale * driftMax + extraMax)
  have hCoreR : scale * (∑ i ∈ core, R i) ≤ far * valueMass := by
    have hFar : 0 ≤ far := by dsimp [far]; positivity
    apply scaled_sum_le_of_local_norm hScale hFar core R (fun i => |v i|) _ hVMass
    intro i hi
    have hD : scale * driftError i + |extra i| ≤ scale * driftMax + extraMax :=
      add_le_add (mul_le_mul_of_nonneg_left (hA i hi) hScale) (hF i hi)
    have hG' := (mul_le_mul_of_nonneg_left hD (abs_nonneg (g i))).trans
      (mul_le_mul_of_nonneg_right (hG i hi) (by positivity))
    exact (mul_le_mul_of_nonneg_left (add_le_add (hQ i hi) hG') (abs_nonneg _)).trans_eq (by ring)
  have hSumG := scaled_sum_le_add_tail core G hCoreG hGTail
  have hSumC := scaled_sum_le_add_tail core C hCoreC hCTail
  have hSumR := scaled_sum_le_add_tail core R hCoreR hRTail
  have hNormG := div_le_div_of_nonneg_right hSumG (by positivity : 0 ≤ 4 * ε)
  have hScaled := mul_le_mul_of_nonneg_left hRaw hScale
  change scale * |raw| ≤ scale * (ε * energy + scale * ((∑ i, G i) / (4 * ε) + 2 * ∑ i, C i) +
    ∑ i, R i) at hScaled
  have hLeft : |scale * raw| = scale * |raw| := by rw [abs_mul, abs_of_nonneg hScale]
  rw [hLeft]
  have hOuter := mul_le_mul_of_nonneg_left (add_le_add hNormG
    (mul_le_mul_of_nonneg_left hSumC (by norm_num : (0 : ℝ) ≤ 2))) hScale
  have hCombined := add_le_add hOuter hSumR
  change _ ≤ ε * (scale*energy) + scale * ((degreeMax * gradMax * gradMass + gradTail)/(4*ε) +
    2 * (degreeMax*valueMax*curvatureMass+curvatureTail)) + far*valueMass + residualTail
  simp only [div_eq_mul_inv] at hScaled hCombined ⊢
  nlinarith only [hScaled, hCombined]

end LevyProbe
