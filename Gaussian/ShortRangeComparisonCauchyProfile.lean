module

public import Gaussian.ShortRangeComparisonRegularity
public import Gaussian.TruncatedCauchyComparisonTaylor
public import Gaussian.TruncatedCauchyLocalizedDerivativeNorms
import Mathlib.Tactic.Positivity

/-! The actual cutoff profile with mass-normalized random kernel weights.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators NNReal Matrix

namespace LevyProbe

variable {Ω : Type*} {n : ℕ} {start last : ℝ}

/-- Every admissible measurable kernel column is conservative and nonnegative.
This also holds for the Borel extension by the zero-rate path. -/
theorem shortRangeComparisonKernelWeight_nonneg_sum
    (path : Ω → ShortRangeParticlePath n start last) (left right radius : ℕ)
    {rateScale amplitude : ℝ} (hRate : 0 ≤ rateScale) (hAmplitude : 0 ≤ amplitude)
    (source : Fin n) {t : ℝ} (ht : t ∈ Icc start last) (ω : Ω) :
    let w := shortRangeComparisonKernelWeight path left right radius rateScale amplitude source t ω
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = amplitude := by
  let A := shortRangeParticleRatePath left right radius rateScale (path ω)
  let U := shortRangeRatePathKernel A
  let w := shortRangeComparisonKernelWeight path left right radius rateScale amplitude source t ω
  have hU : ShortRangeKernelOn (shortRangeRatePathExtend A) start last U := shortRangeRatePathKernel_spec A
  have hA := shortRangeParticleRatePath_mem_admissible left right radius hRate (path ω)
  have hSym (s : ℝ) (hs : s ∈ Icc start last) (i j : Fin n) :
      shortRangeRatePathExtend A s i j = shortRangeRatePathExtend A s j i := by
    rw [shortRangeRatePathExtend_apply A hs]
    exact (hA ⟨s,hs⟩ i j).1
  have hNN (s : ℝ) (hs : s ∈ Icc start last) (i j : Fin n) : 0 ≤ shortRangeRatePathExtend A s i j := by
    rw [shortRangeRatePathExtend_apply A hs]
    exact (hA ⟨s,hs⟩ i j).2
  have hW (i : Fin n) : w i = amplitude*U start t i source := by
    unfold w shortRangeComparisonKernelWeight
    rw [shortRangeMeasurableParticleKernel_apply left right radius hRate (path ω) ⟨le_rfl,ht.1,ht.2⟩]
  have hs : start ∈ Icc start last := ⟨le_rfl,ht.1.trans ht.2⟩
  change (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = amplitude
  refine ⟨fun i => ?_,?_⟩
  · rw [hW i]
    exact mul_nonneg hAmplitude (hU.nonneg hSym hNN hs ht i source)
  · simp_rw [hW]
    exact hU.sum_scaled_column hSym hs ht source amplitude

/-- The convolution in (3.100) freezes the scaled kernel weights at `s₁`.
The physical mesh `1/(Nρ)` multiplies the unit-Lebesgue-mass kernel. -/
def shortRangeKernelCauchyComparisonProfile
    (path : Ω → ShortRangeParticlePath n start last) (left right radius : ℕ) (rateScale amplitude : ℝ)
    (source : Fin n) (origin mesh : ℝ) (density cutoff : ℝ≥0) (s₀ s₁ : ℝ) : ShortRangeComparisonProfile Ω :=
  truncatedCauchyComparisonProfile Finset.univ (flatParticleGrid origin mesh)
    (fun ω i => mesh*shortRangeComparisonKernelWeight path left right radius rateScale amplitude source s₁ ω i)
    density cutoff s₀ s₀ s₁

/-- The fixed total mass of the random normalized input weights yields
one uniform Taylor constant across all samples without pathwise caps. -/
theorem exists_shortRangeKernelCauchyComparisonProfile_TaylorOn
    (path : Ω → ShortRangeParticlePath n start last) (left right radius : ℕ) {rateScale amplitude : ℝ}
    (hRate : 0 ≤ rateScale) (hAmplitude : 0 ≤ amplitude) (source : Fin n) (origin : ℝ) {mesh : ℝ}
    (hMesh : 0 ≤ mesh) {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ : ℝ} (h₀ : 0 < s₀) (h₁ : s₁ ∈ Icc start last) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ω, ShortRangeComparisonProfileTaylorOn
      (shortRangeKernelCauchyComparisonProfile path left right radius rateScale amplitude source origin mesh
        density cutoff s₀ s₁) s₁ last M ω := by
  let w (ω : Ω) := shortRangeComparisonKernelWeight path left right radius rateScale amplitude source s₁ ω
  have hMass (ω : Ω) : (∑ i, |mesh*w ω i|) = mesh*amplitude := by
    have hW := shortRangeComparisonKernelWeight_nonneg_sum path left right radius hRate hAmplitude source h₁ ω
    calc
      _ = ∑ i, mesh*w ω i := Finset.sum_congr rfl fun i _ => abs_of_nonneg (mul_nonneg hMesh (hW.1 i))
      _ = _ := by rw [← Finset.mul_sum,hW.2]
  have hAge : s₀ ≤ s₁-s₁+s₀ := by rw [sub_self,zero_add]
  obtain ⟨M,hM,hT⟩ := exists_truncatedCauchyComparisonProfile_TaylorOn Finset.univ (flatParticleGrid origin mesh)
    (fun ω i => mesh*w ω i) (b := last) hDensity hCutoff h₀ (mul_nonneg hMesh hAmplitude) hAge
  exact ⟨M,hM,fun ω => hT ω (hMass ω).le⟩

/-- The evaluated spatial fields of the constructed profile are the
derivatives of the actual shifted finite-grid Cauchy convolution. -/
theorem shortRangeKernelCauchyComparisonProfile_spatialPartial_eq
    (path : Ω → ShortRangeParticlePath n start last) (left right radius : ℕ) (rateScale amplitude : ℝ)
    (source : Fin n) (origin mesh : ℝ) {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ t : ℝ} (h₀ : 0 < s₀) (ht : s₁ ≤ t) (ω : Ω) (k : ℕ) (x : ℝ) :
    let w := shortRangeComparisonKernelWeight path left right radius rateScale amplitude source s₁ ω
    truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh)
      (fun p i => mesh*shortRangeComparisonKernelWeight path left right radius rateScale amplitude source s₁ p i)
      density cutoff s₀ s₀ s₁ 0 k t ω x =
      iteratedDeriv k (truncatedCauchyGridSmoothing (Real.toNNReal (t-s₁+s₀)) density cutoff origin mesh w) x := by
  intro w
  have hAge : s₀ ≤ t-s₁+s₀ := le_add_of_nonneg_left (sub_nonneg.mpr ht)
  rw [truncatedCauchyComparisonMixedPartial_eq_of_lower_le _ _ _ _ _ h₀.le hAge]
  unfold truncatedCauchyGridSmoothing
  rw [iteratedDeriv_truncatedCauchyFiniteSmoothing _ _ _ (Real.toNNReal_pos.mpr (h₀.trans_le hAge)) hDensity hCutoff]
  simp only [truncatedCauchyFiniteSmoothingMixedPartial,truncatedCauchyMixedPartial_zero_time,w]

end LevyProbe
