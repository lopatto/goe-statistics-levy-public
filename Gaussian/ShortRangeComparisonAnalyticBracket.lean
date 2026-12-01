module

public import Gaussian.ShortRangeComparisonCauchyProfile
public import Gaussian.ShortRangeComparisonDerivativeMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual cutoff profile and kernel satisfy all three bracket envelopes. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- An explicit common bound for the normalized cutoff comparison heights
and gradient mass. The density bounds are kept separate for uniformity. -/
def shortRangeComparisonKernelBracketConstant (densityLower densityUpper mass L W E : ℝ) : ℝ :=
  let base := Real.pi*densityLower
  let K (k : ℕ) := 4*(3*Real.exp L*((k.factorial:ℝ)/base^k))*max (2*W) (mass/(Real.pi*base))
  let J := 18*Real.exp L*(1/base)*mass
  1+2*W+K 0+K 1+densityUpper*J+E

/-- `universalityperturbation2`: the rescaled masked kernel and concrete
finite cutoff convolution obey the difference height, gradient height,
and normalized gradient mass required by LSY v4 (3.155). Only the
central observed ranks use flat-grid rigidity. -/
theorem shortRangeComparisonKernel_analyticBracket {Ω : Type*} {n : ℕ} {start last : ℝ}
    (path : Ω → ShortRangeParticlePath n start last) (position particleDrift : ℝ → Ω → Fin n → ℝ)
    (left right radius : ℕ) {rateScale amplitude : ℝ} (hRate : 0 ≤ rateScale) (hAmplitude : 0 ≤ amplitude)
    (source : Fin n) (origin : ℝ) {mesh scale : ℝ} (hMesh : 0 ≤ mesh) (hScale : 0 ≤ scale)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (hNormalize : scale = (density:ℝ)*mesh) (hCount : scale*(n:ℝ) ≤ 1)
    {s₀ s₁ L W E : ℝ} (h₀ : 0 < s₀) (h₁ : 0 < s₁) (hs₁ : s₁ ∈ Icc start last)
    (hW : 0 ≤ W) (hE : 0 ≤ E) (good : Set Ω) (core : Finset (Fin n))
    (hGrid : ∀ t ∈ Icc s₁ last, mesh ≤ Real.pi*(density:ℝ)*(t-s₁+s₀))
    (hCutoffTime : ∀ t ∈ Icc s₁ last, 2*(t-s₁+s₀)*(density:ℝ)/(cutoff:ℝ)*(Real.pi+1) ≤ L)
    (hPeak : ∀ ω ∈ good, ∀ t ∈ Icc s₁ last, ∀ i,
      shortRangeComparisonKernelWeight path left right radius rateScale amplitude source t ω i ≤ W/t)
    (hRigid : ∀ ω ∈ good, ∀ t ∈ Icc s₁ last, ∀ i ∈ core,
      |position t ω i-flatParticleGrid origin mesh i| ≤ Real.pi*(density:ℝ)*(t-s₁+s₀))
    (hFar : ∀ ω ∈ good, ∀ t ∈ Icc s₁ last, ∀ i ∉ core,
      let f := shortRangeKernelCauchyComparisonProfile path left right radius rateScale amplitude source origin mesh
        density cutoff s₀ s₁
      |f.grad t ω (position t ω i)| ≤ E/(t-s₁+s₀)) :
    let f := shortRangeKernelCauchyComparisonProfile path left right radius rateScale amplitude source origin mesh
      density cutoff s₀ s₁
    let p := shortRangeComparisonKernelPaths path position particleDrift f left right radius rateScale amplitude source
    let C := shortRangeComparisonKernelBracketConstant density density (mesh*amplitude) L W E
    0 < C ∧ ∀ ω ∈ good, ∀ t ∈ Icc s₁ last,
      (∀ i, |p.diff t ω i| ≤ C/(t+s₁)) ∧
      (∀ i, |p.grad t ω i| ≤ C/((t+s₁)*(t-s₁+s₀))) ∧
      scale*(∑ i, |p.grad t ω i|) ≤ C/(t-s₁+s₀) := by
  intro f p C
  let base := Real.pi*(density:ℝ)
  let mass := mesh*amplitude
  let K (k : ℕ) := 4*(3*Real.exp L*((k.factorial:ℝ)/base^k))*max (2*W) (mass/(Real.pi*base))
  let J := 18*Real.exp L*(1/base)*mass
  have hCFormula : C = 1+2*W+K 0+K 1+(density:ℝ)*J+E := rfl
  have hMass₀ : 0 ≤ mass := mul_nonneg hMesh hAmplitude
  have hBase : 0 < base := by unfold base; exact mul_pos Real.pi_pos (by exact_mod_cast hDensity)
  have hK (k : ℕ) : 0 ≤ K k := by unfold K; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hC : 0 < C := by rw [hCFormula]; positivity
  refine ⟨hC,?_⟩
  intro ω hω t ht
  let age := t-s₁+s₀
  let w := shortRangeComparisonKernelWeight path left right radius rateScale amplitude source s₁ ω
  let smooth := truncatedCauchyGridSmoothing (Real.toNNReal age) density cutoff origin mesh w
  have hAge : 0 < age := by dsimp only [age]; linarith only [ht.1,h₀]
  have ht₀ : 0 < t := h₁.trans_le ht.1
  have hP : 0 < t+s₁ := add_pos ht₀ h₁
  have htWindow : t ∈ Icc start last := ⟨hs₁.1.trans ht.1,ht.2⟩
  have hW₁ := shortRangeComparisonKernelWeight_nonneg_sum path left right radius hRate hAmplitude source hs₁ ω
  have hWt := shortRangeComparisonKernelWeight_nonneg_sum path left right radius hRate hAmplitude source htWindow ω
  have hMass : mesh*(∑ j, w j) ≤ mass := by rw [show (∑ j, w j) = amplitude from hW₁.2]
  have hF (i : Fin n) : p.value t ω i = iteratedDeriv 0 smooth (position t ω i) :=
    shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right radius rateScale amplitude source
      origin mesh hDensity hCutoff h₀ ht.1 ω 0 (position t ω i)
  have hG (i : Fin n) : p.grad t ω i = iteratedDeriv 1 smooth (position t ω i) :=
    shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right radius rateScale amplitude source
      origin mesh hDensity hCutoff h₀ ht.1 ω 1 (position t ω i)
  have hRaw (k : ℕ) (x : ℝ) : |iteratedDeriv k smooth x| ≤ K k/((t+s₁)*age^k) :=
    abs_iteratedDeriv_truncatedCauchyGridSmoothing_le_shiftedTime hDensity hCutoff h₀ h₁ ht.1
      (hCutoffTime t ht) origin hMesh (hGrid t ht) w hW₁.1 hW hMass₀
      (hPeak ω hω s₁ ⟨le_rfl,hs₁.2⟩) hMass k x
  have hHeight (i : Fin n) : |p.weight t ω i| ≤ (2*W)/(t+s₁) := by
    change |shortRangeComparisonKernelWeight path left right radius rateScale amplitude source t ω i| ≤ _
    rw [abs_of_nonneg (hWt.1 i)]
    refine (hPeak ω hω t ht i).trans ((div_le_div_iff₀ ht₀ hP).2 ?_)
    have h := mul_le_mul_of_nonneg_left (show t+s₁ ≤ 2*t by linarith only [ht.1]) hW
    nlinarith only [h]
  have hD (i : Fin n) : |p.diff t ω i| ≤ (2*W+K 0)/(t+s₁) := by
    have hValue : |p.value t ω i| ≤ K 0/(t+s₁) := by
      rw [hF i]
      simpa only [pow_zero,mul_one] using hRaw 0 (position t ω i)
    unfold ShortRangeComparisonPaths.diff
    exact ((abs_sub _ _).trans (add_le_add (hHeight i) hValue)).trans_eq (by rw [add_div])
  have hD₀ : 2*W+K 0 ≤ C := by rw [hCFormula]; linarith [hW,hK 0,hK 1,hJ,hE,show 0 ≤ (density:ℝ)*J by positivity]
  have hG₀ : K 1 ≤ C := by rw [hCFormula]; linarith [hW,hK 0,hK 1,hE,show 0 ≤ (density:ℝ)*J by positivity]
  have hJ₀ : (density:ℝ)*J+E ≤ C := by rw [hCFormula]; linarith [hW,hK 0,hK 1]
  have hCore : mesh*(∑ i ∈ core, |p.grad t ω i|) ≤ J/age := by
    simp_rw [hG]
    have h := mesh_mul_sum_abs_iteratedDeriv_truncatedCauchyGridSmoothing_on_le_shiftedTime hDensity hCutoff
      h₀ ht.1 (hCutoffTime t ht) core origin hMesh (hGrid t ht) w (position t ω) hW₁.1 hMass (hRigid ω hω t ht) 1
    simpa only [J,Nat.factorial_one,Nat.cast_one,pow_one] using h
  have hTotal : scale*(∑ i, |p.grad t ω i|) ≤ (density:ℝ)*(J/age)+E/age :=
    sum_scaled_abs_le_of_mesh_core core (p.grad t ω) hScale density.coe_nonneg hNormalize
      (by simpa only [Fintype.card_fin] using hCount) (div_nonneg hE hAge.le) hCore (hFar ω hω t ht)
  refine ⟨fun i => (hD i).trans (div_le_div_of_nonneg_right hD₀ hP.le),?_,?_⟩
  · intro i
    rw [hG i]
    refine (hRaw 1 (position t ω i)).trans ?_
    rw [pow_one]
    exact div_le_div_of_nonneg_right hG₀ (mul_nonneg hP.le hAge.le)
  · refine hTotal.trans ?_
    calc
      _ = ((density:ℝ)*J+E)/age := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hJ₀ hAge.le

end LevyProbe
