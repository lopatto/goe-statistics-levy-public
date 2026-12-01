module

public import Gaussian.ShortRangeComparisonActualDriftUniform
public import Gaussian.ShortRangeComparisonNativeGrowth
public import Gaussian.ShortRangeComparisonNativeSignedEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The original zero-core-force signed comparison drift at the native scale. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set
open scoped NNReal BigOperators

namespace LevyProbe

/-- The signed drift in the original finite-range comparison has
the sixth-power bulk growth and a uniformly inverse-count exterior
error. The fields are the actual selected finite kernel and cutoff
continuum convolution. -/
theorem abs_shortRangeComparison_actual_native_drift_le
    {Ω : Type*} {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last)
    (position r : ℝ → Ω → Fin n → ℝ) {left right large outerLeft outerRight : ℕ}
    (source : Fin n) (origin : ℝ) {mesh outerMesh : ℝ} (hOuterMesh : 0 < outerMesh)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff) (hCutoff₁ : cutoff ≤ 1)
    {ρlo ρhi mass peak peakBase growth : ℝ}
    (hρlo : 0 < ρlo) (hDensityLo : ρlo ≤ (density:ℝ)) (hDensityHi : (density:ℝ) ≤ ρhi)
    (hMesh : mesh = ((n:ℝ)*(density:ℝ))⁻¹) (hMass : mesh*(n:ℝ) ≤ mass)
    (hN : 1 ≤ (n:ℝ)) (hPeak : 0 ≤ peak) (hPeakBase : 0 ≤ peakBase)
    (hGrowth : 1 ≤ growth) (hGrowthSize : growth^2 ≤ (n:ℝ)) (hPeakSize : peak ≤ peakBase*growth^2)
    (hCutBelow : (large:ℝ)*mesh ≤ (cutoff:ℝ)) (hCutAbove : (cutoff:ℝ) ≤ (large:ℝ)*mesh+mesh)
    {s₀ s₁ t δ exteriorValue J K Ktail exponent : ℝ} (h₀ : 0 < s₀) (h₀₁ : s₀ ≤ s₁)
    (hs₁ : s₁ ∈ Icc (0:ℝ) last) (ht : t ∈ Icc s₁ last)
    (hMicro : (n:ℝ)⁻¹ ≤ s₀) (hδ : 0 ≤ δ) (hE : 0 ≤ exteriorValue) (hE₁ : exteriorValue ≤ 1)
    (hJ : 0 ≤ J) (hJSize : J ≤ (n:ℝ)^exponent) (hExp : 4 ≤ exponent)
    (hK : 1 ≤ K) (hKtail : 0 ≤ Ktail) (hClockK : (min 1 ρlo)⁻¹ ≤ K) (hDensityK : ρhi ≤ K)
    (hGap : (outerMesh/2)⁻¹ ≤ K*(n:ℝ))
    (hExterior : exteriorValue ≤ Ktail*(n:ℝ)^(-(1+exponent)))
    (ω : Ω) (core : Finset (Fin n)) (extra reference : Fin n → ℝ)
    (hCore : ∀ i ∈ core, i.val ∈ Icc left right)
    (hBuffer : ∀ i ∈ core, large ≤ i.val ∧ i.val+large < n)
    (hMiddle : left ≤ right) (hOuterLeft : outerLeft+large ≤ left) (hOuterRight : right+large ≤ outerRight)
    (hOrder : StrictMono (position t ω))
    (hRigid : ∀ i ∈ core, ∀ j : Fin n, Nat.dist i.val j.val ≤ large →
      |position t ω j-flatParticleGrid origin mesh j| ≤ δ)
    (hOuterRigid : ∀ j : Fin n, j.val ∈ Icc outerLeft outerRight →
      |position t ω j-reference j| ≤ δ*(outerMesh/mesh))
    (hOuterSpacing : ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
      outerMesh*(Nat.dist i.val j.val:ℝ) ≤ |reference i-reference j|)
    (hParticle : ∀ i, r t ω i =
      (n:ℝ)⁻¹*(∑ j ∈ shortRangeIndexNeighbors left right large i, (position t ω i-position t ω j)⁻¹)+extra i)
    (hForceCore : ∀ i ∈ core, extra i = 0) (hForceOuter : ∀ i ∉ core, |extra i| ≤ J)
    (hSmall : 16*(δ+mesh) ≤ min 1 (density:ℝ)*(t-s₁+s₀))
    (hClock : (density:ℝ)*(t-s₁+s₀) ≤ (cutoff:ℝ)) :
    let N := (n:ℝ)
    let scale := N⁻¹
    let σ := Real.sqrt (2*scale)
    let p := shortRangeKernelCauchyComparisonPaths path position r left right large scale N
      source origin mesh density cutoff s₀ s₁
    let rate := shortRangeIndexRate left right large scale (position t ω)
    let age := t-s₁+s₀
    let smoothing := min 1 (density:ℝ)*age
    let bulkWeight := Real.sqrt ((δ+mesh)/smoothing)*((t+s₁)⁻¹/smoothing)
    let L := 2*(Real.pi+1)
    let base := Real.pi*ρlo
    let Kp (P : ℝ) (k : ℕ) := 4*(3*Real.exp L*((k.factorial:ℝ)/base^k))*
      max (2*P) (mass/(Real.pi*base))
    let J₀ := 18*Real.exp L*mass
    let J₂ := 108*Real.exp L*mass
    let B (P : ℝ) := 1+2*P+Kp P 0+Kp P 1+Kp P 2+1+ρhi*(J₀+J₀/base+J₂/base^2)
    let C (P : ℝ) := 1+B P+48*ρhi*B P+8*ρhi
    let P := 13+2*(2*K^3+2*K^4)+2*K+2
    B peakBase ≤ K →
    (∀ i, p.weight s₁ ω i ≤ peak/s₁) → (∀ i, p.weight t ω i ≤ peak/t) →
    (∀ i ∉ core, |p.diff t ω i| ≤ exteriorValue ∧ |p.grad t ω i| ≤ exteriorValue ∧
      |p.hess t ω i| ≤ exteriorValue) →
    (∀ i ∉ core, ∀ j, shortRangeIndexAdjacent left right large i j →
      ∀ v ∈ uIcc (position t ω i) (position t ω j), |p.profile.hess t ω v| ≤ exteriorValue) →
    |p.drift scale σ t ω+scale*shortRangeDirichletEnergy rate (p.diff t ω)| ≤
      (1/5:ℝ)*(scale*shortRangeDirichletEnergy rate (p.diff t ω))+
      (29*(C peakBase)^3)*growth^6*bulkWeight+(Ktail*P)/N := by
  intro N scale σ p rate age smoothing bulkWeight L base Kp J₀ J₂ B C P hBBase
    hPeakStart hPeakNow hOut hSeg
  have hN₀ := zero_lt_one.trans_le hN
  have hρ : 0 < (density:ℝ) := hDensity
  have hρhi : 0 ≤ ρhi := hρ.le.trans hDensityHi
  have hScale : 0 < scale := inv_pos.mpr hN₀
  have hScale₁ : scale ≤ 1 := inv_le_one_of_one_le₀ hN
  have hMesh₀ : 0 < mesh := by rw [hMesh]; positivity
  have hMass₀ : 0 ≤ mass := (mul_nonneg hMesh₀.le hN₀.le).trans hMass
  have hNormalize : scale = (density:ℝ)*mesh := by
    unfold scale N
    rw [hMesh]
    field_simp [show (n:ℝ) ≠ 0 from hN₀.ne',hρ.ne']
  have hAmp : scale*N=1 := inv_mul_cancel₀ hN₀.ne'
  have hσ : σ^2=2*scale := Real.sq_sqrt (by positivity)
  have hRaw := abs_shortRangeKernelCauchyComparisonPaths_drift_add_energy_uniform_le path position r
    hScale hScale₁ hN₀.le hAmp hσ hAmp.le source origin hMesh₀ hOuterMesh hDensity hCutoff hCutoff₁
    hρlo hDensityLo hDensityHi hMass hPeak hNormalize hCutBelow hCutAbove h₀ h₀₁ hs₁ ht hδ hE hE₁ hJ
    ω core extra reference hCore hBuffer hMiddle hOuterLeft hOuterRight hOrder hRigid hOuterRigid
    hOuterSpacing hParticle hForceCore hForceOuter hSmall hClock hPeakStart hPeakNow hOut hSeg
  have hGrowth₂ : 1 ≤ growth^2 := one_le_pow₀ hGrowth
  have hBC := shortRangeComparison_drift_constants_le_of_peak_growth hρlo hρhi hMass₀ hGrowth₂ hPeakSize
  have hB₀ : 0 ≤ B peak := by unfold B Kp J₀ J₂ base; positivity
  have hC₀ : 0 ≤ C peak := by unfold C B Kp J₀ J₂ base; positivity
  have hCBase : 0 ≤ C peakBase := by unfold C B Kp J₀ J₂ base; positivity
  have hBSize : B peak ≤ K*growth^2 :=
    hBC.1.trans (mul_le_mul_of_nonneg_right hBBase (sq_nonneg _))
  have hAge : 0 < age := by unfold age; exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.1) h₀
  have hSum : 0 < t+s₁ := add_pos ((h₀.trans_le h₀₁).trans_le ht.1) (h₀.trans_le h₀₁)
  have hWeight : 0 ≤ bulkWeight := by unfold bulkWeight smoothing; positivity
  refine shortRangeComparison_signed_native_envelope hN h₀ hMicro (lt_min zero_lt_one hρlo) hρhi hB₀ hC₀
    (by positivity : 0 ≤ (outerMesh/2)⁻¹) hJ hGrowth hGrowthSize hWeight hK hCBase hKtail hExp
    hClockK hDensityK hBSize hBC.2 hGap hJSize hExterior ?_
  simpa only [p,rate,scale,N,C,B,Kp,L,base,J₀,J₂,bulkWeight,smoothing,age,mul_assoc] using hRaw

end LevyProbe
