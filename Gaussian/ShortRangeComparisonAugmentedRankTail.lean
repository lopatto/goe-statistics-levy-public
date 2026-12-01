module

public import Gaussian.ShortRangeComparisonSDEUniformTail
public import Gaussian.ShortRangeComparisonCauchyObservables
public import Gaussian.ShortRangeComparisonKernelAdapted
public import Gaussian.ShortRangeComparisonUniformConstants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The normalized cutoff comparison on an augmented rank Brownian filtration. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- The selected finite-kernel energy remainder uses the joint fresh
rank increment law on the augmented past and adapted path prefixes. -/
theorem measure_good_shortRangeComparisonAugmentedRankRemainder_uniform_exp_le
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m)
    (rank : Fin n → ℝ≥0 → Ω → ℝ)
    (hRank : ∀ i, IsFilteredPreBrownianReal (dysonAugmentedFiltration P m hm) (rank i) P)
    (hLaw : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω i => rank i t ω-rank i s ω)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (t-s)) P)
    (hFresh : ∀ s t : ℝ≥0, s ≤ t → Indep ((dysonAugmentedFiltration P m hm) s)
      (MeasurableSpace.comap (fun ω i => rank i t ω-rank i s ω) inferInstance) P)
    {start : ℝ} {s₁ b : ℝ≥0} (h₁ : 0 < s₁) (hs₁ : start ≤ (s₁:ℝ)) (hb : s₁ ≤ b)
    (path : Ω → ShortRangeParticlePath n start (b:ℝ)) (hPath : Measurable path)
    (position r : ℝ → Ω → Fin n → ℝ)
    (hPosition : ∀ i, Measurable (fun q : ℝ × Ω => position q.1 q.2 i))
    (hParticleMeas : ∀ i, Measurable (fun q : ℝ × Ω => r q.1 q.2 i))
    (hPositionAdapted : ∀ t : ℝ≥0, t ∈ Icc s₁ b →
      Measurable[dysonAugmentedFiltration P m hm t] (position t))
    (prefixPath : (t : ℝ≥0) → Ω → ShortRangeParticlePath n start (t:ℝ))
    (hPrefix : ∀ t : ℝ≥0, t ∈ Icc s₁ b → Measurable[dysonAugmentedFiltration P m hm t] (prefixPath t))
    (hPrefixEq : ∀ (t : ℝ≥0) (ht : t ∈ Icc s₁ b), ∀ᵐ ω ∂P,
      path ω ∈ shortRangeDistinctParticlePaths n start b ∧
      prefixPath t ω ∈ shortRangeDistinctParticlePaths n start t ∧
      ∀ u (hu : u ∈ Icc start (t:ℝ)), path ω ⟨u,Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht.2) hu⟩ = prefixPath t ω ⟨u,hu⟩)
    (left right radius : ℕ) (source : Fin n) (origin : ℝ) {density cutoff : ℝ≥0}
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) {ρlo ρhi : ℝ} (hρlo : 0 < ρlo)
    (hDensityLo : ρlo ≤ (density:ℝ)) (hDensityHi : (density:ℝ) ≤ ρhi)
    {s₀ L peak far η : ℝ} (h₀ : 0 < s₀) (h₀₁ : s₀ ≤ 2*(s₁:ℝ)) (hPeak₀ : 0 ≤ peak) (hFar₀ : 0 ≤ far) (hη : 0 < η)
    (hStartMesh : ((b:ℝ)-s₁)/(n:ℝ) ≤ s₀)
    (good : Set Ω) (hGood : MeasurableSet good) (core : Finset (Fin n))
    (hDistinct : ∀ ω ∈ good, path ω ∈ shortRangeDistinctParticlePaths n start b)
    (hPositionPath : ∀ ω ∈ good, ∀ t : Icc start (b:ℝ), position t.val ω = path ω t)
    (hParticleCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => r t ω i) (Icc (s₁:ℝ) b)) :
    let scale := (n:ℝ)⁻¹
    let σ := Real.sqrt (2*scale)
    let mesh := ((n:ℝ)*(density:ℝ))⁻¹
    let C := shortRangeComparisonKernelBracketConstant ρlo ρhi (1/ρlo) L peak far
    let p := shortRangeKernelCauchyComparisonPaths path position r left right radius scale (n:ℝ)
      source origin mesh density cutoff s₀ s₁
    (∀ ω ∈ good, ∀ s t : ℝ≥0, s₁ ≤ s → s ≤ t → t ≤ b → ∀ i,
      position t ω i-position s ω i = σ*(rank i t ω-rank i s ω)+(∫ u in (s:ℝ)..t, r u ω i)) →
    (∀ t ∈ Icc (s₁:ℝ) b, mesh ≤ Real.pi*(density:ℝ)*(t-s₁+s₀)) →
    (∀ t ∈ Icc (s₁:ℝ) b, 2*(t-s₁+s₀)*(density:ℝ)/(cutoff:ℝ)*(Real.pi+1) ≤ L) →
    (∀ ω ∈ good, ∀ t ∈ Icc (s₁:ℝ) b, ∀ i, p.weight t ω i ≤ peak/t) →
    (∀ ω ∈ good, ∀ t ∈ Icc (s₁:ℝ) b, ∀ i ∈ core,
      |position t ω i-flatParticleGrid origin mesh i| ≤ Real.pi*(density:ℝ)*(t-s₁+s₀)) →
    (∀ ω ∈ good, ∀ t ∈ Icc (s₁:ℝ) b, ∀ i ∉ core, |p.grad t ω i| ≤ far/(t-s₁+s₀)) →
    P (good ∩ {ω | ∃ u ∈ Icc (s₁:ℝ) b, ∃ v ∈ Icc u (b:ℝ),
      (8*η)*Real.sqrt (shortRangeBracketBudget s₀ s₁ u) <
        |shortRangeComparisonEnergyRemainder scale u p.diff (p.drift scale σ) ω v|}) ≤
      ((n+1:ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-η^2/(128*scale^2*C^4)))) := by
  intro scale σ mesh C p hParticleEq hGrid hCutoffTime hPeak hRigid hFar
  let ℱ := dysonAugmentedFiltration P m hm
  have hn : 0 < n := (Nat.zero_le source.val).trans_lt source.isLt
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hρ : 0 < (density:ℝ) := by exact_mod_cast hDensity
  have hSmoothingStart : 0 < (s₁:ℝ) := by exact_mod_cast h₁
  have hScale : 0 < scale := inv_pos.mpr hnR
  have hMesh : 0 ≤ mesh := by unfold mesh; positivity
  have hNormalize : scale = (density:ℝ)*mesh := by
    unfold scale mesh
    field_simp [hnR.ne',hρ.ne']
  have hCount : scale*(n:ℝ) ≤ 1 := by dsimp only [scale]; rw [inv_mul_cancel₀ hnR.ne']
  have hMass : mesh*(n:ℝ) ≤ 1/ρlo := by
    have hMassEq : mesh*(n:ℝ) = 1/(density:ℝ) := by unfold mesh; field_simp [hnR.ne',hρ.ne']
    rw [hMassEq]
    exact div_le_div_of_nonneg_left zero_le_one hρlo hDensityLo
  have hVar : σ^2 = 2*scale := Real.sq_sqrt (by positivity)
  have hs₁last : (s₁:ℝ) ∈ Icc start (b:ℝ) := ⟨hs₁,NNReal.coe_le_coe.mpr hb⟩
  have hWeight (t : ℝ≥0) (ht : t ∈ Icc s₁ b) : Measurable[ℱ t]
      (shortRangeComparisonKernelWeight path left right radius scale (n:ℝ) source t) :=
    measurable_shortRangeComparisonKernelWeight_of_ae_prefix (P := P) (m := m t)
      (hs₁.trans (NNReal.coe_le_coe.mpr ht.1)) (NNReal.coe_le_coe.mpr ht.2) path hPath
      (prefixPath t) (hPrefix t ht) (hPrefixEq t ht) left right radius hScale.le (n:ℝ) source
  have hAdapt (t : ℝ≥0) (ht : t ∈ Icc s₁ b) :
      Measurable[ℱ t] (p.diff t) ∧ Measurable[ℱ t] (p.grad t) ∧ Measurable[ℱ t] (p.hess t) :=
    measurable_shortRangeKernelCauchyComparisonPaths_adapted ℱ path position r left right radius scale (n:ℝ)
      source origin mesh hDensity hCutoff h₀ ht.1 (hPositionAdapted t ht)
      (hWeight s₁ ⟨le_rfl,hb⟩) (hWeight t ht)
  obtain ⟨hDiffMeas,hAmplitude,hDrift⟩ := measurable_shortRangeKernelCauchyComparisonPaths_observables
    path hPath position r hPosition hParticleMeas left right radius scale (n:ℝ) source origin mesh hDensity hCutoff h₀ s₁ scale σ
  have hCont (ω : Ω) (hω : ω ∈ good) :
      (∀ i, ContinuousOn (fun t => p.diff t ω i) (Icc (s₁:ℝ) b)) ∧
      (∀ i, ContinuousOn (fun t => p.amplitudeDrift t ω i) (Icc (s₁:ℝ) b)) ∧
      ContinuousOn (fun t => p.drift scale σ t ω) (Icc (s₁:ℝ) b) :=
    continuousOn_shortRangeKernelCauchyComparisonPaths_observables path position r left right radius hScale.le
      (n:ℝ) source origin mesh hDensity hCutoff h₀ hs₁last scale σ (hDistinct ω hω) (hPositionPath ω hω) (hParticleCont ω hω)
  have hE (ω : Ω) (hω : ω ∈ good) : p.IntegratedOn rank σ s₁ b ω :=
    shortRangeComparisonKernelPaths_integratedOn path position r _ left right radius hScale.le (n:ℝ)
      source rank σ hs₁ hb le_rfl (hDistinct ω hω) (hPositionPath ω hω) (hParticleEq ω hω)
  obtain ⟨M,hM,hTaylor⟩ := exists_shortRangeKernelCauchyComparisonProfile_TaylorOn path left right radius
    hScale.le (Nat.cast_nonneg n) source origin hMesh hDensity hCutoff h₀ hs₁last
  let C₀ := shortRangeComparisonKernelBracketConstant density density (mesh*(n:ℝ)) L peak far
  have hC₀ := shortRangeComparisonKernel_analyticBracket path position r left right radius hScale.le (Nat.cast_nonneg n)
    source origin hMesh hScale.le hDensity hCutoff hNormalize hCount h₀ hSmoothingStart hs₁last hPeak₀ hFar₀
    good core hGrid hCutoffTime hPeak hRigid hFar
  have hCLe : C₀ ≤ C := shortRangeComparisonKernelBracketConstant_le_of_density_bounds hρlo hDensityLo hDensityHi
    (mul_nonneg hMesh (Nat.cast_nonneg n)) hMass hPeak₀
  have hC : 0 < C := hC₀.1.trans_le hCLe
  have hBound (ω : Ω) (hω : ω ∈ good) (u : ℝ) (hu : u ∈ Icc (s₁:ℝ) b) :
      (∀ i, |p.diff u ω i| ≤ C/(u+s₁)) ∧ (∀ i, |p.grad u ω i| ≤ C/((u+s₁)*(u-s₁+s₀))) ∧
        scale*(∑ i, |p.grad u ω i|) ≤ C/(u-s₁+s₀) := by
    have hS : 0 ≤ u+s₁ := add_nonneg (s₁.coe_nonneg.trans hu.1) s₁.coe_nonneg
    have hAge : 0 ≤ u-s₁+s₀ := add_nonneg (sub_nonneg.mpr hu.1) h₀.le
    obtain ⟨hD,hG,hMass⟩ := hC₀.2 ω hω u hu
    exact ⟨fun i => (hD i).trans (div_le_div_of_nonneg_right hCLe hS),
      fun i => (hG i).trans (div_le_div_of_nonneg_right hCLe (mul_nonneg hS hAge)),
      hMass.trans (div_le_div_of_nonneg_right hCLe hAge)⟩
  exact measure_good_shortRangeComparisonEnergyRemainder_uniform_exp_le_of_integrated p ℱ rank hRank hLaw hFresh
    h₀ h₁ h₀₁ hb hScale hVar hC hM hη hn hStartMesh hDiffMeas
    (fun t ht => (hAdapt t ht).1) (fun t ht => (hAdapt t ht).2.1) (fun t ht => (hAdapt t ht).2.2)
    hDrift hAmplitude hParticleMeas good hGood hE (fun ω _ => hTaylor ω)
    (fun ω hω => (hCont ω hω).1) (fun ω hω => (hCont ω hω).2.2) (fun ω hω => (hCont ω hω).2.1) hParticleCont
    (fun ω hω u hu => (hBound ω hω u hu).1) (fun ω hω u hu => (hBound ω hω u hu).2.1)
    (fun ω hω u hu => (hBound ω hω u hu).2.2)

end LevyProbe
