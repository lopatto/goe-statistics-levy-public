module

public import Gaussian.ShortRangeComparisonAugmentedFixedRemainder
public import Gaussian.ShortRangeComparisonActualPathData
public import Gaussian.ShortRangeComparisonNativeGrowth
public import Gaussian.ShortRangeComparisonPowerTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The stochastic comparison on an augmented rank Brownian carrier. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal ENNReal

namespace LevyProbe

universe u

/-- The actual compact path prefixes and one physical profile estimate
supply the fixed-end energy noise uniformly in the auxiliary start. -/
theorem exists_eventually_shortRangeComparison_augmented_noise
    {ρlo ρhi peakConstant η : ℝ} (hρlo : 0 < ρlo) (hρhi : 0 ≤ ρhi)
    (hPeak : 0 ≤ peakConstant) (hη : 0 < η) (D : ℝ) :
    ∃ Knoise > 0, ∀ᶠ n : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m) (rank : Fin n → ℝ≥0 → Ω → ℝ)
        (_hRank : ∀ i, IsFilteredPreBrownianReal (dysonAugmentedFiltration P m hm) (rank i) P)
        (_hLaw : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω i => rank i t ω-rank i s ω)
          (Measure.pi fun _ : Fin n => gaussianReal 0 (t-s)) P)
        (_hFresh : ∀ s t : ℝ≥0, s ≤ t → Indep ((dysonAugmentedFiltration P m hm) s)
          (MeasurableSpace.comap (fun ω i => rank i t ω-rank i s ω) inferInstance) P)
        {b : ℝ≥0} (_hB₁ : (b:ℝ) ≤ 1)
        (path : Ω → DysonWindowPath n b) (_hPath : Measurable path)
        (r : ℝ → Ω → Fin n → ℝ)
        (_hParticle : ∀ i, Measurable (fun q : ℝ × Ω => r q.1 q.2 i))
        (_hPrefix : ∀ (t : ℝ≥0) (ht : t ≤ b), Measurable[dysonAugmentedFiltration P m hm t]
          (fun ω => restrictDysonWindowPath (NNReal.coe_le_coe.mpr ht) (path ω)))
        (_hPathAE : ∀ᵐ ω ∂P, path ω ∈ shortRangeDistinctParticlePaths n 0 b)
        (left right ell : ℕ) (source : Fin n) (origin : ℝ)
        {ρ cutoff : ℝ≥0} (_hρ : 0 < ρ) (_hCutoff : 0 < cutoff)
        (_hLo : ρlo ≤ (ρ:ℝ)) (_hHi : (ρ:ℝ) ≤ ρhi)
        {s₀ first s : ℝ} (_h₀ : 0 < s₀) (_h₀₁ : s₀ ≤ first)
        (_hMic : (n:ℝ)⁻¹ ≤ s₀) (_hs : s ∈ Icc first (2*first)) (_hsB : s ≤ (b:ℝ))
        (good : Set Ω) (_hGood : MeasurableSet good) (core : Finset (Fin n)),
        let N := (n:ℝ)
        let G := N^η
        let mesh := (N*(ρ:ℝ))⁻¹
        let position (t : ℝ) (ω : Ω) := extendDysonWindowPath (NNReal.coe_nonneg b) (path ω) t
        let Q := P
        let σ := Real.sqrt (2*N⁻¹)
        let p := shortRangeKernelCauchyComparisonPaths path position r left right ell N⁻¹ N
          source origin mesh ρ cutoff s₀ s
        (∀ ω ∈ good, path ω ∈ shortRangeDistinctParticlePaths n 0 b) →
        (∀ ω ∈ good, ∀ i, ContinuousOn (fun t => r t ω i) (Icc s (b:ℝ))) →
        (∀ ω ∈ good, ∀ u t : ℝ≥0, u ≤ t → t ≤ b → ∀ i,
          position t ω i-position u ω i = σ*(rank i t ω-rank i u ω)+(∫ v in (u:ℝ)..t, r v ω i)) →
        (∀ t ∈ Icc s (b:ℝ), mesh ≤ Real.pi*(ρ:ℝ)*(t-s+s₀) ∧
          (ρ:ℝ)*(t-s+s₀) ≤ (cutoff:ℝ)) →
        (∀ ω ∈ good, ∀ t ∈ Icc s (b:ℝ), ∀ i, p.weight t ω i ≤ peakConstant*G^2/t) →
        (∀ ω ∈ good, ∀ t ∈ Icc s (b:ℝ), ∀ i ∈ core,
          |position t ω i-flatParticleGrid origin mesh i| ≤ Real.pi*(ρ:ℝ)*(t-s+s₀)) →
        (∀ ω ∈ good, ∀ t ∈ Icc s (b:ℝ), ∀ i ∉ core, |p.grad t ω i| ≤ 1) →
        Q (good ∩ {ω | Knoise*G^5/(first*Real.sqrt (N*s₀)) <
          |shortRangeComparisonEnergyRemainder N⁻¹ s p.diff (p.drift N⁻¹ σ) ω b|}) ≤
          ENNReal.ofReal (N^(-D)) := by
  let L := 2*(Real.pi+1)
  let C₀ := shortRangeComparisonKernelBracketConstant ρlo ρhi (1/ρlo) L peakConstant 1
  let Knoise := 1+64*C₀^2
  have hL : 0 ≤ L := by unfold L; positivity
  have hC₀ : 0 ≤ C₀ := by unfold C₀ shortRangeComparisonKernelBracketConstant; positivity
  refine ⟨Knoise,by unfold Knoise; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_shortRangeComparisonEnergy_gaussian_union_le_nat_rpow hη D]
    with n hn hTail
  intro Ω inst P instP m hm rank hRank hLaw hFresh b hB₁ path hPath r hParticle
    hPrefix hPathAE left right ell source origin ρ cutoff hρ hCutoff hLo hHi s₀ first s h₀ h₀₁ hMic hs hsB
    good hGood core N G mesh position Q σ p hDistinct hCont hEq hAge hWeight hRigid hFar
  have hN : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hN₀ := zero_lt_one.trans_le hN
  have hG : 1 ≤ G := Real.one_le_rpow hN hη.le
  have hFirst := h₀.trans_le h₀₁
  have hs₀ := hFirst.trans_le hs.1
  let s' := Real.toNNReal s
  have hS : (s':ℝ) = s := Real.coe_toNNReal _ hs₀.le
  have hS₀ : 0 < s' := Real.toNNReal_pos.mpr hs₀
  have hSb : s' ≤ b := NNReal.coe_le_coe.mp (by rw [hS]; exact hsB)
  have hFirstCount : 1 ≤ N*first := by
    have hInv := hMic.trans h₀₁
    have h := (inv_le_iff_one_le_mul₀ hN₀).mp hInv
    rwa [mul_comm] at h
  have hStartMesh : ((b:ℝ)-s')/N ≤ s₀ := by
    calc
      _ ≤ 1/N := div_le_div_of_nonneg_right (by rw [hS]; linarith only [hB₁,hs₀]) hN₀.le
      _ ≤ _ := by rw [one_div]; exact hMic
  have hPrefixData (t : ℝ≥0) (ht : t ∈ Icc s' b) :=
    shortRangeComparison_actual_prefix_data (dysonAugmentedFiltration P m hm) path hPathAE hPrefix t ht.2
  have hPosition : ∀ t : Icc (0:ℝ) (b:ℝ), position t.val = fun ω => path ω t := by
    intro t
    funext ω
    exact extendDysonWindowPath_of_mem _ (path ω) t.property
  have hGrowth := shortRangeComparison_bracket_constant_le_of_peak_growth (ρlo := ρlo) (ρhi := ρhi)
    (mass := 1/ρlo) (L := L) (P := peakConstant) (peak := peakConstant*G^2) (E := 1) hρlo hρhi
    (by positivity) (by norm_num) (one_le_pow₀ hG) le_rfl
  have hStart₂ : s₀ ≤ 2*(s':ℝ) := by rw [hS]; linarith only [h₀₁,hs.1,hs₀]
  have hFirstS : first ≤ (s':ℝ) := by rw [hS]; exact hs.1
  have hAll := measure_good_shortRangeComparison_augmented_fixed_remainder_le m hm rank hRank hLaw hFresh
    hS₀ hSb path hPath position r
    (fun i => (measurable_pi_apply i).comp (measurable_shortRangeComparison_path_evaluation path hPath)) hParticle
    (fun t ht => (hPrefixData t ht).1) (fun t ω => shortRangeComparisonWindowPrefix t (path ω))
    (fun t ht => (hPrefixData t ht).2.1) (fun t ht => (hPrefixData t ht).2.2)
    left right ell source origin hρ hCutoff hρlo hLo hHi (L := L) (η := η) h₀ hStart₂ hFirst hFirstCount hFirstS
    (by positivity : 0 ≤ peakConstant*G^2) (by norm_num : (0:ℝ) ≤ 1) hC₀ hStartMesh
    good hGood core hDistinct (fun ω _ t => congrFun (hPosition t) ω)
    (by simpa only [hS] using hCont)
  have hClock {t : ℝ} (ht : t ∈ Icc (s':ℝ) (b:ℝ)) : (ρ:ℝ)*(t-(s':ℝ)+s₀) ≤ (cutoff:ℝ) := by
    rw [hS] at ht ⊢
    exact (hAge t ht).2
  have hAge' {t : ℝ} (ht : t ∈ Icc (s':ℝ) (b:ℝ)) : 0 < t-(s':ℝ)+s₀ := by linarith only [ht.1,h₀]
  have hRaw := hAll hGrowth (fun ω hω u t _ hut ht i => hEq ω hω u t hut ht i)
    (fun t ht => by simpa only [hS] using (hAge t (by simpa only [hS] using ht)).1)
    (fun t ht => by
      have h := (div_le_one (show 0 < (cutoff:ℝ) from hCutoff)).mpr (hClock ht)
      unfold L
      have q := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*(Real.pi+1) by positivity)
      have he : 2*(t-(s':ℝ)+s₀)*(ρ:ℝ)/(cutoff:ℝ)*(Real.pi+1) =
          ((ρ:ℝ)*(t-(s':ℝ)+s₀)/(cutoff:ℝ))*(2*(Real.pi+1)) := by simp only [div_eq_mul_inv]; ring
      rw [he]
      simpa only [one_mul] using q)
    (fun ω hw t ht i => by simpa only [hS] using hWeight ω hw t (by simpa only [hS] using ht) i)
    (fun ω hw t ht i hi => by simpa only [hS] using hRigid ω hw t (by simpa only [hS] using ht) i hi)
    (fun ω hw t ht i hi => by
      rw [hS]
      have hsage : 0 < t-s+s₀ := by simpa only [hS] using hAge' ht
      have hAgeUpper : t-s+s₀ ≤ 1 := by
        have htu := ht.2.trans hB₁
        linarith only [h₀₁,hs.1,htu]
      refine (hFar ω hw t (by simpa only [hS] using ht) i hi).trans ?_
      rw [one_div]
      exact (one_le_inv₀ hsage).mpr hAgeUpper)
  have hRaw' : Q (good ∩ {ω | 64*C₀^2*G^5/(first*Real.sqrt (N*s₀)) <
      |shortRangeComparisonEnergyRemainder N⁻¹ s p.diff (p.drift N⁻¹ σ) ω b|}) ≤
      ((n+1:ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(N^(2*η))/2))) := by
    simpa only [hS] using hRaw
  refine (measure_mono ?_).trans (hRaw'.trans hTail)
  intro ω hω
  have hK : 64*C₀^2 ≤ Knoise := by unfold Knoise; linarith
  have hCoeff : 64*C₀^2*G^5/(first*Real.sqrt (N*s₀)) ≤ Knoise*G^5/(first*Real.sqrt (N*s₀)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity)
  exact ⟨hω.1,hCoeff.trans_lt hω.2⟩

end LevyProbe
