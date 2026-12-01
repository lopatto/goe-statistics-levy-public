module

public import Gaussian.LSYPaddedOriginalCanonicalFactorial
public import Gaussian.LSYOriginalObservedTimeReserve
public import Gaussian.LSYExactPaddedComparisonCarrier
public import Gaussian.LSYFourierNativeReferenceLaw

/-! The original sequence has the genuine joint law for the canonical Fourier observation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology BigOperators

namespace LevyProbe

/-- Each admissible original sequence yields the exact two native Fourier
coordinates on its physical comparison carrier. The approximation rate
is fixed before choosing the smaller canonical label band. -/
theorem exists_eventually_lsy_originalSequence_fourierObservation
    {d A τ D ω₀ ω₁ S B : ℝ} (hd : 0 < d) (hA : 1 < A) (hτ : 0 < τ)
    (hD : 0 ≤ D) (hω₀ : ω₀ ≤ min 1 (2*d)) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/3)
    (hWindow : ω₁+τ < 2*d)
    {x : ∀ n, UpperEntries (n+1)} {G g s time E : ℕ → ℝ} {ix : ∀ n, Fin (n+1)}
    (hData : LSYDeterministicComparisonData d A ω₁ x G g s time E ix)
    {k : ℕ} {L : ℝ≥0} {F : (Fin (k+1) → ℝ) → ℝ}
    (hLip : LipschitzWith L F) (hB : ∀ v, ‖F v‖ ≤ B)
    (hSupport : ∀ v j, S < |v j| → F v = 0) :
    let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
    let ωℓ := ω₁+3*εa
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∀ q : ℝ, 0 < q → q ≤ min d (ω₁/2) →
      ∀ᶠ n : ℕ in atTop,
        let N := ((n+1:ℕ):ℝ)
        let M := ((2*n+1:ℕ):ℝ)
        let κ := dysonPaddedEnergyScale n
        let ρ := (semicircleDensity 0).toNNReal
        let jump := ((M^ωℓ*(M*(ρ:ℝ))⁻¹)/κ).toNNReal
        let f := goeShiftRawHeatProfileTest (time n).toNNReal ρ jump (time n*M^(εa/4))
        let aX := ∑ j : Fin (n+1), f (freeClassicalLocation (x n) (s n) j)
        let aY := ∑ j : Fin (n+1), f (lsyGOEClassicalLocation j)
        let P := (gaussianFrom (x n) (s n)).prod (goe (n+1))
        let Ω := (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n
        let center := lsyPaddedComparisonCenters (ix n)
        let outer := 2*N^(max (A+3) 5+200)
        let gap := N^5
        ∃ ht : time n ∈ Icc (0:ℝ) ((1:ℝ≥0):ℝ),
        ∃ Q : Measure (DysonPaddedBrownianSamples n), ∃ _hQ : IsProbabilityMeasure Q,
        ∃ R : DysonPaddedPairWindow P Q 1 center outer gap dysonPaddedMatrixStarts,
          let t : Icc (0:ℝ) ((1:ℝ≥0):ℝ) := ⟨time n,ht⟩
          let ζ (w : Ω) := shiftSpectralStatistic f w.1.1-aX
          let v (w : Ω) := ((fun j => N*semicircleDensity 0*R.nativePath false w t j),
            shiftSpectralStatistic f w.1.2-aY)
          HasLaw ζ ((gaussianFrom (x n) (s n)).map (fun a => shiftSpectralStatistic f a-aX)) (P.prod Q) ∧
          HasLaw v (lsyFourierNativeReferenceLaw (n+1) (time n) (semicircleDensity 0) 0 f aY) (P.prod Q) ∧
          IndepFun ζ v (P.prod Q) ∧
          ‖factorialTest (gaussianFrom (x n) (s n+time n)) (E n) (semicircleDensity 0) F-
            (∫ w, ∑ j ∈ goeCentralLabelTuples (n+1) k ⌊N^q⌋₊,
              F (fun i => (v w).1 (j i)+ζ w-(v w).2) ∂(P.prod Q))‖ ≤
            3^(k+1)*(L:ℝ)*C*N^(q*((k+1:ℕ):ℝ)-θ)+28*B*N^(((k+1:ℕ):ℝ)-D) := by
  intro εa ωℓ
  let ε := εa/4
  let ρ := (semicircleDensity 0).toNNReal
  have hρ' : (ρ:ℝ) = semicircleDensity 0 := Real.coe_toNNReal _ (semicircleDensity_nonneg_native 0)
  have hρ : 0 < ρ := by
    change 0 < (ρ:ℝ)
    rw [hρ',semicircleDensity_zero]
    positivity
  have hGap : ω₁ < ω₀/2 := by linarith only [hω₁,hSep]
  have hεa : 0 < εa := lt_min (by positivity) (div_pos (sub_pos.mpr hGap) (by norm_num))
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hℓ : ω₁ < ωℓ := by unfold ωℓ; linarith only [hεa]
  have hReserve := hData.eventually_observed_time_reserve (hω₀.trans (min_le_right _ _)) hWindow
  have hClock := eventually_lsy_padded_native_label_primitive_clock hρ hω₁.le hℓ hε
  have hCanon := exists_eventually_lsy_padded_originalCanonicalFactorial
    hd hA hτ hD hω₀ hω₁ hSep hLip hB hSupport
  unfold LSYPaddedOriginalCanonicalFactorial at hCanon
  obtain ⟨θ,C,hθ,hC,hCanon⟩ := hCanon
  refine ⟨θ,C,hθ,hC,?_⟩
  intro q hq hqUp
  unfold LSYDeterministicComparisonData at hData
  filter_upwards [hData,hReserve,hClock,hCanon q hq hqUp] with n hData hReserve hClock hCanon
  intro N M κ ρ₀ jump f aX aY P Ω center outer gap
  obtain ⟨hG,hg,hReg,hNorm,hDiag,hs,hsLo,htUpper,htTotal,ht,hTimeUpper,htExact,hIx,hDensity,hEnd,hNear,hEnergy⟩ := hData
  obtain ⟨hsBase,htShort,htMem⟩ := hReserve
  let t : Icc (0:ℝ) ((1:ℝ≥0):ℝ) := ⟨time n,htMem⟩
  let u : ℝ≥0 := ⟨s n,hs.le⟩
  have hu : (u:ℝ) = s n := rfl
  obtain ⟨Q,hQ,R,_,_,_,_⟩ := exists_lsy_padded_endpoint_carrier_at_nominal_clock (B:=A) (ω:=ω₁)
    (x n) center hs htTotal rfl ht htExact
  let _ : IsProbabilityMeasure Q := hQ
  let _ : IsProbabilityMeasure (gaussianFrom (x n) (s n)) := gaussianFrom_probability _ _
  let ζ (w : Ω) := shiftSpectralStatistic f w.1.1-aX
  let v (w : Ω) := ((fun j => N*semicircleDensity 0*R.nativePath false w t j),
    shiftSpectralStatistic f w.1.2-aY)
  let t₁ := M^(ω₁-1)
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have ht' : t₁/κ = time n := (div_eq_iff hκ.ne').2 (by
    rw [mul_comm]
    exact htExact.symm)
  have hRadius : t₁*M^ε/κ = time n*M^ε := by
    calc
      _ = (t₁/κ)*M^ε := by ring
      _ = _ := by rw [ht']
  have hTime : 0 < (time n).toNNReal := Real.toNNReal_pos.mpr ht
  have hCut : (time n).toNNReal ≤ jump := by
    have h := hClock.2.1
    change (t₁/κ).toNNReal ≤ jump at h
    rwa [ht'] at h
  have hf : Measurable f := (continuous_goeShiftRawHeatProfileTest hTime hρ (hTime.trans_le hCut) _).measurable
  have hRef := R.hasLaw_indep_lsyFourierNativeCoordinates t (semicircleDensity 0) 0 aX aY hf
  have hsUpper : (u:ℝ) ≤ N^(-d)*(G n)^2 := by rw [hu]; linarith only [htUpper,ht.le]
  have hOrig := hCanon (x n) (G n) (g n) u hG.1 hG.2 hg.1 hReg hsLo hsUpper hsBase hDiag
    (ix n) hIx hDensity R t htExact htShort htUpper
  let J := goeCentralLabelTuples (n+1) k ⌊N^q⌋₊
  let F₀ := goeShiftRawHeatProfileTest (t₁/κ).toNNReal ρ jump (t₁*M^ε/κ)
  have hfEq : F₀ = f := by
    change goeShiftRawHeatProfileTest (t₁/κ).toNNReal ρ jump (t₁*M^ε/κ) =
      goeShiftRawHeatProfileTest (time n).toNNReal ρ jump (time n*M^ε)
    rw [ht',hRadius]
  let ζx' (w : UpperEntries (n+1)) := ∑ j : Fin (n+1),
    (F₀ (ascendingGOEEigenvalue w j)-F₀ (freeClassicalLocation (x n) (s n) j))
  let ζy' (w : UpperEntries (n+1)) := ∑ j : Fin (n+1),
    (F₀ (ascendingGOEEigenvalue w j)-F₀ (lsyGOEClassicalLocation j))
  have hXEq (w : UpperEntries (n+1)) : ζx' w = shiftSpectralStatistic f w-aX := by
    unfold ζx' aX
    rw [hfEq,Finset.sum_sub_distrib,shiftSpectralStatistic_eq_sum_ascending]
  have hYEq (w : UpperEntries (n+1)) : ζy' w = shiftSpectralStatistic f w-aY := by
    unfold ζy' aY
    rw [hfEq,Finset.sum_sub_distrib,shiftSpectralStatistic_eq_sum_ascending]
  change ‖factorialTest (gaussianFrom (x n) (s n+time n))
      (freeClassicalLocation (x n) (s n+time n) (ix n)) (ρ:ℝ) F-
    (∫ w, ∑ j ∈ J, F (fun i => N*(ρ:ℝ)*R.nativePath false w t (j i)+ζx' w.1.1-ζy' w.1.2)
      ∂(P.prod Q))‖ ≤ _ at hOrig
  have hRef' : HasLaw ζ ((gaussianFrom (x n) (s n)).map (fun a => shiftSpectralStatistic f a-aX)) (P.prod Q) ∧
      HasLaw v (lsyFourierNativeReferenceLaw (n+1) (time n) (semicircleDensity 0) 0 f aY) (P.prod Q) ∧
      IndepFun ζ v (P.prod Q) := by simpa only [ζ,v,sub_zero] using hRef
  refine ⟨htMem,Q,hQ,R,hRef'.1,hRef'.2.1,hRef'.2.2,?_⟩
  have hxFun : ζx' = (fun w => shiftSpectralStatistic f w-aX) := funext hXEq
  have hyFun : ζy' = (fun w => shiftSpectralStatistic f w-aY) := funext hYEq
  rw [hEnd,hρ',hxFun,hyFun] at hOrig
  exact hOrig

end LevyProbe
