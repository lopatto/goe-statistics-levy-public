module

public import Gaussian.GOEFourierBandAmplitude
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Averaging the same Fourier amplitude on the two original shifted carriers. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

private theorem integral_centralShiftTest_eq_integral_shiftLaw
    {n k : ℕ} (J : Finset (Fin (k+1) ↪ Fin n))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ((Fin n → ℝ) × ℝ)) [IsProbabilityMeasure μ]
    (g : Ω → (Fin n → ℝ) × ℝ) (hg : HasLaw g μ P)
    (z : Ω → ℝ) (hz : AEMeasurable z P) (hInd : IndepFun z g P)
    (s : ℝ) (test : (Fin (k+1) → ℝ) → ℂ) (ht : Continuous test) {C : ℝ} (hC : ∀ x, ‖test x‖ ≤ C) :
    (∫ w, ∑ j ∈ J, test (fun i => (g w).1 (j i)+(s+z w-(g w).2)) ∂P) =
      ∫ y, (∫ v, ∑ j ∈ J, test (fun i => v.1 (j i)+(s+y-v.2)) ∂μ) ∂(P.map z) := by
  let E := (Fin n → ℝ) × ℝ
  let F (p : ℝ × E) := ∑ j ∈ J, test (fun i => p.2.1 (j i)+(s+p.1-p.2.2))
  have hArg (j : Fin (k+1) ↪ Fin n) :
      Continuous (fun p : ℝ × E => fun i => p.2.1 (j i)+(s+p.1-p.2.2)) := by
    apply continuous_pi
    intro i
    exact ((continuous_apply (j i)).comp (continuous_fst.comp continuous_snd)).add
      ((continuous_const.add continuous_fst).sub (continuous_snd.comp continuous_snd))
  have hF : Continuous F := continuous_finsetSum _ fun j _ => ht.comp (hArg j)
  have hBound (p : ℝ × E) : ‖F p‖ ≤ (J.card:ℝ)*C := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun j (_ : j ∈ J) => hC (fun i => p.2.1 (j i)+(s+p.1-p.2.2)))
  let ν := P.map z
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hz).2 inferInstance
  have hi : Integrable F (ν.prod μ) := (integrable_const ((J.card:ℝ)*C)).mono'
    hF.aestronglyMeasurable (ae_of_all _ hBound)
  have hMap : P.map (fun w => (z w,g w)) = ν.prod μ :=
    (hInd.map_prod_eq_prod_map_map hz hg.aemeasurable).trans (by rw [hg.map_eq])
  change (∫ w, F (z w,g w) ∂P) = ∫ y, (∫ v, F (y,v) ∂μ) ∂ν
  rw [← integral_map (hz.prodMk hg.aemeasurable) hF.aestronglyMeasurable,hMap]
  exact integral_prod F hi

/-- A common measured GOE array and GOE shift determine one Fourier
amplitude. On each carrier where the additional shift is independent
of this pair, the ordinary and band-limited tests are the respective
averages of that amplitude against the additional shift's law. -/
theorem exists_shiftFourier_commonAmplitude_of_indepFun
    {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {Q : (Fin (k+1) → ℝ) → ℂ}
    (hQ : ContDiff ℝ ∞ Q) (hC : HasCompactSupport Q) :
    ∃ C ≥ 0, ∃ T : ℕ → ℝ, (∀ m, 0 ≤ T m) ∧ ∀ {n : ℕ}, 0 < n →
      ∀ (μ : Measure ((Fin n → ℝ) × ℝ)) [IsProbabilityMeasure μ],
      let J := goeCentralLabelTuples n k ⌊(n:ℝ)^δ⌋₊
      ∃ q : ℝ → ℂ, Integrable q ∧
        (∫ ξ, ‖q ξ‖) ≤ C*(n:ℝ)^((k+1:ℕ)*δ) ∧
        (∀ m (A : ℝ), 1 ≤ A →
          (∫ ξ in (Icc (-A) A)ᶜ, ‖q ξ‖) ≤ T m*(n:ℝ)^((k+1:ℕ)*δ)/A^m) ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (g : Ω → (Fin n → ℝ) × ℝ) (_hg : HasLaw g μ P)
          (z : Ω → ℝ) (_hz : AEMeasurable z P) (_hInd : IndepFun z g P) (s : ℝ),
        (∫ w, ∑ j ∈ J, Q (fun i => (g w).1 (j i)+(s+z w-(g w).2)) ∂P) =
          (∫ y, shiftFourierEval q (s+y) ∂(P.map z)) ∧
        ∀ χ : ℝ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ ξ, ‖χ ξ‖ ≤ 1) →
          (∫ w, ∑ j ∈ J, goeFourierBandTupleTest Q χ
            (fun i => (g w).1 (j i)+(s+z w-(g w).2)) ∂P) =
          ∫ y, shiftFourierEval (fun ξ => q ξ*χ ξ) (s+y) ∂(P.map z) := by
  obtain ⟨C,hC₀,T,hT,hAmplitude⟩ :=
    exists_shiftFourier_centralLabelAmplitude_with_spectral_tail hδ hQ hC
  obtain ⟨M,hM⟩ := hC.isCompact.exists_bound_of_continuousOn hQ.continuous.continuousOn
  have hBound (v : Fin (k+1) → ℝ) : ‖Q v‖ ≤ max M 0 := by
    by_cases hv : v ∈ tsupport Q
    · exact (hM v hv).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hv,norm_zero]
      exact le_max_right _ _
  refine ⟨C,hC₀,T,hT,?_⟩
  intro n hn μ _ J
  obtain ⟨q,hq,hNorm,hTail,hFull,hBand⟩ := hAmplitude hn μ Prod.fst Prod.snd measurable_fst measurable_snd
  refine ⟨q,hq,hNorm,hTail,?_⟩
  intro Ω _ P _ g hg z hz hInd s
  constructor
  · rw [integral_centralShiftTest_eq_integral_shiftLaw J P μ g hg z hz hInd s Q hQ.continuous hBound]
    exact integral_congr_ae (ae_of_all _ fun y => hFull (s+y))
  · intro χ hχ hχC hRange
    let B := Q ∘ (factorialRelativeCoordinates k).symm
    let H (p : ℝ × (Fin k → ℝ)) := shiftFourierBandEval B χ p.1 p.2
    have hB : ContDiff ℝ ∞ B := hQ.comp (factorialRelativeCoordinates k).symm.contDiff
    have hBC : HasCompactSupport B := hC.comp_homeomorph (factorialRelativeCoordinates k).symm.toHomeomorph
    have hH : Continuous H := continuous_shiftFourierBandEval hB hBC hχ.continuous hχC
    have hCont : Continuous (goeFourierBandTupleTest Q χ) :=
      hH.comp (factorialRelativeCoordinates k).continuous
    obtain ⟨V,_,hV⟩ := exists_norm_shiftFourierBandEval_decay_le hB hBC hχ hχC 0
    have hBound (v : Fin (k+1) → ℝ) : ‖goeFourierBandTupleTest Q χ v‖ ≤ V := by
      let p := factorialRelativeCoordinates k v
      have h := hV p.1 p.2
      change ‖H p‖ ≤ V
      exact (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ 1+|p.1|^(0:ℕ) by simp)).trans h
    rw [integral_centralShiftTest_eq_integral_shiftLaw J P μ g hg z hz hInd s
      (goeFourierBandTupleTest Q χ) hCont hBound]
    exact integral_congr_ae (ae_of_all _ fun y => hBand χ hχ.continuous.measurable hRange (s+y))

end LevyProbe
