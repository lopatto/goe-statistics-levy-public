module

public import Gaussian.LSYAuxiliaryGOEActualEndpoint
public import Gaussian.LSYAuxiliaryGOEStationaryBand
public import Gaussian.LSYOriginalShiftProfileIdentification
public import Gaussian.LSYPaddedShiftSampling

/-! Select the stationary auxiliary row and the exact common Fourier carrier together. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace LevyProbe

/-- The auxiliary endpoint supplies the original raw shift law, the
common reference pair law, their independence, and the corresponding
stationary row error on the same central band. -/
theorem exists_eventually_lsy_auxiliaryGOE_canonicalRows
    {ω₀ ω₁ D : ℝ} (hω₁ : 0 < ω₁) (hAux : LSYAuxiliaryGOEActualEndpoint ω₀ ω₁ D) :
    let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
    let ωℓ := ω₁+3*εa
    let εobs := εa/8
    0 < εobs ∧
    ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r ≤ 1 ∧ ∀ q : ℝ, 0 ≤ q → q < εobs →
      ∀ᶠ n : ℕ in atTop,
        let N := ((n+1:ℕ):ℝ)
        let M := ((2*n+1:ℕ):ℝ)
        let κ := dysonPaddedEnergyScale n
        let h := M^(ω₁-1)/κ
        let ρ := (semicircleDensity 0).toNNReal
        let cutoff := (M^ωℓ*(M*(ρ:ℝ))⁻¹/κ).toNNReal
        let f := goeShiftRawHeatProfileTest h.toNNReal ρ cutoff (M^(ω₁-1)*M^(εa/4)/κ)
        let a := ∑ j : Fin (n+1), f (lsyGOEClassicalLocation j)
        let ζ₀ (w : UpperEntries (n+1)) := shiftSpectralStatistic f w-a
        let Ω := (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n
        ∃ Q : Measure (DysonPaddedBrownianSamples n), ∃ _hQ : IsProbabilityMeasure Q,
        let P := ((goe (n+1)).prod (goe (n+1))).prod Q
        ∃ (Z : Ω → Fin (n+1) → ℝ) (g : Ω → (Fin (n+1) → ℝ) × ℝ) (ζ : Ω → ℝ) (good : Set Ω),
        HasLaw Z (((goe (n+1)).map ascendingGOEEigenvalue).map (fun d => dysonOUScale h • d)) P ∧
        HasLaw g (lsyFourierNativeReferenceLaw (n+1) h (semicircleDensity 0) 0 f a) P ∧
        HasLaw ζ ((goe (n+1)).map ζ₀) P ∧ IndepFun ζ g P ∧
        MeasurableSet good ∧ P.real goodᶜ ≤ N^(-D) ∧
        (∀ᵐ w ∂P.restrict good, ∀ k : ℕ, ∀ j ∈ goeCentralLabelTuples (n+1) k ⌊N^q⌋₊, ∀ i,
          |N*semicircleDensity 0*(Z w (j i)/dysonOUScale h)-((g w).1 (j i)+(ζ w-(g w).2))| ≤ A*N^(-r)) := by
  intro εa ωℓ εobs
  unfold LSYAuxiliaryGOEActualEndpoint at hAux
  obtain ⟨hObs,hObs₁,C,d,hC,hd,hAux⟩ := hAux
  change 0 < εobs at hObs
  change εobs+ω₁ < 1 at hObs₁
  let r := min d (1-ω₁-εobs)
  obtain ⟨hr,hStation⟩ := eventually_lsy_auxiliaryGOE_stationary_central_row hd hObs₁ hC.le
  have hr₁ : r ≤ 1 := (min_le_right _ _).trans (by linarith only [hObs,hω₁])
  refine ⟨hObs,1+C,r,by positivity,hr,hr₁,fun q hq hqObs => ?_⟩
  filter_upwards [hAux,hStation q hq hqObs] with n hAux hStation
  intro N M κ h ρ cutoff f a ζ₀ Ω
  obtain ⟨hh,Q,hQ,R,good,hMeas,hGood,hTail,_,_,hZ,hRow⟩ := hAux
  let _ : IsProbabilityMeasure Q := hQ
  let P := ((goe (n+1)).prod (goe (n+1))).prod Q
  let t : Icc (0:ℝ) ((1:ℝ≥0):ℝ) := ⟨h,hh⟩
  let Z (w : Ω) := R.nativePath true w t
  let Y (w : Ω) := R.nativePath false w t
  let g (w : Ω) := ((fun j => N*semicircleDensity 0*Y w j),ζ₀ w.1.2)
  let ζ (w : Ω) := ζ₀ w.1.1
  have hρ' : (ρ:ℝ) = semicircleDensity 0 := Real.coe_toNNReal _ (semicircleDensity_nonneg_native 0)
  let v := (M^(ω₁-1)*M^(εa/4)/κ)
  have hf_eq : h*M^(εa/4) = v := by dsimp only [h,v]; ring
  have hN : 0 < N := by dsimp only [N]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hρ : 0 < ρ := by change 0 < (ρ:ℝ); rw [hρ',semicircleDensity_zero]; positivity
  have ht : 0 < h.toNNReal := Real.toNNReal_pos.mpr (div_pos (Real.rpow_pos_of_pos hM _) hκ)
  have hCut : 0 < cutoff := Real.toNNReal_pos.mpr (by positivity)
  have hf : Measurable f := (continuous_goeShiftRawHeatProfileTest ht hρ hCut v).measurable
  obtain ⟨hζ,hG,hInd⟩ := R.hasLaw_indep_lsyFourierNativeCoordinates t (semicircleDensity 0) 0 a a hf
  simp only [sub_zero] at hG hInd
  have hClock : κ*h = M^(ω₁-1) := by dsimp only [h]; exact mul_div_cancel₀ _ hκ.ne'
  obtain ⟨_,_,hTime⟩ := dysonPadded_native_nominal_elapsed_bounds n hω₁.le hClock
  have hω₁₁ : ω₁ ≤ 1 := by linarith only [hObs,hObs₁]
  have hTime' : h ≤ 2*N^(ω₁-1) := hTime.trans (mul_le_mul_of_nonneg_right
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hω₁₁)
    (Real.rpow_nonneg hN.le _))
  refine ⟨Q,hQ,Z,g,ζ,good,hZ,hG,hζ,hInd,hGood,hTail,?_⟩
  filter_upwards [ae_restrict_mem hGood] with w hw
  intro k j hj i
  apply hStation h (semicircleDensity 0) hh.1 hTime' (Z w) (Y w) (ζ w-(g w).2) ?_ k j hj i
  intro i hi
  have hr := hRow w hw i hi
  let f₀ := goeShiftRawHeatProfileTest h.toNNReal ρ cutoff (h*M^(εa/4))
  let a₀ (x : UpperEntries (n+1)) := ∑ j, (f₀ (ascendingGOEEigenvalue x j)-f₀ (lsyGOEClassicalLocation j))
  change |N*(ρ:ℝ)*Z w i-(N*(ρ:ℝ)*Y w i+(a₀ w.1.1-a₀ w.1.2))| ≤ N^(-d) ∧
    |N*(ρ:ℝ)*Z w i| ≤ C*N^εobs at hr
  have hF₀ : f₀ = f := by unfold f₀ f; rw [hf_eq]
  rw [hρ'] at hr
  simpa only [a₀,hF₀,ζ,g,ζ₀,a,sum_lsyShift_classicalCompensated_eq_statistic] using hr

end LevyProbe
