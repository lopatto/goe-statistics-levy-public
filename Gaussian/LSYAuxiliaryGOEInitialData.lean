module

public import Gaussian.InterpolationInitialGOEData
public import Gaussian.InterpolationInitialCarrier
public import Gaussian.DysonPaddedMatrixStarts
public import Gaussian.PoissonMassCutoffs

/-! Both independent GOE starting spectra satisfy the actual broad interpolation bounds. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The normalized semicircle has a uniform positive Poisson anchor at its
center down to every positive height. -/
theorem inv_twentyTwoPi_le_im_semicircleSpectralMeasure_center {η : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 11) :
    1/(22*Real.pi) ≤ (spectralMeasureStieltjes semicircleSpectralMeasure ⟨0,η⟩).im := by
  let r := η/11
  have hr : 0 < r := div_pos hη (by norm_num)
  have hr₁ : r ≤ 1 := (div_le_one (by norm_num : (0:ℝ)<11)).mpr hη₁
  have hrη : r ≤ η := by unfold r; linarith only [hη,show η/11 = (1/11:ℝ)*η by ring]
  have hMass : r/Real.pi ≤ semicircleSpectralMeasure.real (Icc (-r) r) := by
    rw [semicircleSpectralMeasure_real_apply measurableSet_Icc]
    have hRange (x : ℝ) (hx : x ∈ Icc (-r) r) : 1/(2*Real.pi) ≤ semicircleDensity x :=
      semicircleDensity_lower_of_abs_le_one ((abs_le.mpr hx).trans hr₁)
    have h := setIntegral_mono_on (μ:=volume) (integrableOn_const (C:=1/(2*Real.pi))
      (hs:=by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      integrable_semicircleDensity_native.integrableOn measurableSet_Icc hRange
    refine le_trans ?_ h
    apply le_of_eq
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (by linarith only [hr])]
    field_simp [Real.pi_ne_zero] <;> ring
  have hInv : 1/(2*η) ≤ η/(r^2+η^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := pow_le_pow_left₀ hr.le hrη 2
    nlinarith only [h]
  have hPoisson := measureReal_ball_mul_poissonFloor_le_im_spectralMeasureStieltjes
    semicircleSpectralMeasure (E:=0) hη hr.le
  rw [zero_sub,zero_add] at hPoisson
  refine le_trans ?_ ((mul_le_mul hMass hInv (by positivity) (measureReal_nonneg)).trans hPoisson)
  apply le_of_eq
  unfold r
  field_simp [hη.ne',Real.pi_ne_zero] <;> ring

/-- A single measured event for the independent two GOE starts has the
exact curved rank match, upper Poisson bound, positive lower Poisson
anchor, and global coarseness. -/
theorem exists_eventually_lsy_auxiliaryGOE_initialPairData
    {β D : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let P := (goe (n+1)).prod (goe (n+1))
      ∃ good : Set (UpperEntries (n+1) × UpperEntries (n+1)), MeasurableSet good ∧
        P.real goodᶜ ≤ N^(-D) ∧ ∀ w ∈ good, ∀ b : Bool,
          let v := dysonPaddedMatrixStarts b w
          (∀ (i : Fin (n+1)) γ p, |γ| ≤ 1/2 → p ∈ Icc (0:ℝ) 1 → semicircleCumulativeMass γ = ((i:ℝ)+p)/N →
            |v i-γ| ≤ N^(β-1)) ∧
          (∀ z : ℂ, N^(β-1) ≤ z.im → (stieltjesVector v z).im ≤ 3) ∧
          (∀ η ∈ Icc ((88*Real.pi)*N^(β-1)) 11,
            1/(44*Real.pi) ≤ (stieltjesVector v ⟨0,η⟩).im) ∧
          (∀ i : Fin (n+1), |v i| ≤ C*(|(i:ℝ)-((n/2:ℕ):ℝ)|/N+N^(β-1))) ∧
          ∀ i, |v i| ≤ 2*C := by
  let D' := D+2
  obtain ⟨C,hC,hGOE⟩ := exists_eventually_goe_initialInterpolationData hβ hβ₁ (D:=D')
  refine ⟨C,hC,?_⟩
  have hNat : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [hNat.eventually hGOE,
    hNat.eventually (eventually_exists_goe_empiricalSpectralMeasure_CDF_discrepancy_le hβ D'),
    eventually_ge_atTop (1:ℕ)] with n hGOE hCDF hn
  intro N P
  obtain ⟨B,hB,hTailB,hBData⟩ := hGOE
  obtain ⟨F,hF,hTailF,hFData⟩ := hCDF
  let S := B ∩ F
  have hS : MeasurableSet S := hB.inter hF
  let good := Set.prod S S
  have h₁ : MeasurePreserving (Prod.fst : UpperEntries (n+1) × UpperEntries (n+1) → UpperEntries (n+1)) P (goe (n+1)) :=
    measurePreserving_fst
  have h₂ : MeasurePreserving (Prod.snd : UpperEntries (n+1) × UpperEntries (n+1) → UpperEntries (n+1)) P (goe (n+1)) :=
    measurePreserving_snd
  have hN₂ : 2 ≤ N := by unfold N; exact_mod_cast (show 2 ≤ n+1 by omega)
  have hN : 0 < N := by linarith only [hN₂]
  have hN₁ : 1 ≤ N := by linarith only [hN₂]
  have hTailS : (goe (n+1)).real Sᶜ ≤ N^(-D')+N^(-D') := by
    unfold S
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add hTailB hTailF)
  have hGoodTail := measureReal_joint_start_failure_le_of_hasLaw h₁.hasLaw h₂.hasLaw hS hS
  change P.real goodᶜ ≤ _ at hGoodTail
  refine ⟨good,hS.prod hS,hGoodTail.trans ((add_le_add hTailS hTailS).trans ?_),?_⟩
  · have he : N^(-D') = N^(-D)/N^2 := by
      unfold D'
      rw [show -(D+2) = -D-2 by ring,Real.rpow_sub hN,Real.rpow_two]
    rw [he,← add_div,← add_div,div_le_iff₀ (sq_pos_of_pos hN)]
    have hSq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hN₂ 2
    nlinarith only [mul_le_mul_of_nonneg_right hSq (Real.rpow_nonneg hN.le (-D))]
  have hData (M : UpperEntries (n+1)) (hM : M ∈ S) := hBData M hM.1
  have hLower (M : UpperEntries (n+1)) (hM : M ∈ S) {η : ℝ}
      (hη : η ∈ Icc ((88*Real.pi)*N^(β-1)) 11) :
      1/(44*Real.pi) ≤ (stieltjesVector (ascendingGOEEigenvalue M) ⟨0,η⟩).im := by
    have hη₀ := (mul_pos (by positivity : 0 < 88*Real.pi) (Real.rpow_pos_of_pos hN (β-1))).trans_le hη.1
    have hDiff := abs_im_stieltjesVector_ascending_sub_semicircle_le (Nat.succ_pos n) M (hFData M hM.2)
      (show 0 < (⟨0,η⟩:ℂ).im from hη₀)
    have hErr : 2*N^(β-1)/η ≤ 1/(44*Real.pi) := by
      refine (div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by positivity : 0 < 88*Real.pi) (Real.rpow_pos_of_pos hN (β-1))) hη.1).trans_eq ?_
      field_simp [Real.pi_ne_zero,(Real.rpow_pos_of_pos hN (β-1)).ne'] <;> ring
    have hAnch := inv_twentyTwoPi_le_im_semicircleSpectralMeasure_center hη₀ hη.2
    have hK : 1/(22*Real.pi) = 2*(1/(44*Real.pi)) := by ring
    rw [hK] at hAnch
    have hDiff' : |(stieltjesVector (ascendingGOEEigenvalue M) ⟨0,η⟩).im-
      (spectralMeasureStieltjes semicircleSpectralMeasure ⟨0,η⟩).im| ≤ 1/(44*Real.pi) := hDiff.trans hErr
    linarith only [(abs_le.mp hDiff').1,hAnch]
  have hPower : N^(β-1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (sub_nonpos.mpr hβ₁.le)
  have hCap (M : UpperEntries (n+1)) (hM : M ∈ S) (i : Fin (n+1)) : |ascendingGOEEigenvalue M i| ≤ 2*C := by
    have hi : (i:ℝ) ≤ N := by unfold N; exact_mod_cast i.isLt.le
    have hm : ((n/2:ℕ):ℝ) ≤ N := by unfold N; exact_mod_cast (show n/2 ≤ n+1 by omega)
    have hi₀ : 0 ≤ (i:ℝ) := by positivity
    have hm₀ : 0 ≤ ((n/2:ℕ):ℝ) := by positivity
    have hRank : |(i:ℝ)-((n/2:ℕ):ℝ)|/N ≤ 1 := (div_le_one hN).mpr <|
      abs_le.mpr ⟨by linarith only [hi₀,hm],by linarith only [hi,hm₀]⟩
    have hEnv := (hData M hM).2.2 i
    simp only [Nat.add_sub_cancel] at hEnv
    exact hEnv.trans ((mul_le_mul_of_nonneg_left (add_le_add hRank hPower) hC.le).trans_eq (by ring))
  intro w hw b
  cases b
  · exact ⟨(hData w.2 hw.2).1,(hData w.2 hw.2).2.1,fun _ hη => hLower w.2 hw.2 hη,
      by simpa [N,dysonPaddedMatrixStarts] using (hData w.2 hw.2).2.2,hCap w.2 hw.2⟩
  · exact ⟨(hData w.1 hw.1).1,(hData w.1 hw.1).2.1,fun _ hη => hLower w.1 hw.1 hη,
      by simpa [N,dysonPaddedMatrixStarts] using (hData w.1 hw.1).2.2,hCap w.1 hw.1⟩

end LevyProbe
