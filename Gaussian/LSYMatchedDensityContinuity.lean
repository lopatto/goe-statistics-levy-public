module

public import Gaussian.LSYVariancePrefactorCorridor
public import Gaussian.LSYNativeEndpointCenterMargin
public import Gaussian.FreeDensityMatchingError
public import Gaussian.GOEMinor
public import Gaussian.LSYCenteredInterpolationCutoff

/-! The true density at the selected classical rank is continuous in the legal startup range. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- The original regular variance assumptions make the actual matched
energy dilation continuous and uniformly bounded throughout the
admissible deterministic startup interval. -/
theorem eventually_lsy_matched_density_continuousOn {δ A ω₁ K Q : ℝ}
    (hδ : 0 < δ) (hA : 1 < A) (hω₁ : 0 < ω₁) (hGap : ω₁ < 2*δ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g t : ℝ),
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      ((n+1:ℕ):ℝ)^δ*g ≤ t → t ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ i₀ : Fin (n+1), |freeClassicalLocation u t i₀| ≤ Q/((n+1:ℕ):ℝ) →
      let N := ((n+1:ℕ):ℝ)
      let J := Icc (t-K*N^(ω₁-1)) t
      let γ (s : ℝ) := freeClassicalLocation u s i₀
      let a (s : ℝ) := freeDensity u s (γ s)/semicircleDensity 0
      ContinuousOn a J ∧
      ∀ s ∈ J, |γ s| ≤ G/8 ∧ a s ∈ Icc (1/A) A := by
  let d := δ/4
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ δ/2 := by unfold d; linarith only [hδ]
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hρ : 0 < semicircleDensity 0 := by rw [semicircleDensity_zero]; positivity
  obtain ⟨CS,CT,hCS,hCT,hMatch⟩ := exists_eventually_abs_matched_freeDensity_sub_le hd hA
  obtain ⟨_,_,hFree⟩ := eventually_freeDensity_and_freeStieltjes_native_bounds hd hA
  have hSucc : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have hCast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hSucc
  have hSmall := ((tendsto_rpow_neg_atTop (half_pos hδ)).comp hCast).eventually_le_const
    (by norm_num : (0:ℝ) < 1/64)
  filter_upwards [hSucc.eventually (eventually_lsy_variance_prefactor_corridor hδ hω₁ hGap hK),
    eventually_lsy_native_endpoint_center_margin (Q:=Q) hδ,hSmall,hSucc.eventually hMatch,hSucc.eventually hFree]
    with n hCorr hMargin hSmall hMatched hFree
  intro u G g t hG hG₁ hg hReg htLo htHi hDiag i₀ hNear N J γ a
  let start := t-K*N^(ω₁-1)
  obtain ⟨hStart,hGScale,hg',hgScale,hEnd,hTimes⟩ := hCorr g G t hG hG₁ hg htLo htHi
  have hN : 0 < N := by unfold N; positivity
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast Nat.succ_pos n
  have hn : 0 < n+1 := Nat.succ_pos n
  let _ : Nonempty (Fin (n+1)) := ⟨⟨0,hn⟩⟩
  have hg₀ : 0 < g := (Real.rpow_pos_of_pos hN _).trans_le hg
  have hReg' := regularAt_height_one_of_ten hReg
  have hLower (s : ℝ) (hs : s ∈ J) : N^d*g ≤ s :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN₁ hd₁) hg₀.le).trans (hTimes s hs).2.2.1
  have hstart : 0 < start := (hTimes start (left_mem_Icc.mpr hStart)).1
  have ht : 0 < t := hstart.trans_le hStart
  have hSmallRoot : Real.sqrt t ≤ G/64 := by
    have h := Real.sqrt_le_sqrt htHi
    have hEq : Real.sqrt (N^(-δ)) = N^(-(δ/2)) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
      congr 1
      ring
    rw [Real.sqrt_mul (Real.rpow_nonneg hN.le _),Real.sqrt_sq hG.le,hEq] at h
    exact h.trans ((mul_le_mul_of_nonneg_right hSmall hG.le).trans_eq (by ring))
  have hNearFinal : |γ t| ≤ G/16 := hNear.trans (hMargin G hG hGScale).1
  have hNearAll (s : ℝ) (hs : s ∈ J) : |γ s| ≤ G/8 := by
    let y := ascendingGOEEigenvalue u i₀
    have hS : |γ s-y| ≤ 2*Real.sqrt s :=
      abs_freeClassicalLocation_sub_initial_le_two_sqrt hn u (hTimes s hs).1 i₀
    have hT : |y-γ t| ≤ 2*Real.sqrt t := by
      simpa only [abs_sub_comm] using abs_freeClassicalLocation_sub_initial_le_two_sqrt hn u ht i₀
    have hMove := (abs_sub_le (γ s) y (γ t)).trans (add_le_add hS hT)
    have hW := abs_sub_le (γ s) (γ t) 0
    rw [sub_zero,sub_zero] at hW
    exact hW.trans (by linarith only [hMove,hNearFinal,hSmallRoot,Real.sqrt_le_sqrt hs.2])
  have hMem (s : ℝ) (hs : s ∈ J) : γ s ∈ Icc (0-G/2) (0+G/2) := by
    obtain ⟨hL,hR⟩ := abs_le.mp (hNearAll s hs)
    exact ⟨by linarith only [hL,hG],by linarith only [hR,hG]⟩
  let ϱ (s : ℝ) := freeDensity u s (γ s)
  let L : ℝ≥0 := ⟨CT*Real.log N/start,div_nonneg
    (mul_nonneg hCT.le (Real.log_nonneg hN₁)) hstart.le⟩
  have hLip : LipschitzOnWith L ϱ J := by
    apply LipschitzOnWith.of_dist_le_mul
    have hOrdered (s : ℝ) (hs : s ∈ J) (v : ℝ) (hv : v ∈ J) (hsv : s ≤ v) :
        dist (ϱ v) (ϱ s) ≤ (L:ℝ)*dist v s := by
      have hRank :
          (∫ z in Iic (γ v), freeDensity u v z) = (∫ z in Iic (γ s), freeDensity u s z) := by
        rw [← freeBranchCDF_eq_integral_Iic_freeDensity hn u (hTimes v hv).1,
          ← freeBranchCDF_eq_integral_Iic_freeDensity hn u (hTimes s hs).1,
          show γ v = freeClassicalLocation u v i₀ from rfl,
          show γ s = freeClassicalLocation u s i₀ from rfl,
          freeBranchCDF_freeClassicalLocation hn,freeBranchCDF_freeClassicalLocation hn]
      have hCompare := hMatched u 0 G g s v hG hG₁ hg' hgScale hReg'
        (hLower s hs) hsv (hv.2.trans hEnd) hDiag
        (γ s) (γ v) (γ v) 0 (hMem s hs) (hMem v hv) (hMem v hv)
        (by rw [sub_self,abs_zero]) hRank
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hsv)]
      refine (hCompare.trans_eq (by rw [mul_zero,zero_add])).trans ?_
      calc
        _ ≤ (CT*Real.log N*(v-s))/start :=
          div_le_div_of_nonneg_left (by positivity) hstart hs.1
        _ = _ := by
          change (CT*Real.log N*(v-s))/start = (CT*Real.log N/start)*(v-s)
          ring
    intro s hs v hv
    rcases le_total s v with h|h
    · rw [dist_comm (ϱ s),dist_comm s]
      exact hOrdered s hs v hv h
    · exact hOrdered v hv s hs h
  refine ⟨hLip.continuousOn.div_const _,fun s hs => ⟨hNearAll s hs,?_⟩⟩
  have hDensity := hFree u 0 G g s hG hG₁ hg' hgScale hReg' (hLower s hs)
    (hs.2.trans hEnd) hDiag (γ s) (hMem s hs)
  unfold a
  rw [semicircleDensity_zero]
  refine ⟨(le_div_iff₀ (by positivity : 0 < 1/Real.pi)).2 ?_,
    (div_le_iff₀ (by positivity : 0 < 1/Real.pi)).2 ?_⟩
  · exact (show (1/A)*(1/Real.pi) = (1/A)/Real.pi by ring).trans_le hDensity.1
  · exact hDensity.2.1.trans_eq (by ring)

end LevyProbe
