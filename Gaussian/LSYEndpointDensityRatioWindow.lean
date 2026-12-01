module

public import Gaussian.LSYMatchedDensityContinuity
public import Gaussian.FreeDensityMatchingPower

/-! The endpoint density comparison holds uniformly over the chosen startup interval. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace LevyProbe

/-- The original endpoint density, the earlier matched density and the
final microscopic translation have the same bounds for every admissible
fixed-multiple short split, including the exact padded clock choice. -/
theorem exists_eventually_lsy_endpoint_density_ratio_in_short_window
    {δ A ω₀ ω₁ K Q : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hω₀ : ω₀ ≤ 2*δ)
    (hω₁ : 0 < ω₁) (hGap : ω₁ < ω₀) (hK : 0 ≤ K) (hQ : 0 ≤ Q) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g t : ℝ),
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      ((n+1:ℕ):ℝ)^δ*g ≤ t → t ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ i₀ : Fin (n+1), |freeClassicalLocation u t i₀| ≤ Q/((n+1:ℕ):ℝ) →
      let N := ((n+1:ℕ):ℝ)
      ∀ s ∈ Icc (t-K*N^(ω₁-1)) t,
        let b := freeClassicalLocation u s i₀
        let ρ₀ := freeDensity u s b
        let ρ := freeDensity u t 0
        0 < ρ₀ ∧ 0 < ρ ∧ |ρ/ρ₀-1| ≤ C*N^(-(ω₀-ω₁)/2) ∧
          |N*ρ*freeClassicalLocation u t i₀| ≤ C := by
  let d := δ/4
  let c := (1/A)/Real.pi
  let M := A/Real.pi
  let e := (ω₀-ω₁)/2
  have hd : 0 < d := by unfold d; positivity
  have hd₂ : d ≤ δ/2 := by unfold d; linarith only [hδ]
  have hc : 0 < c := by unfold c; positivity
  have hM : 0 < M := by unfold M; positivity
  have he : 0 < e := half_pos (sub_pos.mpr hGap)
  have hGap' : ω₁ < 2*δ := hGap.trans_le hω₀
  have hρsc : 0 < semicircleDensity 0 := by rw [semicircleDensity_zero]; positivity
  obtain ⟨CS,CT,hCS,hCT,hMatching⟩ := exists_eventually_abs_matched_freeDensity_sub_le hd hA
  obtain ⟨_,_,hDensity⟩ := eventually_freeDensity_and_freeStieltjes_native_bounds hd hA
  let C₀ := (CS*Q+CT*K/e)/(1/2:ℝ)
  let C := C₀/c+M*Q+1
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hC : 0 < C := by unfold C; positivity
  have hSucc : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  refine ⟨C,hC,?_⟩
  filter_upwards [hSucc.eventually hMatching,hSucc.eventually hDensity,
    hSucc.eventually (eventually_lsy_variance_prefactor_corridor hδ hω₁ hGap' hK),
    eventually_lsy_matched_density_continuousOn (Q:=Q) hδ hA hω₁ hGap' hK,
    eventually_lsy_native_endpoint_center_margin (Q:=Q) hδ]
    with n hMatching hDensity hCorr hCont hMargin
  intro u G g t hG hG₁ hg hReg htLo htHi hDiag i₀ hNear N s hs b ρ₀ ρ
  obtain ⟨hLeft,hRadius,hg',hgScale,htUpper,hTimes⟩ := hCorr g G t hG hG₁ hg htLo htHi
  have hBounds := (hCont u G g t hG hG₁ hg hReg htLo htHi hDiag i₀ hNear).2 s hs
  have hn : 0 < n+1 := Nat.succ_pos n
  let _ : Nonempty (Fin (n+1)) := ⟨⟨0,hn⟩⟩
  have hN : 0 < N := by unfold N; positivity
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast Nat.succ_pos n
  have hg₀ : 0 < g := (Real.rpow_pos_of_pos hN (δ-1)).trans_le hg
  obtain ⟨hsPos,_,hsLo,_,hsPow⟩ := hTimes s hs
  have hsLower : N^d*g ≤ s := (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hN₁ hd₂) hg₀.le).trans hsLo
  have ht : 0 < t := hsPos.trans_le hs.2
  have hReg' := regularAt_height_one_of_ten hReg
  let v := freeClassicalLocation u t i₀
  have hb : b ∈ Icc (0-G/2) (0+G/2) := by
    have h := abs_le.mp hBounds.1
    exact ⟨by linarith only [h.1,hG],by linarith only [h.2,hG]⟩
  have hv : v ∈ Icc (0-G/2) (0+G/2) := by
    have h := abs_le.mp (hNear.trans (hMargin G hG hRadius).1)
    exact ⟨by linarith only [h.1,hG],by linarith only [h.2,hG]⟩
  have hZero : (0:ℝ) ∈ Icc (0-G/2) (0+G/2) := ⟨by linarith only [hG],by linarith only [hG]⟩
  have hρ₀L : c ≤ ρ₀ := by
    have hbScale : 1/A ≤ ρ₀/semicircleDensity 0 := hBounds.2.1
    have h := (le_div_iff₀ hρsc).1 hbScale
    rw [semicircleDensity_zero] at h
    exact (show c = (1/A)*(1/Real.pi) by unfold c; ring).trans_le h
  have hρ₀ := hc.trans_le hρ₀L
  have hρBounds := hDensity u 0 G g t hG hG₁ hg' hgScale hReg'
    (hsLower.trans hs.2) htUpper hDiag 0 hZero
  have hρ : 0 < ρ := hc.trans_le hρBounds.1
  have hRank : (∫ z in Iic v, freeDensity u t z) = (∫ z in Iic b, freeDensity u s z) := by
    rw [← freeBranchCDF_eq_integral_Iic_freeDensity hn u ht,
      ← freeBranchCDF_eq_integral_Iic_freeDensity hn u hsPos]
    unfold v b
    rw [freeBranchCDF_freeClassicalLocation hn,freeBranchCDF_freeClassicalLocation hn]
  have hErr := hMatching u 0 G g s t hG hG₁ hg' hgScale hReg' hsLower hs.2 htUpper hDiag b v 0 (Q/N)
    hb hv hZero (by rw [zero_sub,abs_neg]; exact hNear) hRank
  have hPower : (1/2:ℝ)*N^(ω₀-1) ≤ s :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁
      (sub_le_sub_right hω₀ 1)) (by norm_num)).trans hsPow
  have hDelta : t-s ≤ K*N^(ω₁-1) := by linarith only [hs.1]
  have hErr' := hErr.trans
    (lsy_freeDensity_matching_error_le_power (ω₀:=ω₀) (ω₁:=ω₁) hN₁ hω₁.le hGap (by norm_num)
      hCS.le hCT.le (div_nonneg hQ hN.le) (sub_nonneg.mpr hs.2) le_rfl hDelta hPower)
  refine ⟨hρ₀,hρ,?_,?_⟩
  · have hRatio : ρ/ρ₀-1 = (ρ-ρ₀)/ρ₀ := by field_simp [hρ₀.ne']
    rw [hRatio,abs_div,abs_of_pos hρ₀,show -(ω₀-ω₁)/2 = -e by unfold e; ring]
    calc
      _ ≤ (C₀*N^(-e))/c := div_le_div_of_nonneg_left (abs_nonneg _) hc hρ₀L |>.trans
        (div_le_div_of_nonneg_right hErr' hc.le)
      _ = (C₀/c)*N^(-e) := by ring
      _ ≤ C*N^(-e) := by
        exact mul_le_mul_of_nonneg_right (by unfold C; linarith only [mul_nonneg hM.le hQ])
          (Real.rpow_nonneg hN.le _)
  · rw [abs_mul,abs_of_pos (mul_pos hN hρ)]
    calc
      _ ≤ N*ρ*(Q/N) := mul_le_mul_of_nonneg_left hNear (mul_pos hN hρ).le
      _ = ρ*Q := by field_simp [hN.ne']
      _ ≤ M*Q := mul_le_mul_of_nonneg_right hρBounds.2.1 hQ
      _ ≤ C := by unfold C; linarith only [div_nonneg hC₀ hc.le]

end LevyProbe
