module

public import Gaussian.LSYAuxiliaryGOEClassicalChart
public import Gaussian.DysonPaddedChartProfile
public import Gaussian.DysonPaddedExactNativeMatch
public import Gaussian.DysonPaddedBroadLower

/-! The common GOE chart retains its exact rank and profile in the padded normalization. -/

@[expose] public section

noncomputable section

open Filter Set

namespace LevyProbe

/-- Both auxiliary starts use the same translated and compressed chart.
The derivative at the selected padded middle uses the enlarged dimension
and the unchanged physical semicircle density. -/
theorem eventually_lsy_auxiliaryGOE_paddedChart :
    let c := 1/(2*Real.pi)
    let C := 1/Real.pi
    let a := c/(32*C)
    let B₁ := 1/c^3
    let B₂ := (3+C)/c^5
    ∀ᶠ n : ℕ in atTop, ∀ G t₀ : ℝ, 0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)⁻¹ ≤ G^2 →
      0 < t₀ → t₀ ≤ 1 →
      let N := ((n+1:ℕ):ℝ)
      let i₀ : Fin (n+1) := ⟨n/2,by omega⟩
      let p := if Even (n+1) then (1:ℝ) else 1/2
      let κ := dysonPaddedEnergyScale n
      let mid := dysonPaddedMiddle n
      ∃ k : ℕ, ∃ lo hi : Fin (n+1), ∃ f : ℝ → ℝ,
        let lo' := dysonPaddedRank i₀ lo
        let hi' := dysonPaddedRank i₀ hi
        let F := dysonPaddedLabel i₀ f
        lo < i₀ ∧ i₀ < hi ∧ lo' < mid ∧ mid < hi' ∧
        (lo':ℝ) = (mid:ℝ)-(k:ℝ) ∧ (hi':ℝ) = (mid:ℝ)+(k:ℝ) ∧
        c*N*G/32 ≤ (k:ℝ) ∧ (k:ℝ) ≤ c*N*G/16 ∧ Continuous f ∧
        (∀ x ∈ Icc (lo:ℝ) (hi:ℝ), |f x| ≤ G/16 ∧ semicircleCumulativeMass (f x) = (x+p)/N) ∧
        (∀ x ∈ Icc (lo':ℝ) (hi':ℝ), |F x| ≤ κ*G/16) ∧
        F (lo':ℝ) ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ F (hi':ℝ) ∧
        LSYMixedInterpolationChartData lo' hi' mid (fun _ => F) (κ*t₀) (1/C) (1/c) B₁ B₂ (semicircleDensity 0) := by
  intro c C a B₁ B₂
  filter_upwards [eventually_lsy_auxiliaryGOE_classicalChart] with n hChart
  intro G t₀ hG hG₁ hSq ht₀ ht₁ N i₀ p κ mid
  obtain ⟨k,lo,hi,f,hLo,hHi,hLoEq,hHiEq,hk,hK,hf,hRank,hLeft,hRight,hNative⟩ := hChart G t₀ hG hG₁ hSq ht₀ ht₁
  let lo' := dysonPaddedRank i₀ lo
  let hi' := dysonPaddedRank i₀ hi
  let F := dysonPaddedLabel i₀ f
  let g (j : ℝ) := j-(n:ℝ)+(i₀:ℝ)
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hmid : dysonPaddedRank i₀ i₀ = mid := dysonPaddedRank_self_eq_middle i₀
  have hLo' : lo' < mid := hmid ▸ (dysonPaddedRank i₀).strictMono hLo
  have hHi' : mid < hi' := hmid ▸ (dysonPaddedRank i₀).strictMono hHi
  have hShift : ((n-i₀.val:ℕ):ℝ) = (n:ℝ)-(i₀:ℝ) := Nat.cast_sub (by have := i₀.isLt; omega)
  have hTranslate (j : ℝ) : g j = j-((n-i₀.val:ℕ):ℝ) := by unfold g; rw [hShift]; ring
  have hgL : g (lo':ℝ) = (lo:ℝ) := by rw [hTranslate]; exact dysonPaddedRank_real_sub i₀ lo
  have hgR : g (hi':ℝ) = (hi:ℝ) := by rw [hTranslate]; exact dysonPaddedRank_real_sub i₀ hi
  have hgM : g (mid:ℝ) = (i₀:ℝ) := by rw [hTranslate,← hmid]; exact dysonPaddedRank_real_sub i₀ i₀
  have hf₀ := hNative.center 0 (left_mem_Icc.mpr zero_le_one)
  have hfD := hNative.chart 0 (left_mem_Icc.mpr zero_le_one)
  have hF (j : ℝ) : F j = κ*f (g j) := rfl
  have hC : Continuous F := by
    change Continuous (fun j => κ*f (j-(n:ℝ)+(i₀:ℝ)))
    exact (hf.comp ((continuous_id.sub continuous_const).add continuous_const)).const_mul κ
  have hWide := mapsTo_dysonPaddedLabel_native i₀ lo hi
  have hFmono : StrictMonoOn F (Icc (lo':ℝ) (hi':ℝ)) := by
    intro i hi' j hj hij
    rw [hF,hF]
    have hg : g i < g j := by unfold g; linarith only [hij]
    exact mul_lt_mul_of_pos_left (hfD.1 (hWide hi') (hWide hj) hg) hκ
  obtain ⟨hReg,hLip,hSlope⟩ := dysonPaddedChart_profile i₀ ht₀ (E:=0) hf₀.2 hfD.2.2 hfD.2.1
  simp only [sub_zero] at hReg hLip hSlope
  have hProfile : (fun j : ℝ => dysonPaddedEnergyScale n*f (j-((n-i₀.val:ℕ):ℝ))) = F := by
    funext j
    rw [hF,hTranslate]
  rw [hProfile] at hReg hSlope
  have hLip' (u : ℝ) (hu : u ∈ Icc (lo':ℝ) (hi':ℝ)) (v : ℝ) (hv : v ∈ Icc (lo':ℝ) (hi':ℝ)) :
      |F u-F v| ≤ ((1/c)/((2*n+1:ℕ):ℝ))*|u-v| := by
    simpa only [← hProfile] using hLip u hu v hv
  have hMidOpen : (mid:ℝ) ∈ Ioo (lo':ℝ) (hi':ℝ) := ⟨by exact_mod_cast hLo',by exact_mod_cast hHi'⟩
  have hF₀ : F (mid:ℝ) = 0 := by rw [hF,hgM,hf₀.1,mul_zero]
  have hD₀ := (hReg (mid:ℝ) hMidOpen).1.hasDerivAt
  change HasDerivAt F (deriv F (mid:ℝ)) (mid:ℝ) at hD₀
  change deriv F (dysonPaddedRank i₀ i₀:ℝ) = _ at hSlope
  rw [hmid] at hSlope
  rw [hSlope] at hD₀
  have hCl : (lo':ℝ) = (mid:ℝ)-(k:ℝ) := by
    unfold g at hgL hgM
    linarith only [hgL,hgM,hLoEq]
  have hCr : (hi':ℝ) = (mid:ℝ)+(k:ℝ) := by
    unfold g at hgR hgM
    linarith only [hgR,hgM,hHiEq]
  refine ⟨k,lo,hi,f,hLo,hHi,hLo',hHi',hCl,hCr,hk,hK,hf,hRank,?_,?_,?_,?_⟩
  · have he : κ*G/16 = κ*(G/16) := by ring
    rw [he]
    exact abs_dysonPaddedLabel_le_of_native i₀ lo hi (fun j hj => (hRank j hj).1)
  · change F (lo':ℝ) ≤ -(a*(κ*G))
    rw [hF,hgL,show -(a*(κ*G)) = κ*(-(a*G)) by ring]
    exact mul_le_mul_of_nonneg_left hLeft hκ.le
  · change a*(κ*G) ≤ F (hi':ℝ)
    rw [hF,hgR,show a*(κ*G) = κ*(a*G) by ring]
    exact mul_le_mul_of_nonneg_left hRight hκ.le
  · exact ⟨hC.comp continuous_snd,fun _ _ => ⟨hF₀,hD₀⟩,fun _ _ => ⟨hFmono,hLip',hReg⟩⟩

end LevyProbe
