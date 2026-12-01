module

public import Gaussian.DysonPaddedNativeChartRanks
public import Gaussian.LSYCenteredInterpolationCutoff
public import Gaussian.NativeFreeCDFRankMargins

/-! The original assumptions place the arbitrary deformed rank and the GOE median in genuine common native windows. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The dimension-normalized paired chart uses one macroscopic radius,
yet its two true native center ranks can be completely different. -/
theorem eventually_lsy_padded_nativeRankWindow {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let c := min ((1/A)/Real.pi) (1/(2*Real.pi))
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g t₀ : ℝ),
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      ((n+1:ℕ):ℝ)^δ*g ≤ t₀ → t₀ ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) → ∀ (ht₀ : 0 < t₀) (ix iy : Fin (n+1)),
      iy.val = n/2 → freeClassicalLocation u t₀ ix = 0 →
      let center : Bool → Fin (n+1) := fun b => if b then ix else iy
      let N := ((n+1:ℕ):ℝ)
      let p := if Even (n+1) then (1:ℝ) else 1/2
      ∃ k : ℕ, ∃ lo hi : Bool → Fin (n+1),
        c*N*G/32 ≤ (k:ℝ) ∧ (k:ℝ) ≤ c*N*G/16 ∧
        (∀ b, lo b < center b ∧ center b < hi b ∧
          (lo b:ℝ) = (center b:ℝ)-(k:ℝ) ∧ (hi b:ℝ) = (center b:ℝ)+(k:ℝ)) ∧
        dysonPaddedRank ix (lo true) = dysonPaddedRank iy (lo false) ∧
        dysonPaddedRank ix (hi true) = dysonPaddedRank iy (hi false) ∧
        ((iy:ℝ)+p)/N = 1/2 := by
  intro c
  have hA₀ := zero_lt_one.trans hA
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hc₁ : c ≤ 1/4 := (min_le_right _ _).trans (by
    have h₀ := Real.pi_gt_three
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).2
    linarith only [h₀])
  have hCast : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [(hCast.eventually (eventually_freeDensity_native_first_second_bounds hδ hA)),
    (hCast.eventually (eventually_lsy_symmetricBulkCutoff_budget hc hc₁
      (q:=1/16) (by norm_num) (by norm_num)))] with n hNative hBudget
  intro u G g t₀ hG hG₁ hg hReg hT₀ hT₁ hDiag ht₀ ix iy hIy hCenter center N p
  have hn : 0 < n+1 := Nat.succ_pos _
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hPR : p ∈ Icc (0:ℝ) 1 := by unfold p; split <;> norm_num
  have hGsq := inv_dimension_le_lsy_bulk_sq hn hδ.le hg hT₀ hT₁
  have hB := (hBudget G hG hG₁ hGsq).2
  let F (E : ℝ) := freeBranchCDF (eigenvalue u) ht₀ (E:ℂ)
  have hF (E : ℝ) : F E ∈ Icc (0:ℝ) 1 := freeBranchCDF_real_mem_Icc _ ht₀ E
  have hF0 : F 0 = ((ix:ℝ)+p)/N := by
    have h := freeBranchCDF_freeClassicalLocation hn u ht₀ ix
    rw [hCenter,Complex.ofReal_zero] at h
    exact h
  have hFx (E : ℝ) (he : E ∈ Icc (-(G/2)) (G/2)) :
      HasDerivAt F (freeDensity u t₀ E) E ∧ c ≤ freeDensity u t₀ E := by
    have h := hNative u 0 G g t₀ hG hG₁ hg (regularAt_height_one_of_ten hReg) hT₀ hT₁ hDiag E
      (by simpa only [zero_sub,zero_add,neg_div] using he)
    exact ⟨hasDerivAt_freeBranchCDF_real hn u ht₀ E,(min_le_left _ _).trans h.1⟩
  have hX := density_mul_radius_le_nativeRank_margins hN (show 0 ≤ G/2 by positivity)
    (fun E _ => hF E) hFx hF0
  have hYr : ((iy:ℝ)+p)/N = 1/2 := by
    change ((iy.val:ℝ)+p)/N = 1/2
    rw [hIy,show n/2 = ((n+1-1)/2) by simp]
    exact central_classical_rank_eq_one_half hn
  have hY : (iy:ℝ)+p = N/2 := by
    have h := (div_eq_iff hN.ne').1 hYr
    linarith only [h]
  let R := c*N*G/16
  have hR₀ : 2 ≤ R := by
    change 4 ≤ c*N*(1/16*G) at hB
    dsimp [R]
    linarith only [hB]
  have hRG : 2*R ≤ c*N*(G/2) := by
    have h₀ : 0 ≤ c*N*G := by positivity
    dsimp only [R]
    linarith only [h₀]
  have hYcap : 2*R ≤ N/2 := by
    have h := mul_le_mul hc₁ hG₁ hG.le (by norm_num : (0:ℝ)≤1/4)
    have h' := mul_le_mul_of_nonneg_right h hN.le
    dsimp only [R]
    nlinarith only [h',hN]
  have hRank (b : Bool) :
      2*R ≤ (center b:ℝ)+p ∧ 2*R ≤ N-(center b:ℝ)-p := by
    cases b
    · change 2*R ≤ (iy:ℝ)+p ∧ 2*R ≤ N-(iy:ℝ)-p
      exact ⟨hY.symm ▸ hYcap,by linarith only [hY,hYcap]⟩
    · exact ⟨hRG.trans hX.1,hRG.trans hX.2⟩
  obtain ⟨k,lo,hi,hk,hK,hCut,hLo,hHi⟩ :=
    exists_dysonPaddedNativeChartRanks center hPR.1 hPR.2 hR₀ hRank
  refine ⟨k,lo,hi,?_ ,hK,hCut,hLo,hHi,hYr⟩
  dsimp only [R] at hk
  linarith only [hk]

end LevyProbe
