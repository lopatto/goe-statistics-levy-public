module

public import Gaussian.DysonPaddedDilation
public import Gaussian.LSYCenteredInterpolationCutoff
public import Gaussian.ShortRangeDuhamelPowerScales

/-! The auxiliary GOE pair uses the exact same observation clock. -/

@[expose] public section

noncomputable section

open Filter

namespace LevyProbe

/-- The auxiliary semicircle reference can use a deterministic smoothing
scale and still share the exact original padded observation horizon. -/
theorem eventually_lsy_auxiliaryGOE_scales {δ β ω₀ ω₁ : ℝ}
    (hδ : 0 < δ) (hω₁ : 0 < ω₁) (hGap : ω₁ < ω₀) (hω₀ : ω₀ < 1)
    (hLow : 2*δ ≤ ω₀) (hUp : 3*δ ≤ 1-ω₀) (hβ : β+δ < 1) :
    let τ := (ω₀-ω₁)/2
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let G := N^(-δ)
      let g := N^(δ-1)
      let t₀ := N^(ω₀-1)
      let T := 9*M^(ω₁-1)/κ
      0 < G ∧ N^δ*g ≤ t₀ ∧ t₀ ≤ N^(-δ)*G^2 ∧ (88*Real.pi)*N^(β-1) ≤ G ∧
      (1/2)*M^(ω₀-1) ≤ κ*t₀ ∧ 0 < T ∧ T ≤ N^(-τ)*t₀ ∧ T ≤ 1/4 ∧
      κ*T = 9*M^(ω₁-1) := by
  intro τ
  have hτ : 0 < τ := half_pos (sub_pos.mpr hGap)
  have hω₁₁ := hGap.trans hω₀
  have hCast : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [hCast.eventually (eventually_shortRangeConstant_le_nat_rpow (88*Real.pi)
      (show 0 < 1-β-δ by linarith only [hβ])),
    hCast.eventually (eventually_shortRangeConstant_le_nat_rpow 18 hτ),
    hCast.eventually (eventually_shortRangeConstant_le_nat_rpow 72 (sub_pos.mpr hω₁₁))]
    with n hGrow hShort hQuarter
  intro N M κ G g t₀ T
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have hM : 0 < M := by unfold M; positivity
  have hNM : N ≤ M := by unfold N M; push_cast; linarith
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hκB := dysonPaddedEnergyScale_bounds n
  have hG : 0 < G := Real.rpow_pos_of_pos hN _
  have ht : 0 < t₀ := Real.rpow_pos_of_pos hN _
  have hGL : N^δ*g ≤ t₀ := by
    unfold g t₀
    rw [← Real.rpow_add hN]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hLow])
  have hGU : t₀ ≤ N^(-δ)*G^2 := by
    unfold t₀ G
    rw [pow_two,← Real.rpow_add hN,← Real.rpow_add hN]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hUp])
  have hGerror : (88*Real.pi)*N^(β-1) ≤ G := by
    have h := mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hN.le (β-1))
    change _ ≤ N^(1-β-δ)*N^(β-1) at h
    rwa [← Real.rpow_add hN,show 1-β-δ+(β-1) = -δ by ring] at h
  have hT₀ : (1/2)*M^(ω₀-1) ≤ κ*t₀ := mul_le_mul hκB.1
    (Real.rpow_le_rpow_of_nonpos hN hNM (sub_nonpos.mpr hω₀.le)) (by positivity) hκ.le
  have hT : 0 < T := by unfold T; positivity
  have hSize : T ≤ 18*N^(ω₁-1) := by
    have hP := Real.rpow_le_rpow_of_nonpos hN hNM (sub_nonpos.mpr hω₁₁.le)
    unfold T
    apply (div_le_iff₀ hκ).mpr
    calc
      _ ≤ 9*N^(ω₁-1) := mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = (18*N^(ω₁-1))*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hκB.1 (by positivity)
  have hTshort : T ≤ N^(-τ)*t₀ := hSize.trans (by
    have h := mul_le_mul_of_nonneg_right hShort (Real.rpow_nonneg hN.le (ω₁-1))
    unfold t₀
    rw [← Real.rpow_add hN] at h ⊢
    have he : τ+(ω₁-1) = -τ+(ω₀-1) := by unfold τ; ring
    rwa [he] at h)
  have hTQuarter : T ≤ 1/4 := hSize.trans (by
    have h := mul_le_mul_of_nonneg_right hQuarter (Real.rpow_nonneg hN.le (ω₁-1))
    change 72*N^(ω₁-1) ≤ N^(1-ω₁)*N^(ω₁-1) at h
    rw [← Real.rpow_add hN,show 1-ω₁+(ω₁-1)=0 by ring,Real.rpow_zero] at h
    linarith only [h])
  refine ⟨hG,hGL,hGU,hGerror,hT₀,hT,hTshort,hTQuarter,?_⟩
  unfold T
  field_simp [hκ.ne']

end LevyProbe
