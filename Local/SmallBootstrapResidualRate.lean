module

public import Local.SmallBootstrapRates
public import Local.BulkTraceConcentration

/-! Uniform quantitative residual and trace scales in the near-zero rectangle. -/

@[expose] public section
noncomputable section

open Filter Set

namespace LevyProbe

/-- `localsmallalpha`: the original three-term error is eventually smaller than
any fixed fraction of the final power threshold, uniformly above the height floor. -/
theorem eventually_smallBootstrap_residual_at_rate {α δ ε κ K a : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (hδ : 0 < δ) (hδθ : δ < removalComparisonExponent p/2)
    (hδ₁ : δ < 1/2) (hε : ε ≤ δ/2) (hκ : κ < α*δ/4) (hK : 0 < K) (ha : 0 < a) :
    let s := α/2*(1-δ)
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, (n:ℝ)^(δ-1/2) ≤ η →
      K*(Real.log n)^K * (((n:ℝ)*η^2)^(-α/8)+(n:ℝ)^(-removalComparisonExponent p)+
        1/((n:ℝ)^(s/2)*η^(α/2))) ≤ a*(n:ℝ)^(-κ) := by
  intro s
  let L := 3*K
  have hL : 0 < L := by dsimp [L]; positivity
  have hKL : K ≤ L := by dsimp [L]; linarith
  have hLog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (1:ℕ),hLog,eventually_smallBootstrap_log_absorb_at_rate hκ hL ha]
    with n hn hlog hPow
  intro η hη
  have hn₀ : 0 < n := by omega
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  have hLog₁ : 1 ≤ Real.log (n:ℝ) := hlog
  obtain ⟨_,_,hη₀,_,hRate⟩ := smallBootstrap_errorBounds_atCutoff hα p hδ hδθ hδ₁ hε hn₀ hη
  have heq : 1/((n:ℝ)^(s/2)*η^(α/2)) = (n:ℝ)^(-s/2)*η^(-α/2) := by
    rw [one_div,mul_inv_rev,show -s/2 = -(s/2) by ring,show -α/2 = -(α/2) by ring,
      Real.rpow_neg hN.le,Real.rpow_neg hη₀.le,mul_comm]
  rw [heq]
  calc
    _ ≤ K*(Real.log n)^K*(3*(n:ℝ)^(-α*δ/4)) :=
      mul_le_mul_of_nonneg_left hRate (by positivity)
    _ = L*(Real.log n)^K*(n:ℝ)^(-α*δ/4) := by dsimp [L]; ring
    _ ≤ L*(Real.log n)^L*(n:ℝ)^(-α*δ/4) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hLog₁ hKL) hL.le) (by positivity)
    _ ≤ _ := hPow

theorem eventually_smallBootstrap_residual_le {α δ ε K a : ℝ} (hα : α ∈ Ioo 0 2)
    (p : Cutoffs α) (hδ : 0 < δ) (hδθ : δ < removalComparisonExponent p.toRemovalCutoff/2)
    (hδ₁ : δ < 1/2) (hε : ε ≤ δ/2) (hK : 0 < K) (ha : 0 < a) :
    let s := α/2*(1-δ)
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, (n:ℝ)^(δ-1/2) ≤ η →
      K*(Real.log n)^K * (((n:ℝ)*η^2)^(-α/8)+(n:ℝ)^(-removalComparisonExponent p.toRemovalCutoff)+
        1/((n:ℝ)^(s/2)*η^(α/2))) ≤ a*(n:ℝ)^(-α*δ/8) := by
  have hκ : α*δ/8 < α*δ/4 := by nlinarith only [mul_pos hα.1 hδ]
  simpa only [show -(α*δ/8) = -α*δ/8 by ring] using
    eventually_smallBootstrap_residual_at_rate hα p.toRemovalCutoff hδ hδθ hδ₁ hε hκ hK ha

/-- The trace fluctuation is below a half of any power threshold with rate below `δ`. -/
theorem eventually_smallBootstrap_traceDeviation_at_rate {δ κ : ℝ} (hκ : κ < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η → (n : ℝ)^(δ-1/2) ≤ η →
      4*Real.log n/(Real.sqrt n*η) ≤ (1/2)*(n : ℝ)^(-κ) := by
  have hRate : κ < 1/2-(1/2-δ) := by linarith only [hκ]
  simpa only [neg_sub] using eventually_bulk_traceDeviation_le hRate

/-- `localsmallalpha`: the pointwise trace fluctuation also fits inside half
of the final threshold on the small-height corridor. -/
theorem eventually_smallBootstrap_traceDeviation {α δ : ℝ} (hα : α ∈ Ioo 0 2) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η → (n : ℝ)^(δ-1/2) ≤ η →
      4*Real.log n/(Real.sqrt n*η) ≤ (1/2)*(n : ℝ)^(-α*δ/8) := by
  have hRate : α*δ/8 < 1/2-(1/2-δ) := by
    nlinarith only [mul_pos (sub_pos.mpr hα.2) hδ,hδ]
  simpa only [neg_sub,show -(α*δ/8) = -α*δ/8 by ring] using eventually_bulk_traceDeviation_le hRate

end LevyProbe
