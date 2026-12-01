module

public import Gaussian.LSYPaddedOriginalComparisonReduction
public import Gaussian.ShortRangeDuhamelPowerScales

/-! The original total variance leaves room for the exact selected observation horizon. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

/-- The deterministic source data already meet the earlier smoothing
bound and the longer comparison window. The observed endpoint remains
at the exact original elapsed clock. -/
theorem LSYDeterministicComparisonData.eventually_observed_time_reserve
    {d A ω₀ ω₁ τ : ℝ} (hω₀ : ω₀ ≤ 2*d) (hGap : ω₁+τ < 2*d)
    {x : ∀ n, UpperEntries (n+1)} {G g s time E : ℕ → ℝ} {i : ∀ n, Fin (n+1)}
    (hData : LSYDeterministicComparisonData d A ω₁ x G g s time E i) :
    ∀ᶠ n : ℕ in atTop, let N := ((n+1:ℕ):ℝ)
      N^(ω₀-1) ≤ s n ∧ 9*time n ≤ N^(-τ)*s n ∧ time n ∈ Set.Icc (0:ℝ) 1 := by
  have hPower := (tendsto_add_atTop_nat 1).eventually
    (eventually_shortRangeConstant_le_nat_rpow 18 (show 0 < 2*d-τ-ω₁ by linarith only [hGap]))
  unfold LSYDeterministicComparisonData at hData
  filter_upwards [hData,hPower] with n hn hPower
  intro N
  obtain ⟨_,hg,_,_,_,hs,hsLo,_,hsHi,ht,htUp,_⟩ := hn
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast Nat.succ_pos n
  have hN := zero_lt_one.trans_le hN₁
  have hBase : N^(2*d-1) ≤ s n := by
    rw [show 2*d-1 = d+(d-1) by ring,Real.rpow_add hN]
    exact (mul_le_mul_of_nonneg_left hg.1 (Real.rpow_nonneg hN.le _)).trans hsLo
  have hShort : 9*time n ≤ N^(-τ)*s n := by
    have hSmaller := mul_le_mul_of_nonneg_right hPower (Real.rpow_nonneg hN.le (ω₁-1))
    change 18*N^(ω₁-1) ≤ N^(2*d-τ-ω₁)*N^(ω₁-1) at hSmaller
    rw [← Real.rpow_add hN,show 2*d-τ-ω₁+(ω₁-1) = -τ+(2*d-1) by ring,
      Real.rpow_add hN] at hSmaller
    calc
      _ ≤ 9*(2*N^(ω₁-1)) := mul_le_mul_of_nonneg_left htUp (by norm_num)
      _ = 18*N^(ω₁-1) := by ring
      _ ≤ N^(-τ)*N^(2*d-1) := hSmaller
      _ ≤ _ := mul_le_mul_of_nonneg_left hBase (Real.rpow_nonneg hN.le _)
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right hω₀ 1)).trans hBase,hShort,
    ⟨ht.le,by linarith only [hs.le,hsHi]⟩⟩

end LevyProbe
