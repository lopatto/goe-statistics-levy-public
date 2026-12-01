module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The fixed-energy density matching error has a positive microscopic power. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- `universalityperturbation2`: the local energy-cell error and relative
variance-time error both decay by half the separation of the two time exponents. -/
theorem lsy_freeDensity_matching_error_le_power {N s Δ d A B D K τ ω₀ ω₁ : ℝ}
    (hN : 1 ≤ N) (hω₁ : 0 ≤ ω₁) (hGap : ω₁ < ω₀) (hτ : 0 < τ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hd₀ : 0 ≤ d) (hΔ₀ : 0 ≤ Δ)
    (hd : d ≤ D/N) (hΔ : Δ ≤ K*N^(ω₁-1)) (hs : τ*N^(ω₀-1) ≤ s) :
    let e := (ω₀-ω₁)/2
    (A*d+B*Real.log N*Δ)/s ≤ ((A*D+B*K/e)/τ)*N^(-e) := by
  intro e
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hTime : 0 < N^(ω₀-1) := Real.rpow_pos_of_pos hNp _
  have hτTime : 0 < τ*N^(ω₀-1) := mul_pos hτ hTime
  have he : 0 < e := half_pos (sub_pos.mpr hGap)
  have hLog₀ : 0 ≤ Real.log N := Real.log_nonneg hN
  have hD : 0 ≤ D := by
    have h := (le_div_iff₀ hNp).mp (hd₀.trans hd)
    simpa only [zero_mul] using h
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left (hΔ₀.trans hΔ) (Real.rpow_pos_of_pos hNp _)
  have hNumerator : 0 ≤ A*d+B*Real.log N*Δ := by positivity
  have hSmaller : A*d+B*Real.log N*Δ ≤ A*(D/N)+B*Real.log N*(K*N^(ω₁-1)) :=
    add_le_add (mul_le_mul_of_nonneg_left hd hA)
      (mul_le_mul_of_nonneg_left hΔ (mul_nonneg hB hLog₀))
  have hNTime : N*N^(ω₀-1) = N^ω₀ := calc
    _ = N^(1 : ℝ)*N^(ω₀-1) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hNp, show (1 : ℝ)+(ω₀-1) = ω₀ by ring]
  have hRatio : N^(ω₁-1)/N^(ω₀-1) = N^(ω₁-ω₀) := by
    rw [← Real.rpow_sub hNp, show (ω₁-1)-(ω₀-1) = ω₁-ω₀ by ring]
  have hGrid : A*(D/N)/(τ*N^(ω₀-1)) = (A*D/τ)*N^(-ω₀) := by
    calc
      _ = (A*D/τ)/(N*N^(ω₀-1)) := by field_simp [hτ.ne', hNp.ne', hTime.ne']
      _ = _ := by rw [hNTime, Real.rpow_neg hNp.le, div_eq_mul_inv]
  have hTimeTerm : B*Real.log N*(K*N^(ω₁-1))/(τ*N^(ω₀-1)) =
      (B*K/τ)*(Real.log N*N^(ω₁-ω₀)) := by
    rw [← hRatio]
    field_simp [hτ.ne', hTime.ne']
  have hLog : Real.log N ≤ N^e/e := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNp e)
    rw [Real.log_rpow hNp] at h
    apply (le_div_iff₀ he).mpr
    linarith only [h]
  have hAbsorb : Real.log N*N^(ω₁-ω₀) ≤ N^(-e)/e := by
    calc
      _ ≤ (N^e/e)*N^(ω₁-ω₀) := mul_le_mul_of_nonneg_right hLog (Real.rpow_nonneg hNp.le _)
      _ = _ := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hNp,
          show e+(ω₁-ω₀) = -e by dsimp only [e]; ring]
  have hGridPower : N^(-ω₀) ≤ N^(-e) :=
    Real.rpow_le_rpow_of_exponent_le hN (by dsimp only [e]; linarith only [hω₁,hGap])
  calc
    _ ≤ (A*d+B*Real.log N*Δ)/(τ*N^(ω₀-1)) := div_le_div_of_nonneg_left hNumerator hτTime hs
    _ ≤ (A*(D/N)+B*Real.log N*(K*N^(ω₁-1)))/(τ*N^(ω₀-1)) :=
      div_le_div_of_nonneg_right hSmaller hτTime.le
    _ = (A*D/τ)*N^(-ω₀)+(B*K/τ)*(Real.log N*N^(ω₁-ω₀)) := by rw [add_div, hGrid, hTimeTerm]
    _ ≤ (A*D/τ)*N^(-e)+(B*K/τ)*(N^(-e)/e) :=
      add_le_add (mul_le_mul_of_nonneg_left hGridPower (by positivity))
        (mul_le_mul_of_nonneg_left hAbsorb (by positivity))
    _ = _ := by ring

end LevyProbe
