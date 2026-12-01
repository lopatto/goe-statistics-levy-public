module

public import Gaussian.DysonPaddedClockScales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The original smoothing scales imply the compressed upper pole-window margin.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

/-- The original squared-bulk upper smoothing bound retains a positive
power margin after Appendix C dimension and energy normalization. -/
theorem eventually_dysonPadded_referenceClock_upper {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G t₀ : ℝ),
      t₀ ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 →
      let a := dysonPaddedEnergyScale n
      a*t₀ ≤ ((2*n+1:ℕ):ℝ)^(-(δ/4))*(a*G)^2 := by
  have hCast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hLarge := ((tendsto_rpow_atTop (half_pos hδ)).comp hCast).eventually_ge_atTop (2:ℝ)
  filter_upwards [hLarge] with n hLarge
  intro G t₀ ht₀ a
  let N := ((n+1:ℕ):ℝ)
  let M := ((2*n+1:ℕ):ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hMN : M ≤ N^2 := by
    dsimp [M,N]; push_cast
    nlinarith only [sq_nonneg (n:ℝ)]
  have ha := dysonPaddedEnergyScale_pos n
  have ha₂ : 1/2 ≤ a := (dysonPaddedEnergyScale_bounds n).1
  have hPower : 2*N^(-δ) ≤ N^(-(δ/2)) := by
    have hTimes := mul_le_mul_of_nonneg_right (show 2 ≤ N^(δ/2) from hLarge)
      (Real.rpow_nonneg hN.le (-δ))
    rw [← Real.rpow_add hN,show δ/2 + -δ = -(δ/2) by ring] at hTimes
    exact hTimes
  have hDim := Real.rpow_le_rpow_of_nonpos hM hMN (show -(δ/4) ≤ 0 by linarith)
  have hDimEq : (N^2)^(-(δ/4)) = N^(-(δ/2)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hN.le]
    congr 1
    push_cast
    ring
  rw [hDimEq] at hDim
  have hA : a⁻¹ ≤ 2 := by
    apply (inv_le_comm₀ ha (by norm_num : 0 < (2:ℝ))).2
    norm_num
    exact ha₂
  have hMain := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hA
    (Real.rpow_nonneg hN.le (-δ))).trans (hPower.trans hDim)) (sq_nonneg (a*G))
  calc
    a*t₀ ≤ a*(N^(-δ)*G^2) := mul_le_mul_of_nonneg_left ht₀ ha.le
    _ = (a⁻¹*N^(-δ))*(a*G)^2 := by field_simp [ha.ne']
    _ ≤ _ := hMain

end LevyProbe
