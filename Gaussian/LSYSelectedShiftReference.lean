module

public import Gaussian.LSYMixedInterpolationChartData
public import Gaussian.SecondDerivativeTaylorBound

/-! The actual matched classical charts agree with the unfolded label grid. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The first derivative at the common center is exactly (1/(Nρ)).
The actual chart at every interpolation label differs from its unfolded
linear approximation by its source quadratic remainder. -/
theorem abs_unfolded_lsyChart_sub_rankGrid_le {n : ℕ} {lo hi i₀ : Fin n}
    {ψ : ℝ → ℝ → ℝ} {t₀ l L B₁ B₂ ρ α : ℝ}
    (hChart : LSYMixedInterpolationChartData lo hi i₀ ψ t₀ l L B₁ B₂ ρ)
    (hα : α ∈ Icc (0:ℝ) 1) (hρ : 0 < ρ) (ht₀ : 0 < t₀) (hB₁ : 0 ≤ B₁)
    (hCenter : (i₀:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ)) {x : ℝ}
    (hx : x ∈ Ioo (lo:ℝ) (hi:ℝ)) :
    |ρ*ψ α x-(x-(i₀:ℝ))/(n:ℝ)| ≤
      (ρ*B₁/((n:ℝ)^2*t₀))*|x-(i₀:ℝ)|^2 := by
  let E := (i₀:ℝ)
  let N := (n:ℝ)
  let C := B₁/(N^2*t₀)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i₀.isLt)
  have hE : E ∈ Icc (min E x) (max E x) := ⟨min_le_left _ _,le_max_left _ _⟩
  have hx' : x ∈ Icc (min E x) (max E x) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hWithin (y : ℝ) (hy : y ∈ Icc (min E x) (max E x)) : y ∈ Ioo (lo:ℝ) (hi:ℝ) :=
    ⟨(lt_min hCenter.1 hx.1).trans_le hy.1,hy.2.trans_lt (max_lt hCenter.2 hx.2)⟩
  have hD (y : ℝ) (hy : y ∈ Icc (min E x) (max E x)) :=
    (hChart.chart α hα).2.2 y (hWithin y hy)
  have hTaylor := abs_sub_linear_le_mul_sq_of_second_derivative hE hx'
    (show 0 ≤ C by unfold C; positivity) (fun y hy => (hD y hy).1.hasDerivAt)
    (fun y hy => (hD y hy).2.1.hasDerivAt) (fun y hy => (hD y hy).2.2.2.2.1)
  have hZero : ψ α E = 0 := (hChart.center α hα).1
  have hSlope : deriv (ψ α) E = (N*ρ)⁻¹ := (hChart.center α hα).2.deriv
  rw [hZero,sub_zero,hSlope] at hTaylor
  have hUnfold : ρ*(ψ α x-(N*ρ)⁻¹*(x-E)) = ρ*ψ α x-(x-E)/N := by
    field_simp [hN.ne',hρ.ne'] <;> ring
  change |ρ*ψ α x-(x-E)/N| ≤ _
  rw [← hUnfold,abs_mul,abs_of_pos hρ]
  exact (mul_le_mul_of_nonneg_left hTaylor hρ.le).trans_eq (by unfold C N E; ring)

/-- In an original near rank window, the actual classical chart error
after unfolding is (O(N^{-1-(ω₀-2w)})). The exponent uses the actual
smoothing clock and does not depend on a stochastic pairing estimate. -/
theorem abs_unfolded_lsyChart_sub_rankGrid_le_source_power {n : ℕ} {lo hi i₀ : Fin n}
    {ψ : ℝ → ℝ → ℝ} {t₀ l L B₁ B₂ ρ α ω₀ w τ D : ℝ}
    (hChart : LSYMixedInterpolationChartData lo hi i₀ ψ t₀ l L B₁ B₂ ρ)
    (hα : α ∈ Icc (0:ℝ) 1) (hρ : 0 < ρ) (hB₁ : 0 ≤ B₁) (hτ : 0 < τ) (hD : 0 ≤ D)
    (hClock : τ*(n:ℝ)^(ω₀-1) ≤ t₀)
    (hCenter : (i₀:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ)) {x : ℝ}
    (hx : x ∈ Ioo (lo:ℝ) (hi:ℝ)) (hNear : |x-(i₀:ℝ)| ≤ D*(n:ℝ)^w) :
    |ρ*ψ α x-(x-(i₀:ℝ))/(n:ℝ)| ≤
      (ρ*B₁*D^2/τ)*(n:ℝ)^(-1-(ω₀-2*w)) := by
  let N := (n:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i₀.isLt)
  have ht₀ : 0 < t₀ := (mul_pos hτ (Real.rpow_pos_of_pos hN _)).trans_le hClock
  have hDen : τ*N^ω₀ ≤ N*t₀ := by
    have h := mul_le_mul_of_nonneg_left hClock hN.le
    refine le_trans (le_of_eq ?_) h
    rw [Real.rpow_sub hN,Real.rpow_one]
    field_simp
  have hPower : (N^w)^2 = N^(2*w) := by
    rw [← Real.rpow_natCast (N^w) 2,← Real.rpow_mul hN.le]
    congr 1
    push_cast
    ring
  have hSq : |x-(i₀:ℝ)|^2 ≤ D^2*N^(2*w) := by
    exact (pow_le_pow_left₀ (abs_nonneg _) hNear 2).trans_eq (by rw [mul_pow,hPower])
  refine (abs_unfolded_lsyChart_sub_rankGrid_le hChart hα hρ ht₀ hB₁ hCenter hx).trans ?_
  calc
    _ ≤ (ρ*B₁/(N^2*t₀))*(D^2*N^(2*w)) := mul_le_mul_of_nonneg_left hSq (by positivity)
    _ = (ρ*B₁*D^2*N^(2*w)/N)/(N*t₀) := by field_simp [hN.ne',ht₀.ne'] <;> ring
    _ ≤ (ρ*B₁*D^2*N^(2*w)/N)/(τ*N^ω₀) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hτ (Real.rpow_pos_of_pos hN _)) hDen
    _ = (ρ*B₁*D^2/τ)*((N^(2*w)/N^ω₀)/N^(1:ℝ)) := by rw [Real.rpow_one]; field_simp [hN.ne',hτ.ne'] <;> ring
    _ = _ := by rw [← Real.rpow_sub hN,← Real.rpow_sub hN]; congr 2; ring

end LevyProbe
