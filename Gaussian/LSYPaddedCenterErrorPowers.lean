module

public import Gaussian.DysonPaddedDilation
public import Gaussian.InterpolationCenterScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Native microscopic height and endpoint-error powers after padding.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter Topology

namespace LevyProbe

private theorem lsy_padded_native_varianceScale {n : ℕ} {t₀ τ ω₀ : ℝ}
    (hτ : 0 < τ) (ht₀ : τ*((n+1:ℕ):ℝ)^(ω₀-1) ≤ t₀) :
    let N := ((n+1:ℕ):ℝ)
    Real.sqrt τ*N^(ω₀/2) ≤ Real.sqrt (N*t₀) := by
  intro N
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hS : τ*N^ω₀ ≤ N*t₀ := calc
    _ = N*(τ*N^(ω₀-1)) := by
      rw [mul_left_comm N,Real.rpow_sub hN,Real.rpow_one]
      congr 1
      field_simp [hN.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left ht₀ hN.le
  refine le_trans ?_ (Real.sqrt_le_sqrt hS)
  rw [Real.sqrt_mul hτ.le]
  have he : Real.sqrt (N^ω₀) = N^(ω₀/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
    congr 1
    ring
  rw [he]

/-- The native balanced pole height remains above the padded microscopic
cutoff under the exact compression of dimension and energy. -/
theorem eventually_lsy_padded_center_height_lower {ω₀ e τ : ℝ}
    (he : 0 ≤ e) (hτ : 0 < τ) (hGap : e < ω₀/2) :
    ∀ᶠ n : ℕ in atTop, ∀ t₀ : ℝ, τ*((n+1:ℕ):ℝ)^(ω₀-1) ≤ t₀ →
      (((2*n+1:ℕ):ℝ))^(e-1) ≤ dysonPaddedEnergyScale n*Real.sqrt (t₀/((n+1:ℕ):ℝ)) := by
  let hNtop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have hBig := ((tendsto_rpow_atTop (sub_pos.mpr hGap)).comp hNtop).eventually_ge_atTop
    ((2:ℝ)^e/Real.sqrt τ)
  filter_upwards [hBig] with n hBig
  intro t₀ ht₀
  let N := ((n+1:ℕ):ℝ)
  let M := ((2*n+1:ℕ):ℝ)
  let κ := dysonPaddedEnergyScale n
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hM : 0 < M := Nat.cast_pos.mpr (Nat.succ_pos (2*n))
  have ht₀p : 0 < t₀ := (mul_pos hτ (Real.rpow_pos_of_pos hN _)).trans_le ht₀
  have hM₂ : M ≤ 2*N := by dsimp only [M,N]; push_cast; linarith
  have hRoot := lsy_padded_native_varianceScale hτ ht₀
  have hSqrt := Real.sqrt_pos.2 hτ
  have hPower : (2:ℝ)^e ≤ Real.sqrt τ*N^(ω₀/2-e) := by
    have hh : (2:ℝ)^e/Real.sqrt τ ≤ N^(ω₀/2-e) := hBig
    rw [mul_comm]
    exact (div_le_iff₀ hSqrt).1 hh
  have hScaled : M^e ≤ Real.sqrt (N*t₀) := calc
    _ ≤ (2*N)^e := Real.rpow_le_rpow hM.le hM₂ he
    _ = (2:ℝ)^e*N^e := Real.mul_rpow (by norm_num) hN.le
    _ ≤ (Real.sqrt τ*N^(ω₀/2-e))*N^e := mul_le_mul_of_nonneg_right hPower (Real.rpow_nonneg hN.le _)
    _ = Real.sqrt τ*N^(ω₀/2) := by rw [mul_assoc,← Real.rpow_add hN,sub_add_cancel]
    _ ≤ _ := hRoot
  have hClock : M*κ = N := mul_dysonPaddedEnergyScale n
  have hConv : N*Real.sqrt (t₀/N) = Real.sqrt (N*t₀) := by
    rw [Real.sqrt_div ht₀p.le,Real.sqrt_mul hN.le]
    have hS := Real.sqrt_pos.2 hN
    calc
      _ = (Real.sqrt N)^2*(Real.sqrt t₀/Real.sqrt N) := by rw [Real.sq_sqrt hN.le]
      _ = _ := by field_simp [hS.ne']
  rw [Real.rpow_sub hM,Real.rpow_one]
  apply (div_le_iff₀ hM).2
  rw [mul_comm (κ*Real.sqrt (t₀/N)),← mul_assoc,hClock,hConv]
  exact hScaled

/-- In the original separated variance corridors the A.9 error is smaller
than the native microscopic energy, with a strict power to spare. -/
theorem exists_eventually_lsy_padded_center_error_power {ω₀ ω₁ e τ C K : ℝ}
    (_he : 0 ≤ e) (hτ : 0 < τ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hGap : ω₁+e < ω₀/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ t₀ T : ℝ, τ*((n+1:ℕ):ℝ)^(ω₀-1) ≤ t₀ →
      T ≤ K*((n+1:ℕ):ℝ)^(ω₁-1) →
      C*T*((n+1:ℕ):ℝ)^e/Real.sqrt (((n+1:ℕ):ℝ)*t₀) ≤ ((n+1:ℕ):ℝ)^(-1-c) := by
  let c := (ω₀/2-ω₁-e)/2
  have hc : 0 < c := by dsimp only [c]; linarith
  refine ⟨c,hc,?_⟩
  let hNtop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have hGrow := ((tendsto_rpow_atTop hc).comp hNtop).eventually_ge_atTop (C*K/Real.sqrt τ)
  filter_upwards [hGrow] with n hGrow
  intro t₀ T ht₀ hT
  let N := ((n+1:ℕ):ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hP : 0 < t₀ := (mul_pos hτ (Real.rpow_pos_of_pos hN _)).trans_le ht₀
  have hS : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hRoot := lsy_padded_native_varianceScale hτ ht₀
  calc
    _ ≤ C*(K*N^(ω₁-1))*N^e/Real.sqrt (N*t₀) := by
      gcongr
    _ ≤ C*(K*N^(ω₁-1))*N^e/(Real.sqrt τ*N^(ω₀/2)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hS (Real.rpow_pos_of_pos hN _)) hRoot
    _ = (C*K/Real.sqrt τ)*N^(ω₁-1+e-ω₀/2) := by
      have heq : N^(ω₁-1+e-ω₀/2) = (N^(ω₁-1)*N^e)/N^(ω₀/2) := by
        rw [Real.rpow_sub hN,Real.rpow_add hN]
      rw [heq]
      field_simp [hS.ne', (Real.rpow_pos_of_pos hN (ω₀/2)).ne']
    _ ≤ N^c*N^(ω₁-1+e-ω₀/2) := mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hN.le _)
    _ = N^(-1-c) := by rw [← Real.rpow_add hN]; congr 1; dsimp only [c]; ring

end LevyProbe
