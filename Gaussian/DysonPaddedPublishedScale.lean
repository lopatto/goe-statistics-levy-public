module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The original Appendix C large-gap and error powers. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Topology

namespace LevyProbe

/-- The distant ghost starts may use the original polynomial hierarchy.
On a unit horizon the path error is below the `N⁻¹⁰⁰` scale of LSY v4. -/
theorem eventually_dysonPadded_published_scale {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ (T rough : ℝ), 0 ≤ T → T ≤ 1 →
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let outer := 2*N^(C+200)
      let gap := N^5
      rough ≤ N^C →
      20 < gap ∧ gap ≤ 2*outer ∧ 1+T*((n:ℝ)/N)*(gap-20)⁻¹ < 10 ∧
      rough+10 < outer ∧ T*(M/N)*(outer-(rough+10))⁻¹ ≤ N^(-100:ℝ) := by
  have hCast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hGrow := ((tendsto_rpow_atTop hC).comp hCast).eventually_ge_atTop 10
  filter_upwards [eventually_ge_atTop (1:ℕ),hGrow] with n hn hBig
  intro T rough hT hT₁ N M outer gap hRough
  have hN : 2 ≤ N := by dsimp [N]; exact_mod_cast (by omega : 2 ≤ n+1)
  have hN₀ := (by norm_num : (0:ℝ)<2).trans_le hN
  have hN₁ := (by norm_num : (1:ℝ)≤2).trans hN
  have hN5 : 32 ≤ gap := calc
    _ = (2:ℝ)^5 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hN _
  have hN200 : 2 ≤ N^(200:ℝ) := calc
    _ ≤ N := hN
    _ = N^(1:ℝ) := (Real.rpow_one N).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
  have hOuterPow : 2*N^C ≤ N^(C+200) := by
    rw [Real.rpow_add hN₀,mul_comm 2]
    exact mul_le_mul_of_nonneg_left hN200 (Real.rpow_nonneg hN₀.le _)
  have hMargin : N^(C+200) ≤ outer-(rough+10) := by
    change 10 ≤ N^C at hBig
    dsimp [outer]
    linarith only [hRough,hBig,hOuterPow]
  have hδ : 0 < outer-(rough+10) := (Real.rpow_pos_of_pos hN₀ _).trans_le hMargin
  have hGhostMass : (n:ℝ)/N ≤ 1 := (div_le_one hN₀).2 (by dsimp [N]; push_cast; linarith)
  have hMass : M/N ≤ 2 := (div_le_iff₀ hN₀).2 (by dsimp [M,N]; push_cast; linarith)
  have hTime : T*((n:ℝ)/N) ≤ 1 := (mul_le_mul hT₁ hGhostMass (by positivity) zero_le_one).trans_eq (one_mul 1)
  have hGapInv : (gap-20)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    linarith only [hN5]
  have hExpGap : gap ≤ N^(C+200) := by
    change N^5 ≤ _
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by push_cast; linarith only [hC])
  have hEnd : T*(M/N)*(outer-(rough+10))⁻¹ ≤ N^(-100:ℝ) := calc
    _ ≤ 2*(N^(C+200))⁻¹ := mul_le_mul
      ((mul_le_mul hT₁ hMass (by positivity) zero_le_one).trans_eq (one_mul 2))
      (inv_anti₀ (Real.rpow_pos_of_pos hN₀ _) hMargin) (inv_nonneg.2 hδ.le) zero_le_two
    _ = 2*N^(-(C+200)) := by rw [Real.rpow_neg hN₀.le]
    _ ≤ N*N^(-(C+200)) := mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hN₀.le _)
    _ = N^(1-(C+200)) := by rw [sub_eq_add_neg,Real.rpow_add hN₀,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hC])
  refine ⟨by linarith only [hN5],?_,?_,sub_pos.1 hδ,hEnd⟩
  · exact hExpGap.trans (by dsimp [outer]; linarith [Real.rpow_nonneg hN₀.le (C+200)])
  · have h := mul_le_mul hTime hGapInv (inv_nonneg.2 (by linarith only [hN5])) zero_le_one
    linarith only [h]

/-- For every power, the auxiliary Brownian failure bound is smaller
than that power throughout the original unit time window, eventually. -/
theorem eventually_dysonPadded_noise_tail_le_power (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : ℝ), 0 < T → T ≤ 1 →
      let N := ((n+1:ℕ):ℝ)
      2*(n:ℝ)*Real.exp (-N/(4*T)) ≤ N^(-D) := by
  have hCast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hDecay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D+1) (1/4) (by norm_num)).comp hCast
  have hDecay' : Tendsto (fun n : ℕ => 2*((((n+1:ℕ):ℝ))^(D+1)*
      Real.exp (-(1/4)*((n+1:ℕ):ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using hDecay.const_mul (2:ℝ)
  have hSmall := hDecay'.eventually_le_const (by norm_num : (0:ℝ)<1)
  filter_upwards [hSmall] with n hn
  intro T hT hT₁ N
  have hN : 0 < N := by dsimp [N]; positivity
  have hAux : -N/(4*T) ≤ -(1/4)*N := by
    apply (div_le_iff₀ (by positivity : 0 < 4*T)).2
    nlinarith only [mul_le_mul_of_nonneg_right hT₁ hN.le]
  have hNn : (n:ℝ) ≤ N := by dsimp [N]; push_cast; linarith
  have h0 : 2*N^(D+1)*Real.exp (-(1/4)*N) ≤ 1 := by
    change 2*(N^(D+1)*Real.exp (-(1/4)*N)) ≤ 1 at hn
    simpa only [mul_assoc] using hn
  rw [Real.rpow_neg hN.le,← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hN D)).2
  calc
    _ ≤ (2*N*Real.exp (-(1/4)*N))*N^D := mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hNn zero_le_two) (Real.exp_le_exp.2 hAux) (Real.exp_pos _).le (by positivity))
      (Real.rpow_nonneg hN.le _)
    _ = 2*N^(D+1)*Real.exp (-(1/4)*N) := by rw [Real.rpow_add hN,Real.rpow_one]; ring
    _ ≤ _ := h0

end LevyProbe
