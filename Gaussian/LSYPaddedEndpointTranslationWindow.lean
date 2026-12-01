module

public import Gaussian.NativeQuantileTimeBounds
public import Gaussian.DysonPaddedDilation
import Gaussian.LSYCenteredInterpolationCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual shifted endpoint stays inside the microscopic translation window. -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace LevyProbe

/-- The motion at the matched material rank gives the original endpoint
shift. After padding and unfolding, its magnitude is at most any fixed
power with exponent larger than the elapsed-clock exponent. -/
theorem exists_eventually_lsy_padded_endpoint_translation_window
    {δ A ω₁ β : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hω₁ : 0 < ω₁) (hωβ : ω₁ < β) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g s τ h : ℝ),
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      N^δ*g ≤ s → s ≤ τ → τ ≤ N^(-δ)*G^2 → s+h = τ → h ≤ 2*N^(ω₁-1) →
      ∀ i : Fin (n+1), freeClassicalLocation u s i = 0 →
      let E := freeClassicalLocation u τ i
      |E| ≤ C*Real.log N*h ∧ |M*semicircleDensity 0*(dysonPaddedEnergyScale n*E)| ≤ M^β := by
  obtain ⟨C,hC,hTime⟩ := exists_eventually_native_quantile_time_bounds hδ hA
  let rho := semicircleDensity 0
  have hρ : 0 < rho := by unfold rho; rw [semicircleDensity_zero]; positivity
  let K := 2*rho*C
  have hK : 0 < K := by unfold K; positivity
  have hSucc := tendsto_add_atTop_nat 1
  have hCast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hSucc
  have hSmall := ((tendsto_rpow_neg_atTop (half_pos hδ)).comp hCast).eventually_le_const
    (by norm_num : (0:ℝ) < 1/8)
  have hLog := hCast.eventually ((isLittleO_log_rpow_atTop (sub_pos.mpr hωβ)).bound (inv_pos.mpr hK))
  refine ⟨C,hC,?_⟩
  filter_upwards [hSucc.eventually hTime,hSmall,hLog] with n hTime hSmall hLog
  intro u G g s τ h hG hG₁ hg hReg hDiag N M hs hst ht hEq hh i hi
  have hn : 0 < n+1 := Nat.succ_pos n
  have hN : 0 < N := by unfold N; positivity
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hM : 0 < M := by unfold M; positivity
  have hNM : N ≤ M := by unfold M N; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hg₀ : 0 < g := (Real.rpow_pos_of_pos hN _).trans_le hg
  have hs₀ : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN _) hg₀).trans_le hs
  have hlog₀ := Real.log_nonneg hN₁
  have hSqrt := Real.sqrt_le_sqrt (hst.trans ht)
  have hRootEq : Real.sqrt (N^(-δ)) = N^(-(δ/2)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
    congr 1
    ring
  rw [Real.sqrt_mul (Real.rpow_nonneg hN.le _),Real.sqrt_sq hG.le,hRootEq] at hSqrt
  have hSq : Real.sqrt s ≤ G/8 := hSqrt.trans
    ((mul_le_mul_of_nonneg_right hSmall hG.le).trans_eq (by ring))
  have hRank := abs_freeClassicalLocation_sub_initial_le_two_sqrt hn u hs₀ i
  rw [hi,zero_sub,abs_neg] at hRank
  have hRank' : |ascendingGOEEigenvalue u i-0| ≤ G/4 := by
    rw [sub_zero]
    linarith only [hRank,hSq]
  have hDrift := (hTime u 0 G g s τ hG hG₁ hg (regularAt_height_one_of_ten hReg)
    hs hst ht hDiag i hRank').1
  have hInterval : τ-s = h := by linarith only [hEq]
  rw [hi,sub_zero,hInterval] at hDrift
  refine ⟨hDrift,?_⟩
  have hScale : M*dysonPaddedEnergyScale n = N := mul_dysonPaddedEnergyScale n
  have hLog' : |Real.log N| ≤ K⁻¹*N^(β-ω₁) := by
    change ‖Real.log N‖ ≤ K⁻¹*‖N^(β-ω₁)‖ at hLog
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hN.le _)] using hLog
  have hKL : K*Real.log N ≤ N^(β-ω₁) := by
    calc
      _ ≤ K*|Real.log N| := mul_le_mul_of_nonneg_left (le_abs_self _) hK.le
      _ ≤ K*(K⁻¹*N^(β-ω₁)) := mul_le_mul_of_nonneg_left hLog' hK.le
      _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ hK.ne',one_mul]
  let E := freeClassicalLocation u τ i
  have hE : N*rho*|E| ≤ N^β := by
    calc
      _ ≤ N*rho*(C*Real.log N*h) := mul_le_mul_of_nonneg_left hDrift (mul_nonneg hN.le hρ.le)
      _ ≤ N*rho*(C*Real.log N*(2*N^(ω₁-1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (mul_nonneg hC.le hlog₀))
          (mul_nonneg hN.le hρ.le)
      _ = (K*Real.log N)*(N*N^(ω₁-1)) := by unfold K; ring
      _ ≤ N^(β-ω₁)*(N*N^(ω₁-1)) := mul_le_mul_of_nonneg_right hKL (by positivity)
      _ = N^(β-ω₁)*(N^(1:ℝ)*N^(ω₁-1)) := by rw [Real.rpow_one]
      _ = N^β := by
        rw [← Real.rpow_add hN,← Real.rpow_add hN]
        congr 1
        ring
  calc
    _ = N*rho*|E| := by
      change |M*rho*(dysonPaddedEnergyScale n*E)| = _
      rw [abs_mul (M*rho),abs_mul (dysonPaddedEnergyScale n),abs_of_pos (mul_pos hM hρ),
        abs_of_pos (dysonPaddedEnergyScale_pos n)]
      linear_combination (rho*|E|)*hScale
    _ ≤ N^β := hE
    _ ≤ M^β := Real.rpow_le_rpow hN.le hNM (hω₁.trans hωβ).le

end LevyProbe
