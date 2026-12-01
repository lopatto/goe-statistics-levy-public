module

public import Gaussian.GOECentralRankApproximation
public import Gaussian.SemicircleSpectralMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The exact semicircle quantile has the microscopic GOE rank approximation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- Uniform count control gives actual rank rigidity in the central
semicircle interval and retains the exact curved classical grid. -/
theorem eventually_goe_classicalBulkRankRigidity
    {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ G : Set (UpperEntries n), MeasurableSet G ∧
      (goe n).real Gᶜ ≤ (n : ℝ)^(-D) ∧
      ∀ M ∈ G, ∀ i : Fin n, ∀ γ p : ℝ, |γ| ≤ 1/2 → p ∈ Icc (0 : ℝ) 1 →
        semicircleCumulativeMass γ = ((i : ℝ)+p)/(n : ℝ) →
        |ascendingGOEEigenvalue M i-γ| ≤ (n : ℝ)^(β-1) := by
  let ξ := β/2
  have hξ : 0 < ξ := half_pos hβ
  have hSep : 0 < β-ξ := by unfold ξ; linarith only [hβ]
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hNear := ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ₁)).comp hCast).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1/2)
  have hGap := ((tendsto_rpow_atTop hSep).comp hCast).eventually_gt_atTop (2*Real.pi)
  filter_upwards [eventually_exists_goe_global_count_discrepancy_le hξ D,eventually_gt_atTop (0 : ℕ),hNear,hGap]
    with n hCount hn hNear hGap
  obtain ⟨G,hMeas,hTail,hCount⟩ := hCount
  refine ⟨G,hMeas,hTail,?_⟩
  intro M hM i γ p hγ hp hRank
  let N : ℝ := n
  let F := semicircleCumulativeMass
  let r := N^(β-1)
  let e := N^(ξ-1)
  let v := ascendingGOEEigenvalue M
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hr : 0 < r := Real.rpow_pos_of_pos hN _
  have hr₁ : r ≤ 1/2 := by simpa only [r,N,Function.comp_def,neg_sub] using hNear.le
  have hv : Monotone v := fun a b h => sortedEigenvalue_antitone M (Fin.rev_le_rev.mpr h)
  have hReindex (s : Set ℝ) : coordinateCount s v = coordinateCount s (sortedEigenvalue M) :=
    coordinateCount_comp_equiv s (sortedEigenvalue M) Fin.revPerm
  have hF : (∫ x in Iio (v i), semicircleDensity x) = F (v i) := by
    change _ = semicircleCumulativeMass (v i)
    rw [semicircleCumulativeMass,integral_Iic_eq_integral_Iio]
  have hCount := hCount M hM (v i)
  dsimp only at hCount
  rw [hF,← hReindex,← hReindex] at hCount
  have hD := abs_cumulativeMass_sub_rank_le_of_dual_counts hn hv i hp hCount.1 hCount.2
  have hPower : N^ξ/N = e := by unfold e; rw [Real.rpow_sub hN,Real.rpow_one]
  change |F (v i)-((i : ℝ)+p)/N| ≤ N^ξ/N at hD
  rw [hPower,← hRank] at hD
  have hc : 0 < 1/(2*Real.pi) := by positivity
  have hSmall : e < (1/(2*Real.pi))*r := by
    change 2*Real.pi < N^(β-ξ) at hGap
    have h := mul_lt_mul_of_pos_right hGap (Real.rpow_pos_of_pos hN (ξ-1))
    rw [← Real.rpow_add hN,show β-ξ+(ξ-1) = β-1 by ring] at h
    rw [show (1/(2*Real.pi))*r = r/(2*Real.pi) by ring,lt_div_iff₀ (by positivity : 0 < 2*Real.pi),
      mul_comm e]
    exact h
  have hMono : Monotone F := by
    intro x y hxy
    have hf (a : ℝ) : F a = semicircleSpectralMeasure.real (Iic a) := by
      rw [semicircleSpectralMeasure_real_apply measurableSet_Iic]
      rfl
    rw [hf,hf]
    exact measureReal_mono (Iic_subset_Iic.mpr hxy)
  have hγ' := abs_le.mp hγ
  have hLow {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      (1/(2*Real.pi))*(b-a) ≤ F b-F a := by
    change _ ≤ semicircleCumulativeMass b-semicircleCumulativeMass a
    rw [semicircleCumulativeMass_sub_eq_intervalIntegral]
    have h := intervalIntegral.integral_mono_on (μ := volume) hab
      (continuous_const.intervalIntegrable a b) (continuous_semicircleDensity_native.intervalIntegrable a b)
      (fun y hy => semicircleDensity_lower_of_abs_le_one (abs_le.mpr ⟨ha.trans hy.1,hy.2.trans hb⟩))
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a)] using h
  have hL := hLow (a := γ-r) (b := γ) (by linarith only [hγ'.1,hr₁])
    (by linarith only [hγ'.2]) (by linarith only [hr])
  have hU := hLow (a := γ) (b := γ+r) (by linarith only [hγ'.1])
    (by linarith only [hγ'.2,hr₁]) (by linarith only [hr])
  rw [show γ-(γ-r)=r by ring] at hL
  rw [show γ+r-γ=r by ring] at hU
  have hA : γ-r ≤ v i := by
    by_contra! h
    linarith only [hMono h.le,hL,(abs_le.mp hD).1,hSmall]
  have hB : v i ≤ γ+r := by
    by_contra! h
    linarith only [hMono h.le,hU,(abs_le.mp hD).2,hSmall]
  exact abs_le.mpr ⟨by linarith only [hA],by linarith only [hB]⟩

end LevyProbe
