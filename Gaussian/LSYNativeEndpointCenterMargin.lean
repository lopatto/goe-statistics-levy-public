module

public import Gaussian.NativeInitialRankBracketing
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The selected finite classical center stays in the same physical bulk. -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace LevyProbe

/-- The original upper variance power leaves room for the fixed-energy
support bracket at the same selected rank, whether the rank is matched
at the earlier time or chosen nearest the final energy. -/
theorem eventually_lsy_native_endpoint_center_margin {δ Q : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      ∀ G : ℝ, 0 < G → N⁻¹ ≤ G^2 →
      Q/N ≤ G/16 ∧
      ∀ (u : UpperEntries (n+1)) (i : Fin (n+1)) (s t : ℝ),
        0 < s → s ≤ t → t ≤ N^(-δ)*G^2 →
        |freeClassicalLocation u s i| ≤ G/16 →
        |freeClassicalLocation u t i| ≤ G/8 := by
  have hSucc : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have hCast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hSucc
  have hRoot := ((tendsto_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).comp hCast).eventually_ge_atTop (16*Q)
  have hSmall := ((tendsto_rpow_neg_atTop (half_pos hδ)).comp hCast).eventually_le_const
    (by norm_num : (0:ℝ) < 1/64)
  filter_upwards [hRoot,hSmall] with n hRoot hSmall
  intro N G hG hLarge
  have hn : 0 < n+1 := Nat.succ_pos _
  have hN : 0 < N := by unfold N; positivity
  have hP : 0 < N^(1/2:ℝ) := Real.rpow_pos_of_pos hN _
  have hQ : Q/N ≤ G/16 := by
    have hLow : (N^(1/2:ℝ))⁻¹ ≤ G := by
      apply (sq_le_sq₀ (by positivity) hG.le).1
      rw [inv_pow,← Real.rpow_mul_natCast hN.le,
        show (1/2:ℝ)*(2:ℕ) = 1 by norm_num,Real.rpow_one]
      exact hLarge
    have hUpper : Q/N ≤ (N^(1/2:ℝ))⁻¹/16 := by
      apply (div_le_iff₀ hN).2
      have hEq : (N^(1/2:ℝ))⁻¹/16*N = N^(1/2:ℝ)/16 := by
        have hSq : (N^(1/2:ℝ))^2 = N := by
          rw [← Real.rpow_mul_natCast hN.le,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,Real.rpow_one]
        calc
          _ = (N^(1/2:ℝ))⁻¹/16*(N^(1/2:ℝ))^2 := by rw [hSq]
          _ = _ := by field_simp [hP.ne']
      rw [hEq]
      have h : (16:ℝ)*Q ≤ N^(1/2:ℝ) := hRoot
      linarith only [h]
    exact hUpper.trans (div_le_div_of_nonneg_right hLow (by norm_num))
  refine ⟨hQ,?_⟩
  intro u i s t hs hst ht hStart
  have ht₀ : 0 < t := hs.trans_le hst
  have hAbsPos (v : ℝ) (hv : 0 < v) :=
    abs_freeClassicalLocation_sub_initial_le_two_sqrt hn u hv i
  have hsBound : |ascendingGOEEigenvalue u i-freeClassicalLocation u s i| ≤ 2*Real.sqrt s := by
    simpa only [abs_sub_comm] using hAbsPos s hs
  have hDisp := (abs_sub_le (freeClassicalLocation u t i)
    (ascendingGOEEigenvalue u i) (freeClassicalLocation u s i)).trans
    (add_le_add (hAbsPos t ht₀) hsBound)
  have hBetween : |freeClassicalLocation u t i-freeClassicalLocation u s i| ≤ 4*Real.sqrt t :=
    hDisp.trans (by linarith only [Real.sqrt_le_sqrt hst])
  have hSqrt := Real.sqrt_le_sqrt ht
  have hRootEq : Real.sqrt (N^(-δ)) = N^(-(δ/2)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
    congr 1
    ring
  rw [Real.sqrt_mul (Real.rpow_nonneg hN.le _),Real.sqrt_sq hG.le,hRootEq] at hSqrt
  have hSq : Real.sqrt t ≤ G/64 := hSqrt.trans
    ((mul_le_mul_of_nonneg_right hSmall hG.le).trans_eq (by ring))
  have hTri := abs_sub_le (freeClassicalLocation u t i) (freeClassicalLocation u s i) 0
  rw [sub_zero,sub_zero] at hTri
  refine hTri.trans ?_
  linarith only [hBetween,hStart,hSq]

end LevyProbe
