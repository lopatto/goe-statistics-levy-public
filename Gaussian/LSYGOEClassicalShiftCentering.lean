module

public import Gaussian.LSYNativeClassicalPair
public import Gaussian.TruncatedCauchyScaling
public import Gaussian.ShiftSmoothCutoff
public import Gaussian.ShiftCompactPrimitive
public import Gaussian.GOEShiftHeatProfileMean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev

/-! The deterministic native GOE reference compensation has its exact parity value. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators NNReal

namespace LevyProbe

private theorem sum_fin_eq_zero_of_rev_neg {n : ℕ} (F : Fin n → ℝ)
    (hF : ∀ i, F i.rev = -F i) : ∑ i, F i = 0 := by
  have he := Equiv.sum_comp (Fin.revPerm (n:=n)) F
  change (∑ i : Fin n, F i.rev) = ∑ i : Fin n, F i at he
  simp_rw [hF,Finset.sum_neg_distrib] at he
  linarith only [he]

private theorem fin_rev_cast_add_one {n : ℕ} (i : Fin n) :
    (i.rev:ℝ)+(i:ℝ)+1 = (n:ℝ) := by
  have h : i.rev.val+i.val+1=n := by rw [Fin.val_rev]; omega
  exact_mod_cast h

/-- For the original stationary GOE normalization, an odd primitive's
classical compensation is zero in odd dimension, and the last edge
contributes its single value \(F(2)\) in even dimension. -/
theorem sum_lsyGOEClassicalLocation_odd_primitive {n : ℕ} (hn : 0 < n)
    {F : ℝ → ℝ} (hF : Function.Odd F) :
    (∑ i : Fin n, F (lsyGOEClassicalLocation i)) = if Even n then F 2 else 0 := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  by_cases hEven : Even n
  · rw [ite_eq_left hEven]
    cases n with
    | zero => omega
    | succ m =>
      have hm : 0 < ((m+1:ℕ):ℝ) := by positivity
      rw [Fin.sum_univ_castSucc]
      have hSum : (∑ i : Fin m, F (lsyGOEClassicalLocation i.castSucc)) = 0 := by
        apply sum_fin_eq_zero_of_rev_neg
        intro i
        let p := ((i:ℝ)+1)/((m+1:ℕ):ℝ)
        have hi : (i:ℝ)+1 < ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_lt_succ i.isLt
        have hp : p ∈ Ioo (0:ℝ) 1 :=
          ⟨div_pos (by positivity) hm,(div_lt_one hm).2 hi⟩
        have hR : ((i.rev:ℝ)+1)/((m+1:ℕ):ℝ) = 1-p := by
          dsimp only [p]
          field_simp [hm.ne']
          push_cast
          linarith only [fin_rev_cast_add_one i]
        unfold lsyGOEClassicalLocation
        simp only [hEven,ite_true,Fin.val_castSucc]
        rw [hR,semicircleClassicalLocation_complement hp,hF]
      rw [hSum,zero_add]
      congr 1
      unfold lsyGOEClassicalLocation
      have hLast : ((Fin.last m:ℝ)+1)/((m+1:ℕ):ℝ) = 1 := by
        rw [Fin.val_last]
        push_cast
        exact div_self (by positivity)
      rw [ite_eq_left hEven,hLast,semicircleClassicalLocation_one]
  · rw [ite_eq_right hEven]
    apply sum_fin_eq_zero_of_rev_neg
    intro i
    let p := ((i:ℝ)+(1/2:ℝ))/(n:ℝ)
    have hi : (i:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hp : p ∈ Ioo (0:ℝ) 1 :=
      ⟨div_pos (by positivity) hN,(div_lt_one hN).2 (by linarith only [hi])⟩
    have hR : ((i.rev:ℝ)+(1/2:ℝ))/(n:ℝ) = 1-p := by
      dsimp only [p]
      field_simp [hN.ne']
      linarith only [fin_rev_cast_add_one i]
    unfold lsyGOEClassicalLocation
    rw [ite_eq_right hEven,hR,semicircleClassicalLocation_complement hp,hF]

/-- The deterministic classical compensation for the actual cutoff heat
primitive is uniformly bounded in both native parities. -/
theorem abs_sum_lsyGOEClassicalLocation_heat_primitive_le_one {n : ℕ} (hn : 0 < n)
    {time density cutoff : ℝ≥0} (ht : 0 < time) (hρ : 0 < density) (hc : 0 < cutoff) (R : ℝ) :
    |∑ i : Fin n, cutoffShiftPrimitive (scaledShiftCutoff R)
      (truncatedCauchyLebesgueDensity time density cutoff) (lsyGOEClassicalLocation i)| ≤ 1 := by
  have hOdd := odd_cutoffShiftPrimitive_of_even (even_scaledShiftCutoff R)
    (even_truncatedCauchyLebesgueDensity ht hρ hc)
  rw [sum_lsyGOEClassicalLocation_odd_primitive hn hOdd]
  split
  · obtain ⟨hI,hMass⟩ := truncatedCauchyLebesgueDensity_mass ht hρ hc
    have h := abs_cutoffShiftPrimitive_le_integral_profile (contDiff_scaledShiftCutoff R).continuous.measurable
      (scaledShiftCutoff_mem_Icc R) hI (truncatedCauchyLebesgueDensity_spec ht hρ hc).1 2
    rwa [hMass] at h
  · norm_num

end LevyProbe
