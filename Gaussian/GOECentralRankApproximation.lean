module

public import Gaussian.GOEGlobalCountDiscrepancy
public import Gaussian.NearestClassicalRank
public import Gaussian.SemicircleCenterSpacing
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Rigidity of the central GOE labels from the original finite count event. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- Both conventions for the count at an increasing label give an error
bound for its interior rank, also when several coordinates coincide. -/
theorem abs_cumulativeMass_sub_rank_le_of_dual_counts {n : ℕ} (hn : 0 < n)
    {v : Fin n → ℝ} (hv : Monotone v) (i : Fin n) {F : ℝ → ℝ} {offset w : ℝ}
    (hOff : offset ∈ Icc (0 : ℝ) 1)
    (hOpen : |(coordinateCount (Iio (v i)) v : ℝ)-(n : ℝ)*F (v i)| ≤ w)
    (hClosed : |(coordinateCount (Iic (v i)) v : ℝ)-(n : ℝ)*F (v i)| ≤ w) :
    |F (v i)-((i : ℝ)+offset)/(n : ℝ)| ≤ w/(n : ℝ) := by
  classical
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLow : coordinateCount (Iio (v i)) v ≤ i.val := by
    have hSub : Finset.univ.filter (fun j => v j ∈ Iio (v i)) ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! h
      exact (not_lt_of_ge (hv h)) (Finset.mem_filter.mp hj).2
    simpa only [coordinateCount, Fin.card_Iio] using Finset.card_le_card hSub
  have hHigh : i.val+1 ≤ coordinateCount (Iic (v i)) v := by
    have hSub : Finset.Iic i ⊆ Finset.univ.filter (fun j => v j ∈ Iic (v i)) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv (Finset.mem_Iic.mp hj)⟩
    simpa only [coordinateCount, Fin.card_Iic] using Finset.card_le_card hSub
  have hLow' : (coordinateCount (Iio (v i)) v : ℝ) ≤ (i : ℝ) := by exact_mod_cast hLow
  have hHigh' : (i : ℝ)+1 ≤ (coordinateCount (Iic (v i)) v : ℝ) := by exact_mod_cast hHigh
  let p := ((i : ℝ)+offset)/(n : ℝ)
  have hp : p*(n : ℝ) = (i : ℝ)+offset := div_mul_cancel₀ _ hN.ne'
  change |F (v i)-p| ≤ w/(n : ℝ)
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [← neg_div]
    apply (div_le_iff₀ hN).mpr
    rw [sub_mul,hp,mul_comm (F (v i))]
    linarith only [(abs_le.mp hClosed).2,hHigh',hOff.2]
  · apply (le_div_iff₀ hN).mpr
    rw [sub_mul,hp,mul_comm (F (v i))]
    linarith only [(abs_le.mp hOpen).1,hLow',hOff.1]

/-- `universalityperturbation2`: the actual GOE in the common bulk-label
coupling is within its central inverse-density grid, with the stated
polynomial exceptional tail and the deterministic quadratic rank error. -/
theorem exists_eventually_goe_central_rank_grid_le {ξ θ : ℝ}
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hθ : θ < 1) (D : ℝ) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∃ G : Set (UpperEntries n), MeasurableSet G ∧
      (goe n).real Gᶜ ≤ (n : ℝ)^(-D) ∧
      ∀ M ∈ G, ∀ i : Fin n,
        let j := (i : ℝ)-(((n-1)/2 : ℕ) : ℝ)
        |j| ≤ (n : ℝ)^θ →
          |sortedEigenvalue M i.rev-(j/(n : ℝ))/semicircleDensity 0| ≤
            C*((n : ℝ)^(ξ-1)+(j/(n : ℝ))^2) := by
  obtain ⟨C,hC,hGrid⟩ := exists_abs_sub_semicircleCenterGrid_le_of_rank_error
  refine ⟨C,hC,?_⟩
  have hPow (a : ℝ) (ha : a < 1) : Tendsto (fun n : ℕ => (n : ℝ)^(a-1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    change Tendsto (fun n : ℕ => (n : ℝ)^(-(1-a))) atTop (𝓝 0) at h
    simpa only [neg_sub] using h
  have hSum : Tendsto (fun n : ℕ => (n : ℝ)^(ξ-1)+(n : ℝ)^(θ-1)) atTop (𝓝 0) := by
    simpa only [add_zero] using (hPow ξ hξ₁).add (hPow θ hθ)
  have hSmall := hSum.eventually_lt_const (show 0 < 1/(2*Real.pi) by positivity)
  filter_upwards [eventually_exists_goe_global_count_discrepancy_le hξ D,
    eventually_ge_atTop (1 : ℕ),hSmall] with n hCount hn hSmall_n
  obtain ⟨G,hG,hFail,hCount⟩ := hCount
  refine ⟨G,hG,hFail,?_⟩
  intro M hM i j hj
  let N : ℝ := n
  let v (i : Fin n) := sortedEigenvalue M i.rev
  have hv : Monotone v := fun a b h => sortedEigenvalue_antitone M (Fin.rev_le_rev.mpr h)
  have hReindex (s : Set ℝ) : coordinateCount s v = coordinateCount s (sortedEigenvalue M) :=
    coordinateCount_comp_equiv s (sortedEigenvalue M) Fin.revPerm
  let off : ℝ := if Even n then 1 else 1/2
  have hOff : off ∈ Icc (0 : ℝ) 1 := by dsimp only [off]; split <;> norm_num
  have hS : (∫ x in Iio (v i), semicircleDensity x) = semicircleCumulativeMass (v i) := by
    rw [semicircleCumulativeMass, integral_Iic_eq_integral_Iio]
  have hCounts := hCount M hM (v i)
  dsimp only at hCounts
  rw [hS,← hReindex,← hReindex] at hCounts
  have hCdf := abs_cumulativeMass_sub_rank_le_of_dual_counts hn hv i hOff hCounts.1 hCounts.2
  have hNp : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hRef : ((((n-1)/2 : ℕ) : ℝ)+off)/N = 1/2 := central_classical_rank_eq_one_half hn
  have hShift : ((i : ℝ)+off)/N = 1/2+j/N := by rw [← hRef]; dsimp only [j]; ring
  have hPowerError : N^ξ/N = N^(ξ-1) := by rw [Real.rpow_sub hNp, Real.rpow_one]
  rw [hShift,hPowerError] at hCdf
  have hj' : |j/N| ≤ N^(θ-1) := by
    rw [abs_div,abs_of_pos hNp,Real.rpow_sub hNp,Real.rpow_one]
    exact div_le_div_of_nonneg_right hj hNp.le
  have he : 0 ≤ N^(ξ-1) := Real.rpow_nonneg hNp.le _
  have he₁ : N^(ξ-1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (sub_nonpos.mpr hξ₁.le)
  have hSmall' : N^(ξ-1)+|j/N| < 1/(2*Real.pi) := (add_le_add le_rfl hj').trans_lt hSmall_n
  exact hGrid he he₁ hSmall' hCdf

end LevyProbe
