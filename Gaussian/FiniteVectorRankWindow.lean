module

public import Gaussian.FiniteVectorSpectralMeasure
public import Gaussian.PoissonMassCutoffs
import Mathlib.Order.Interval.Finset.Fin

/-! An exact rank bound for a spectral ball containing a reference rank. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- If two monotone particles are in an energy interval, the entire rank
interval between them contributes to its empirical mass. -/
theorem abs_rank_sub_div_le_finiteVectorSpectralMeasure_real_Icc
    {n : ℕ} {v : Fin n → ℝ} (hv : Monotone v) {i j : Fin n} {a b : ℝ}
    (hi : v i ∈ Icc a b) (hj : v j ∈ Icc a b) :
    |(i : ℝ)-(j : ℝ)|/(n : ℝ) ≤ (finiteVectorSpectralMeasure v).real (Icc a b) := by
  classical
  let lo := min i j
  let hi' := max i j
  have hLow : v lo ∈ Icc a b := by
    rcases le_total i j with h | h
    · simpa only [lo,min_eq_left h] using hi
    · simpa only [lo,min_eq_right h] using hj
  have hHigh : v hi' ∈ Icc a b := by
    rcases le_total i j with h | h
    · simpa only [hi',max_eq_right h] using hj
    · simpa only [hi',max_eq_left h] using hi
  have hCard : hi'.val-lo.val ≤ finiteVectorSpectralCount v (Icc a b) := by
    rw [← Fin.card_Ico,finiteVectorSpectralCount]
    apply Finset.card_le_card
    intro k hk
    have hK := Finset.mem_Ico.mp hk
    exact (@Finset.mem_filter (Fin n) (fun i => v i ∈ Icc a b) (fun i => Classical.propDecidable _)
      Finset.univ k).mpr ⟨Finset.mem_univ _,hLow.1.trans (hv hK.1),(hv hK.2.le).trans hHigh.2⟩
  have hDiff : ((hi'.val-lo.val : ℕ) : ℝ) = |(i : ℝ)-(j : ℝ)| := by
    rcases le_total i j with h | h
    · have hN : i.val ≤ j.val := h
      have hR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hN
      simp only [hi',lo,max_eq_right h,min_eq_left h,Nat.cast_sub hN,
        abs_of_nonpos (sub_nonpos.mpr hR),neg_sub]
    · have hN : j.val ≤ i.val := h
      have hR : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hN
      simp only [hi',lo,max_eq_left h,min_eq_right h,Nat.cast_sub hN,
        abs_of_nonneg (sub_nonneg.mpr hR)]
  have hReal : |(i : ℝ)-(j : ℝ)| ≤ (finiteVectorSpectralCount v (Icc a b) : ℝ) := by
    rw [← hDiff]
    exact_mod_cast hCard
  rw [finiteVectorSpectralMeasure_real_apply v measurableSet_Icc,div_eq_mul_inv,mul_comm |(i : ℝ)-(j : ℝ)|]
  exact mul_le_mul_of_nonneg_left hReal (by positivity)

/-- A finite normalized spectrum with a Poisson upper anchor has a rank
window of size O(Nη) around every anchor particle within the energy ball. -/
theorem abs_rank_sub_div_le_of_finiteVector_centerPoisson_upper
    {n : ℕ} {v : Fin n → ℝ} (hv : Monotone v) {i j : Fin n}
    {r U : ℝ} (hr : 0 < r) (hi : |v i| ≤ r) (hj : |v j| ≤ r)
    (hU : (stieltjesVector v ⟨0,r⟩).im ≤ U) :
    |(i : ℝ)-(j : ℝ)|/(n : ℝ) ≤ 2*r*U := by
  let μ := finiteVectorSpectralMeasure v
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_finiteVectorSpectralMeasure
    (Nat.zero_lt_of_lt i.isLt) v
  have hi' : v i ∈ Icc (0-r) (0+r) := by simpa only [zero_sub,zero_add,mem_Icc] using abs_le.mp hi
  have hj' : v j ∈ Icc (0-r) (0+r) := by simpa only [zero_sub,zero_add,mem_Icc] using abs_le.mp hj
  have hm := measureReal_ball_le_two_mul_height_im_spectralMeasureStieltjes μ (E := 0) hr
  rw [spectralMeasureStieltjes_finiteVector_eq_stieltjesVector] at hm
  exact (abs_rank_sub_div_le_finiteVectorSpectralMeasure_real_Icc hv hi' hj').trans
    (hm.trans (mul_le_mul_of_nonneg_left hU (by positivity)))

end LevyProbe
