module

public import Gaussian.ShortRangeCapRemoval
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The clipped reciprocal drift is globally Lipschitz. -/

@[expose] public section

noncomputable section

open scoped NNReal

namespace LevyProbe

theorem abs_shortRangeCappedReciprocal_sub_le {g : ℝ} (hg : 0 < g) (x y : ℝ) :
    |shortRangeCappedReciprocal g x-shortRangeCappedReciprocal g y| ≤ |x-y|/g^2 := by
  have hInner {u : ℝ} (hu : |u| ≤ g) : shortRangeCappedReciprocal g u = u/g^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at h
    rw [shortRangeCappedReciprocal, max_eq_left h]
  have hBothInner {u v : ℝ} (hu : |u| ≤ g) (hv : |v| ≤ g) :
      |shortRangeCappedReciprocal g u-shortRangeCappedReciprocal g v| ≤ |u-v|/g^2 := by
    rw [hInner hu,hInner hv,← sub_div,abs_div,abs_of_nonneg (sq_nonneg g)]
  have hBothOuter {u v : ℝ} (hu : g ≤ |u|) (hv : g ≤ |v|) :
      |shortRangeCappedReciprocal g u-shortRangeCappedReciprocal g v| ≤ |u-v|/g^2 := by
    have hu₀ : u ≠ 0 := fun h => hg.not_ge (by simpa only [h,abs_zero] using hu)
    have hv₀ : v ≠ 0 := fun h => hg.not_ge (by simpa only [h,abs_zero] using hv)
    have hEq : u⁻¹-v⁻¹ = (v-u)/(u*v) := by
      field_simp [hu₀,hv₀]
    rw [shortRangeCappedReciprocal_eq_inv hg hu,shortRangeCappedReciprocal_eq_inv hg hv,
      hEq,abs_div,abs_mul,abs_sub_comm v u]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hg)
      (by simpa only [pow_two] using mul_le_mul hu hv hg.le (abs_nonneg u))
  have hMix {u v : ℝ} (hu : |u| ≤ g) (hv : g ≤ |v|) :
      |shortRangeCappedReciprocal g u-shortRangeCappedReciprocal g v| ≤ |u-v|/g^2 := by
    let c := if 0 ≤ v then g else -g
    have hc : |c| = g := by
      unfold c
      split <;> simp only [abs_of_pos hg,abs_neg]
    have hSegment : |u-c|+|c-v| = |u-v| := by
      by_cases hv₀ : 0 ≤ v
      · have huv := (abs_le.mp hu).2.trans (by simpa only [abs_of_nonneg hv₀] using hv)
        have huv' : g ≤ v := by simpa only [abs_of_nonneg hv₀] using hv
        simp only [c,ite_eq_left hv₀,abs_of_nonpos (sub_nonpos.mpr (abs_le.mp hu).2),
          abs_of_nonpos (sub_nonpos.mpr huv'),abs_of_nonpos (sub_nonpos.mpr huv)]
        ring
      · have hvg : v ≤ -g := by rw [abs_of_neg (lt_of_not_ge hv₀)] at hv; linarith
        have hgu := (abs_le.mp hu).1
        simp only [c,ite_eq_right hv₀,abs_of_nonneg (sub_nonneg.mpr hgu),
          abs_of_nonneg (sub_nonneg.mpr hvg),abs_of_nonneg (sub_nonneg.mpr (hvg.trans hgu))]
        ring
    calc
      _ = |(shortRangeCappedReciprocal g u-shortRangeCappedReciprocal g c)+
          (shortRangeCappedReciprocal g c-shortRangeCappedReciprocal g v)| := by
        congr 1
        ring
      _ ≤ |shortRangeCappedReciprocal g u-shortRangeCappedReciprocal g c|+
          |shortRangeCappedReciprocal g c-shortRangeCappedReciprocal g v| := abs_add_le _ _
      _ ≤ |u-c|/g^2 + |c-v|/g^2 := add_le_add (hBothInner hu hc.le) (hBothOuter hc.ge hv)
      _ = _ := by rw [← add_div,hSegment]
  rcases le_total |x| g with hx | hx
  · rcases le_total |y| g with hy | hy
    · exact hBothInner hx hy
    · exact hMix hx hy
  · rcases le_total |y| g with hy | hy
    · simpa only [abs_sub_comm (shortRangeCappedReciprocal g y) (shortRangeCappedReciprocal g x),
        abs_sub_comm y x] using hMix hy hx
    · exact hBothOuter hx hy

theorem lipschitzWith_shortRangeCappedReciprocal {g : ℝ} (hg : 0 < g) :
    LipschitzWith ⟨(g^2)⁻¹, inv_nonneg.mpr (sq_nonneg g)⟩ (shortRangeCappedReciprocal g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  change |shortRangeCappedReciprocal g x-shortRangeCappedReciprocal g y| ≤ (g^2)⁻¹*|x-y|
  simpa only [div_eq_inv_mul] using abs_shortRangeCappedReciprocal_sub_le hg x y

end LevyProbe
