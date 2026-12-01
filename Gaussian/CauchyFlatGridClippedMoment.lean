module

public import Gaussian.CauchyClippedMoment
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Sampling the Cauchy clipped first moment on a flat grid. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

private theorem cauchyClippedDistanceWeight_le_two_mul {s t r z : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hz : |z| ≤ |r|) (hr : |r| ≤ 2*|z|) :
    cauchyClippedDistanceWeight s t r ≤ 2*cauchyClippedDistanceWeight s t z := by
  have hSq : z^2 ≤ r^2 := by
    rw [← sq_abs z, ← sq_abs r]
    exact pow_le_pow_left₀ (abs_nonneg _) hz _
  have hEnv : s/(s^2+r^2) ≤ s/(s^2+z^2) :=
    div_le_div_of_nonneg_left hs.le (by positivity) (add_le_add_right hSq _)
  have hTest : min (|r|/t) 1 ≤ 2*min (|z|/t) 1 := by
    by_cases h : |z|/t ≤ 1
    · rw [min_eq_left h]
      have h' := div_le_div_of_nonneg_right hr ht.le
      rw [mul_div_assoc] at h'
      exact (min_le_left _ _).trans h'
    · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
      linarith only [min_le_right (|r|/t) (1 : ℝ)]
  unfold cauchyClippedDistanceWeight
  exact (mul_le_mul hEnv hTest (by positivity) (by positivity)).trans_eq (by ring)

private theorem mesh_mul_cauchyClippedDistanceWeight_le_cell {s t h r : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (hr : r = 0 ∨ h ≤ |r|) :
    h*cauchyClippedDistanceWeight s t r ≤
      4*(∫ z in Ioc (r-h/2) (r+h/2), cauchyClippedDistanceWeight s t z) := by
  let g := cauchyClippedDistanceWeight s t
  change h*g r ≤ 4*(∫ z in Ioc (r-h/2) (r+h/2), g z)
  have hg (z : ℝ) : 0 ≤ g z := cauchyClippedDistanceWeight_nonneg hs.le ht.le z
  rcases hr with rfl | hr
  · have hZero : g 0 = 0 := by simp [g, cauchyClippedDistanceWeight]
    rw [hZero, mul_zero]
    exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioc fun z _ => hg z)
  let inward := if 0 ≤ r then Ioc (r-h/2) r else Ioc r (r+h/2)
  have hMeas : MeasurableSet inward := by unfold inward; split <;> exact measurableSet_Ioc
  have hSub : inward ⊆ Ioc (r-h/2) (r+h/2) := by
    by_cases hSign : 0 ≤ r
    · rw [show inward = Ioc (r-h/2) r from ite_eq_left hSign]
      exact fun _ hz => ⟨hz.1, hz.2.trans (by linarith only [hh])⟩
    · rw [show inward = Ioc r (r+h/2) from ite_eq_right hSign]
      exact fun _ hz => ⟨(by linarith only [hz.1, hh]), hz.2⟩
  have hLength : volume.real inward = h/2 := by
    unfold inward
    split <;> rw [Real.volume_real_Ioc_of_le (by linarith only [hh])] <;> ring
  have hPoint (z : ℝ) (hz : z ∈ inward) : g r/2 ≤ g z := by
    have hAbs : |z| ≤ |r| ∧ |r| ≤ 2*|z| := by
      by_cases hSign : 0 ≤ r
      · rw [show inward = Ioc (r-h/2) r from ite_eq_left hSign] at hz
        rw [abs_of_nonneg hSign] at hr ⊢
        have hz0 : 0 ≤ z := by linarith only [hr, hh, hz.1]
        rw [abs_of_nonneg hz0]
        exact ⟨hz.2, by linarith only [hr, hz.1]⟩
      · rw [show inward = Ioc r (r+h/2) from ite_eq_right hSign] at hz
        rw [abs_of_nonpos (le_of_not_ge hSign)] at hr ⊢
        have hz0 : z ≤ 0 := by linarith only [hr, hh, hz.2]
        rw [abs_of_nonpos hz0]
        exact ⟨by linarith only [hz.1], by linarith only [hr, hz.2]⟩
    have h := cauchyClippedDistanceWeight_le_two_mul hs ht hAbs.1 hAbs.2
    change g r ≤ 2*g z at h
    linarith only [h]
  have hConstInt : IntegrableOn (fun _ : ℝ => g r/2) inward := by
    unfold inward
    split <;> exact integrable_const _
  have hInt := integrable_cauchyClippedDistanceWeight hs ht
  have hIntegral : (∫ z in inward, g r/2) ≤ ∫ z in inward, g z :=
    setIntegral_mono_on hConstInt hInt.integrableOn hMeas hPoint
  rw [setIntegral_const, hLength, smul_eq_mul] at hIntegral
  have hCellInt : (∫ z in inward, g z) ≤ ∫ z in Ioc (r-h/2) (r+h/2), g z := by
    apply setIntegral_mono_set hInt.integrableOn
      (ae_of_all _ hg) (ae_of_all _ hSub)
  linarith only [hIntegral, hCellInt]

/-- `universalityperturbation2`: the logarithmic clipped-moment integral
controls any finite subset of a centered flat grid. The inward half of each
grid cell compares the sample to the integrand without a spacing error. -/
theorem mesh_mul_sum_cauchyClippedDistanceWeight_le {s t h : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hh : 0 < h) (sites : Finset ℤ) (a : ℤ) :
    h*(∑ j ∈ sites, cauchyClippedDistanceWeight s t (h*((j : ℝ)-(a : ℝ)))) ≤
      8*(s/t)*(2+Real.log (t/s)) := by
  let g := cauchyClippedDistanceWeight s t
  let p (j : ℤ) : ℝ := h*((j : ℝ)-(a : ℝ))
  let cell (j : ℤ) := Ioc (p j-h/2) (p j+h/2)
  have ht : 0 < t := hs.trans_le hst
  have hg := integrable_cauchyClippedDistanceWeight hs ht
  have hg₀ := cauchyClippedDistanceWeight_nonneg hs.le ht.le
  have hCenter : p a = 0 := by simp [p]
  have hSpacing {j k : ℤ} (hjk : j < k) : p j+h/2 ≤ p k-h/2 := by
    have hInt : j+1 ≤ k := Int.add_one_le_iff.mpr hjk
    have hReal : (j : ℝ)+1 ≤ (k : ℝ) := by exact_mod_cast hInt
    have hMul := mul_le_mul_of_nonneg_left hReal hh.le
    dsimp only [p]
    linarith only [hMul]
  have hDisj {j k : ℤ} (hjk : j < k) : Disjoint (cell j) (cell k) := by
    apply Set.disjoint_left.mpr
    intro z hzj hzk
    exact (not_lt_of_ge (hzj.2.trans (hSpacing hjk))) hzk.1
  have hPair : Set.Pairwise (↑sites : Set ℤ) (Disjoint on cell) := by
    intro j _ k _ hNe
    rcases lt_or_gt_of_ne hNe with hjk | hkj
    · exact hDisj hjk
    · exact (hDisj hkj).symm
  have hReach (j : ℤ) : p j = 0 ∨ h ≤ |p j| := by
    rcases lt_trichotomy j a with hj | rfl | hj
    · right
      have h := hSpacing hj
      rw [hCenter] at h
      rw [abs_of_nonpos (by linarith only [h, hh])]
      linarith only [h]
    · exact Or.inl hCenter
    · right
      have h := hSpacing hj
      rw [hCenter] at h
      rw [abs_of_nonneg (by linarith only [h, hh])]
      linarith only [h]
  have hSumCell : (∑ j ∈ sites, ∫ z in cell j, g z) ≤ ∫ z, g z := by
    rw [← integral_biUnion_finset sites (fun _ _ => measurableSet_Ioc) hPair
      (fun _ _ => hg.integrableOn)]
    exact setIntegral_le_integral hg (ae_of_all _ hg₀)
  change h*(∑ j ∈ sites, g (p j)) ≤ _
  calc
    _ ≤ 4*(∑ j ∈ sites, ∫ z in cell j, g z) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mesh_mul_cauchyClippedDistanceWeight_le_cell hs ht hh (hReach j)
    _ ≤ 4*(∫ z, g z) := mul_le_mul_of_nonneg_left hSumCell (by norm_num)
    _ ≤ 4*(2*(s/t)*(2+Real.log (t/s))) :=
      mul_le_mul_of_nonneg_left (integral_cauchyClippedDistanceWeight_le hs hst) (by norm_num)
    _ = _ := by ring

end LevyProbe
