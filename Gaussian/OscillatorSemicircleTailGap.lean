module

public import Gaussian.OscillatorSemicircle
public import Gaussian.HermiteNormalizedEnergy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exact semicircle shell estimate in terms of the oscillator gap. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The semicircle tail below the turning point is at most the gap times
its square root divided by the turning radius and π. -/
theorem integral_Ioi_oscillatorSemicircleDensity_le_gap {n : ℕ}
    (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (hGap : 1 ≤ hermiteOscillatorGap n x) :
    let q := hermiteOscillatorGap n x
    (∫ y in Ioi x, oscillatorSemicircleDensity n y) ≤
      q*Real.sqrt q/(Real.pi*Real.sqrt (2*(n : ℝ))) := by
  intro q
  let A := Real.sqrt (2*(n : ℝ))
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hAs : A^2=2*(n : ℝ) := Real.sq_sqrt (by positivity)
  have hq : 2*(n : ℝ)-x^2 = q-1 := by unfold q hermiteOscillatorGap; ring
  have hxA : x ≤ A := (sq_le_sq₀ hx hA.le).1 (by
    rw [hAs]
    linarith only [hGap,hq])
  have hD : oscillatorSemicircleDensity n x ≤ Real.sqrt q/Real.pi := by
    unfold oscillatorSemicircleDensity
    rw [hq]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self _ (by norm_num))) Real.pi_pos.le
  have hW : A-x ≤ q/A := by
    have hDen := add_pos_of_pos_of_nonneg hA hx
    have he : A-x=(q-1)/(A+x) := (eq_div_iff hDen.ne').2 (by nlinarith only [hAs,hq])
    rw [he]
    exact (div_le_div_of_nonneg_right (sub_le_self _ (by norm_num)) hDen.le).trans
      (div_le_div_of_nonneg_left (zero_le_one.trans hGap) hA (le_add_of_nonneg_right hx))
  refine (integral_Ioi_oscillatorSemicircleDensity_le n hx hxA).trans
    ((mul_le_mul hD hW (sub_nonneg.mpr hxA) (by positivity)).trans_eq ?_)
  change (Real.sqrt q/Real.pi)*(q/A) = q*Real.sqrt q/(Real.pi*A)
  ring

/-- At the fixed Airy-scale cutoff the reference semicircle tail is at most four. -/
theorem integral_Ioi_oscillatorSemicircleDensity_le_four_of_gap {n : ℕ}
    (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (hGap : 1 ≤ hermiteOscillatorGap n x)
    (hCut : hermiteOscillatorGap n x ≤ 4*(2*(n : ℝ)+1)^(1/3 : ℝ)) :
    (∫ y in Ioi x, oscillatorSemicircleDensity n y) ≤ 4 := by
  let N := (n : ℝ)
  let B := 2*N+1
  let A := Real.sqrt (2*N)
  let Q := 4*B^(1/3 : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hB : 0 < B := by unfold B; positivity
  have hQ : 0 ≤ Q := mul_nonneg (by norm_num) (Real.rpow_nonneg hB.le _)
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hTail := integral_Ioi_oscillatorSemicircleDensity_le_gap hn hx hGap
  refine hTail.trans ((div_le_div_of_nonneg_right
    (mul_le_mul hCut (Real.sqrt_le_sqrt hCut) (Real.sqrt_nonneg _) hQ) (by positivity)).trans ?_)
  have hS : Real.sqrt (B^(1/3 : ℝ)) = B^(1/6 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hB.le]
    norm_num
  have hProd : Q*Real.sqrt Q = 8*Real.sqrt B := by
    unfold Q
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),hS,
      show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    calc
      _ = 8*(B^(1/3 : ℝ)*B^(1/6 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hB,Real.sqrt_eq_rpow]; norm_num
  change Q*Real.sqrt Q/(Real.pi*A) ≤ 4
  rw [hProd]
  have hRatio : Real.sqrt B ≤ (3/2)*A := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt hB.le,mul_pow,Real.sq_sqrt (show 0 ≤ 2*N by positivity)]
    unfold B
    linarith only [hN₁]
  apply (div_le_iff₀ (mul_pos Real.pi_pos hA)).2
  have hπ := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (show 0 ≤ A by positivity)
  linarith only [hRatio,hπ]

end LevyProbe
