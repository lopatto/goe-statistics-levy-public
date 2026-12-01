module

public import Gaussian.HermiteOscillatorSemicircleComparison
public import Gaussian.HermiteOscillatorPrimitives
import Gaussian.GOEHermiteSign
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-! The integrated Hermite semicircle comparison below the turning region. -/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped BigOperators Interval

namespace LevyProbe

theorem continuous_hermiteProjectionDiagonal (n : ℕ) : Continuous (hermiteProjectionDiagonal n) := by
  unfold hermiteProjectionDiagonal hermiteProjectionKernel
  exact continuous_finsetSum _ fun i _ =>
    (continuous_hermiteFunction i).mul (continuous_hermiteFunction i)

theorem integrable_hermiteProjectionDiagonal (n : ℕ) : Integrable (hermiteProjectionDiagonal n) := by
  unfold hermiteProjectionDiagonal hermiteProjectionKernel
  exact integrable_finsetSum _ fun i _ => integrable_hermiteFunction_mul i i

theorem hermiteProjectionDiagonal_nonneg (n : ℕ) (x : ℝ) : 0 ≤ hermiteProjectionDiagonal n x := by
  unfold hermiteProjectionDiagonal hermiteProjectionKernel
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem hermiteProjectionDiagonal_neg (n : ℕ) (x : ℝ) :
    hermiteProjectionDiagonal n (-x) = hermiteProjectionDiagonal n x := by
  unfold hermiteProjectionDiagonal hermiteProjectionKernel
  apply Finset.sum_congr rfl
  intro i _
  simp only [hermiteFunction_neg,← pow_two,mul_pow,← pow_mul]
  rw [Nat.mul_comm i 2,pow_mul]
  norm_num

theorem integral_hermiteProjectionDiagonal (n : ℕ) :
    (∫ x, hermiteProjectionDiagonal n x) = (n : ℝ) := by
  unfold hermiteProjectionDiagonal hermiteProjectionKernel
  rw [integral_finsetSum _ fun i _ => integrable_hermiteFunction_mul i i]
  simp [integral_hermiteFunction_mul_hermiteFunction]

/-- A logarithmic bound for the integrated bulk difference of the
Hermite projection and the semicircle in oscillator coordinates. -/
theorem abs_intervalIntegral_hermiteProjectionDiagonal_sub_semicircle_le {n : ℕ}
    (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (hGap : 1 ≤ hermiteOscillatorGap n x)
    (hSmall : x/(hermiteOscillatorGap n x*Real.sqrt (hermiteOscillatorGap n x)) ≤ 1/2) :
    |∫ y in 0..x, hermiteProjectionDiagonal n y-oscillatorSemicircleDensity n y| ≤
      3*Real.log (2*(n : ℝ)+1)+6+7*Real.pi/2 := by
  let q := hermiteOscillatorGap n
  let N := (n : ℝ)
  let F := fun y => hermiteProjectionDiagonal n y-oscillatorSemicircleDensity n y
  let A := fun y => 6*(y/q y)
  let B := fun y => (2/N)*Real.sqrt (q y)
  let C := fun y => 7*(Real.sqrt (q y))⁻¹
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hq (y : ℝ) (hy : y ∈ Icc 0 x) : q x ≤ q y := by
    unfold q hermiteOscillatorGap
    exact sub_le_sub_left (pow_le_pow_left₀ hy.1 hy.2 2) _
  have hqp (y : ℝ) (hy : y ∈ Icc 0 x) : 0 < q y :=
    zero_lt_one.trans_le (hGap.trans (hq y hy))
  have hPos : 0 < q x := zero_lt_one.trans_le hGap
  have hPoint (y : ℝ) (hy : y ∈ Icc 0 x) : |F y| ≤ A y+B y+C y := by
    have h := hq y hy
    have hLower : 1 ≤ q y := hGap.trans h
    have hs := mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (hqp y hy).le
    have hDen : 0 < q x*Real.sqrt (q x) := mul_pos hPos (Real.sqrt_pos.2 hPos)
    have hCond : y/(q y*Real.sqrt (q y)) ≤ 1/2 :=
      ((div_le_div_of_nonneg_right hy.2 (mul_nonneg (hqp y hy).le (Real.sqrt_nonneg _))).trans
        (div_le_div_of_nonneg_left hx hDen hs)).trans hSmall
    have hComp := abs_hermiteProjectionDiagonal_sub_oscillatorSemicircleDensity_le hn hy.1 hLower hCond
    refine hComp.trans_eq ?_
    unfold A B C
    ring
  have hqc : Continuous q := by unfold q hermiteOscillatorGap; fun_prop
  have hA : ContinuousOn (fun y => y/q y) (Icc 0 x) :=
    continuous_id.continuousOn.div hqc.continuousOn (fun y hy => (hqp y hy).ne')
  have hB : Continuous (fun y => Real.sqrt (q y)) := Real.continuous_sqrt.comp hqc
  have hC : ContinuousOn (fun y => (Real.sqrt (q y))⁻¹) (Icc 0 x) :=
    hB.continuousOn.inv₀ (fun y hy => (Real.sqrt_pos.2 (hqp y hy)).ne')
  have hF : Continuous F :=
    (continuous_hermiteProjectionDiagonal n).sub (continuous_oscillatorSemicircleDensity n)
  have hAI : IntervalIntegrable A volume 0 x := (hA.const_mul 6).intervalIntegrable_of_Icc hx
  have hBI : IntervalIntegrable B volume 0 x := (hB.const_mul (2/N)).intervalIntegrable 0 x
  have hCI : IntervalIntegrable C volume 0 x := (hC.const_mul 7).intervalIntegrable_of_Icc hx
  have hIA :
      (∫ y in 0..x, A y) ≤ 3*Real.log (2*N+1) := by
    unfold A
    rw [intervalIntegral.integral_const_mul]
    have h := intervalIntegral_hermiteOscillatorGap_linear_div_le n hx hGap
    linarith only [h]
  have hIB : (∫ y in 0..x, B y) ≤ 6 := by
    unfold B
    rw [intervalIntegral.integral_const_mul]
    have h := intervalIntegral_sqrt_hermiteOscillatorGap_le hn hx hPos.le
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp [hN.ne']
    ring
  have hIC : (∫ y in 0..x, C y) ≤ 7*Real.pi/2 := by
    unfold C
    rw [intervalIntegral.integral_const_mul]
    have h := intervalIntegral_inv_sqrt_hermiteOscillatorGap_le n hx hPos
    linarith only [h]
  change |∫ y in 0..x, F y| ≤ _
  calc
    _ ≤ ∫ y in 0..x, |F y| := intervalIntegral.abs_integral_le_integral_abs hx
    _ ≤ ∫ y in 0..x, A y+B y+C y :=
      intervalIntegral.integral_mono_on hx (hF.abs.intervalIntegrable 0 x)
        ((hAI.add hBI).add hCI) hPoint
    _ = (∫ y in 0..x, A y)+(∫ y in 0..x, B y)+(∫ y in 0..x, C y) := by
      rw [intervalIntegral.integral_add (hAI.add hBI) hCI,intervalIntegral.integral_add hAI hBI]
    _ ≤ _ := add_le_add (add_le_add hIA hIB) hIC

end LevyProbe
