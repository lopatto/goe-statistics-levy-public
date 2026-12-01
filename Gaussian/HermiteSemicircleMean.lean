module

public import Gaussian.HermiteSemicircleBulkIntegral
public import Gaussian.EqualMassCDFBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds

/-! Uniform comparison of the Hermite expected count with semicircle mass. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace LevyProbe

private theorem exists_hermite_bulk_cutoff {n : ℕ} (hn : 0 < n) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 2/3) (hSize : 12 ≤ (n : ℝ)^(3*τ)) :
    ∃ R ≥ 0, 1 ≤ hermiteOscillatorGap n R ∧
      R/(hermiteOscillatorGap n R*Real.sqrt (hermiteOscillatorGap n R)) ≤ 1/2 ∧
      (∫ y in Ioi R, oscillatorSemicircleDensity n y) ≤ (n : ℝ)^(3*τ/2) := by
  let N := (n : ℝ)
  let α := 1/3+τ
  let G := N^α
  let A := Real.sqrt (2*N)
  let R := Real.sqrt (2*N+1-G)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hα : 0 < α := by unfold α; linarith only [hτ]
  have hα' : α ≤ 1 := by unfold α; linarith only [hτ']
  have hG : 1 ≤ G := Real.one_le_rpow hN₁ hα.le
  have hGpos : 0 < G := zero_lt_one.trans_le hG
  have hG' : G ≤ N := (Real.rpow_le_rpow_of_exponent_le hN₁ hα').trans_eq (Real.rpow_one _)
  have hRnn : 0 ≤ R := Real.sqrt_nonneg _
  have hRe : R^2=2*N+1-G := Real.sq_sqrt (by linarith only [hG',hN])
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hAe : A^2=2*N := Real.sq_sqrt (by positivity)
  have hRA : R ≤ A := Real.sqrt_le_sqrt (by linarith only [hG])
  have hGap : hermiteOscillatorGap n R = G := by
    unfold hermiteOscillatorGap
    change 2*N+1-R^2=G
    rw [hRe]
    ring
  refine ⟨R,hRnn,hGap.symm ▸ hG,?_,?_⟩
  · rw [hGap]
    have hCube : G^3=N*N^(3*τ) := by
      have he : G^3 = N^(α*(3 : ℝ)) := (Real.rpow_mul_natCast hN.le α (3 : ℕ)).symm
      rw [he,show α*(3 : ℝ) = 1+3*τ by unfold α; ring,Real.rpow_add hN,Real.rpow_one]
    have hProd : 12*N ≤ G^3 := by
      rw [hCube,mul_comm N]
      exact mul_le_mul_of_nonneg_right hSize hN.le
    have hSq : R^2≤3*N := by linarith only [hRe,hG,hN]
    apply (sq_le_sq₀ (div_nonneg hRnn (mul_nonneg hGpos.le (Real.sqrt_nonneg _)))
      (by norm_num : 0 ≤ (1/2 : ℝ))).1
    rw [div_pow,mul_pow,Real.sq_sqrt hGpos.le]
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hGpos) hGpos)).2
    nlinarith only [hProd,hSq]
  · have hTail := integral_Ioi_oscillatorSemicircleDensity_le n hRnn hRA
    have hD : oscillatorSemicircleDensity n R ≤ Real.sqrt G := by
      unfold oscillatorSemicircleDensity
      change Real.sqrt (2*N-R^2)/Real.pi ≤ _
      rw [hRe]
      have hRoot : Real.sqrt (2*N-(2*N+1-G)) ≤ Real.sqrt G := Real.sqrt_le_sqrt (by linarith)
      have hπ : 1 ≤ Real.pi := (by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le
      exact (div_le_div_of_nonneg_right hRoot Real.pi_pos.le).trans (div_le_self (Real.sqrt_nonneg _) hπ)
    have hWidth : A-R ≤ G/Real.sqrt N := by
      have hAS : Real.sqrt N ≤ A := Real.sqrt_le_sqrt (by linarith only [hN])
      have hD : 0 < A+R := add_pos_of_pos_of_nonneg hA hRnn
      have hW : A-R=(G-1)/(A+R) := (eq_div_iff hD.ne').2 (by nlinarith only [hAe,hRe])
      rw [hW]
      exact (div_le_div_of_nonneg_right (by linarith) hD.le).trans
        (div_le_div_of_nonneg_left hGpos.le (Real.sqrt_pos.2 hN)
          (hAS.trans (le_add_of_nonneg_right hRnn)))
    refine hTail.trans ((mul_le_mul hD hWidth (sub_nonneg.mpr hRA) (Real.sqrt_nonneg _)).trans_eq ?_)
    have hGS : Real.sqrt G = N^(α/2) := by
      unfold G
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
      congr 1
      ring
    rw [hGS,Real.sqrt_eq_rpow]
    unfold G
    rw [← mul_div_assoc,← Real.rpow_add hN,← Real.rpow_sub hN]
    congr 1
    unfold α
    ring

/-- Uniform deterministic count comparison for the expected GUE
oscillator density, including energies in and beyond both edge regions. -/
theorem eventually_abs_hermiteProjectionDiagonal_left_mass_sub_oscillatorSemicircle_le
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : ℝ,
      |(∫ x in Iio E, hermiteProjectionDiagonal n x)-
        (∫ x in Iio E, oscillatorSemicircleDensity n x)| ≤ (n : ℝ)^ε := by
  let τ := min (ε/4) (1/6)
  let β := 3*τ/2
  let C := 3*((3 : ℝ)^τ/τ)+6+7*Real.pi/2+1
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ' : τ ≤ 2/3 := (min_le_right _ _).trans (by norm_num)
  have hβ : 0 < β := by unfold β; positivity
  have hτβ : τ ≤ β := by unfold β; linarith only [hτ]
  have hβε : β < ε := by
    have h := min_le_left (ε/4) (1/6 : ℝ)
    unfold β τ
    linarith only [h,hε]
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSize := ((tendsto_rpow_atTop (show 0 < 3*τ by positivity)).comp hCast).eventually_ge_atTop 12
  have hSize' := ((tendsto_rpow_atTop (sub_pos.mpr hβε)).comp hCast).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (1 : ℕ),hSize,hSize'] with n hn hSize hSize'
  intro E
  let N := (n : ℝ)
  let A := 3*Real.log (2*N+1)+6+7*Real.pi/2
  have hnPos : 0 < n := hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hA : 0 ≤ A := by
    unfold A
    have hL := Real.log_nonneg (show 1 ≤ 2*N+1 by linarith only [hN])
    positivity
  obtain ⟨R,hR,hGap,hCorr,hTail⟩ := exists_hermite_bulk_cutoff hnPos hτ hτ' hSize
  have hBulk (x : ℝ) (hx : x ∈ Icc 0 R) :
      |∫ y in 0..x, hermiteProjectionDiagonal n y-oscillatorSemicircleDensity n y| ≤ A := by
    let q := hermiteOscillatorGap n
    have hq : q R ≤ q x :=
      sub_le_sub_left (pow_le_pow_left₀ hx.1 hx.2 2) _
    have hqx : 0 < q x := zero_lt_one.trans_le (hGap.trans hq)
    have hqR : 0 < q R := zero_lt_one.trans_le hGap
    have hD : q R*Real.sqrt (q R) ≤ q x*Real.sqrt (q x) :=
      mul_le_mul hq (Real.sqrt_le_sqrt hq) (Real.sqrt_nonneg _) hqx.le
    have hC : x/(q x*Real.sqrt (q x)) ≤ 1/2 :=
      ((div_le_div_of_nonneg_right hx.2 (mul_nonneg hqx.le (Real.sqrt_nonneg _))).trans
        (div_le_div_of_nonneg_left hR (mul_pos hqR (Real.sqrt_pos.2 hqR)) hD)).trans hCorr
    exact abs_intervalIntegral_hermiteProjectionDiagonal_sub_semicircle_le hnPos hx.1 (hGap.trans hq) hC
  have hK := abs_leftHalfLine_integral_sub_le_of_even_equal_mass
    (integrable_hermiteProjectionDiagonal n) (integrable_oscillatorSemicircleDensity n)
    (hermiteProjectionDiagonal_nonneg n) (oscillatorSemicircleDensity_nonneg n)
    (hermiteProjectionDiagonal_neg n) (oscillatorSemicircleDensity_neg n)
    ((integral_hermiteProjectionDiagonal n).trans (integral_oscillatorSemicircleDensity n hnPos).symm)
    hR hA hBulk hTail E
  rw [← integral_Iic_eq_integral_Iio,← integral_Iic_eq_integral_Iio]
  refine hK.trans ?_
  have hLog : Real.log (2*N+1) ≤ ((3 : ℝ)^τ/τ)*N^β := by
    have h := Real.log_le_rpow_div (show 0 ≤ 2*N+1 by positivity) hτ
    have hCmp : (2*N+1)^τ ≤ (3*N)^τ :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hN₁]) hτ.le
    refine h.trans ((div_le_div_of_nonneg_right hCmp hτ.le).trans ?_)
    calc
      (3*N)^τ/τ = ((3 : ℝ)^τ/τ)*N^τ := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (3 : ℝ)) hN.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ hτβ) (by positivity)
  have hOne : 1 ≤ N^β := Real.one_le_rpow hN₁ hβ.le
  have hFixed := mul_le_mul_of_nonneg_left hOne (show 0 ≤ (6 : ℝ)+7*Real.pi/2 by positivity)
  have hBig : A+N^β ≤ C*N^β := by
    unfold A C
    nlinarith only [hLog,hFixed]
  have hRate : C*N^β ≤ N^ε := by
    have h := mul_le_mul_of_nonneg_right (show C ≤ N^(ε-β) from hSize') (Real.rpow_nonneg hN.le β)
    refine h.trans_eq ?_
    rw [← Real.rpow_add hN]
    congr 1
    ring
  exact hBig.trans hRate

end LevyProbe
