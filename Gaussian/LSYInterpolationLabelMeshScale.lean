module

public import Gaussian.InterpolationTraceUniformBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A polynomial label grid resolves all energies inside the original bulk margins. -/

@[expose] public section

noncomputable section

open Filter Set

namespace LevyProbe

/-- The absolute starting norm controls the full path and the two endpoints
on one label mesh, with room for the shrinking deterministic bulk. -/
theorem eventually_lsy_interpolation_labelMesh_scale
    {A C a q q' : ℝ} {m : ℕ} (hm : A+2 < (m : ℝ)) (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : 0 < a) (hq : q < q') (hq' : 0 ≤ q') :
    let k := m+4
    ∀ᶠ n : ℕ in atTop, ∀ G : ℝ, 0 < G → (n : ℝ)⁻¹ ≤ G^2 →
      ∃ L ≥ 0, Real.sqrt (n : ℝ)*C*((n : ℝ)^A+1) ≤ L ∧
        L*((n : ℝ)^k)⁻¹ ≤ ((n : ℝ)^3)⁻¹ ∧
        q'*(L*((n : ℝ)^k)⁻¹) ≤ (q'-q)*(a*G) := by
  intro k
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := hCast.eventually_ge_atTop (2*C)
  have hA₀ : 0 < (q'-q)*a/(q'+1) := div_pos (mul_pos (sub_pos.mpr hq) ha) (by linarith only [hq'])
  have hQ := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (7/2 : ℝ))).comp hCast).eventually_le_const hA₀
  filter_upwards [eventually_ge_atTop (1 : ℕ),hGrow,hQ] with n hn hGrow hQ
  intro G hG hIG
  let N := (n : ℝ)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hRoot : Real.sqrt N ≤ N := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hN.le,by nlinarith only [mul_le_mul_of_nonneg_right hN₁ hN.le]⟩
  let L := N^m
  have hNInv : N^(-(1/2 : ℝ)) ≤ G := by
    apply (sq_le_sq₀ (Real.rpow_nonneg hN.le _) hG.le).1
    rw [← Real.rpow_natCast,← Real.rpow_mul hN.le]
    rw [show -(1/2 : ℝ)*((2 : ℕ) : ℝ) = (-1 : ℝ) by norm_num,Real.rpow_neg_one]
    exact hIG
  have hPow : L*(N^k)⁻¹ = (N^4)⁻¹ := by
    unfold L k
    rw [pow_add,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ hN.ne'),mul_one]
  have hRate : Real.sqrt N*C*(N^A+1) ≤ L := by
    have hA₁ : 1 ≤ N^A := Real.one_le_rpow hN₁ hA
    have hOne : N^A+1 ≤ 2*N^A := by linarith only [hA₁]
    have hUp := mul_le_mul (mul_le_mul_of_nonneg_right hRoot hC) hOne (by positivity) (by positivity)
    calc
      _ ≤ N*C*(2*N^A) := hUp
      _ = (2*C)*N^(A+1) := by rw [Real.rpow_add hN,Real.rpow_one]; ring
      _ ≤ N*N^(A+1) := mul_le_mul_of_nonneg_right hGrow (by positivity)
      _ = N^(A+2) := by rw [Real.rpow_add hN,Real.rpow_add hN,Real.rpow_one,Real.rpow_two]; ring
      _ ≤ L := by
        rw [show L = N^(m:ℝ) from (Real.rpow_natCast N m).symm]
        exact Real.rpow_le_rpow_of_exponent_le hN₁ hm.le
  refine ⟨L,by positivity,hRate,?_ ,?_⟩
  · rw [hPow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN₁ (by norm_num))
  · rw [hPow,← Real.rpow_natCast,← Real.rpow_neg hN.le]
    have h₄ : -((4:ℕ):ℝ) = -(7/2)-1/2 := by norm_num
    rw [h₄,Real.rpow_sub hN,div_eq_mul_inv,← Real.rpow_neg hN.le]
    have hQ' : N^(-(7/2 : ℝ)) ≤ (q'-q)*a/(q'+1) := hQ
    have hCoef : q'*N^(-(7/2 : ℝ)) ≤ (q'-q)*a := by
      have h := (le_div_iff₀ (by linarith only [hq'] : 0 < q'+1)).1 hQ'
      nlinarith only [h,show 0 ≤ N^(-(7/2 : ℝ)) by positivity]
    calc
      _ = (q'*N^(-(7/2 : ℝ)))*N^(-(1/2 : ℝ)) := by ring
      _ ≤ ((q'-q)*a)*G := mul_le_mul hCoef hNInv (by positivity) (by positivity)
      _ = _ := by ring

end LevyProbe
