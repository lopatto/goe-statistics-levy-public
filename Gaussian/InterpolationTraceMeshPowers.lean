module

public import Gaussian.InterpolationTraceMeshEvent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! An explicit polynomial mesh preserves the microscopic inverse-height rate. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The common-driver Dyson modulus contributes at most N⁻³ on cells
of width N⁻¹⁶ when the scalar speed cutoff is N⁻⁷. -/
theorem dysonCellBound_le_inv_cube {N σ τ : ℝ} (hN : 3 ≤ N)
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ (N^16)⁻¹) :
    Real.sqrt (4*N^3*(σ*(N^7)⁻¹)^2+N*τ)+(2*N+1)*(σ*(N^7)⁻¹) ≤ (N^3)⁻¹ := by
  let A := σ*(N^7)⁻¹
  have hN₁ : 1 ≤ N := by linarith only [hN]
  have hN₀ : 0 < N := by linarith only [hN]
  have hA : 0 ≤ A := by positivity
  have hA₁ : A ≤ (N^7)⁻¹ := by unfold A; exact mul_le_of_le_one_left (by positivity) hσ₁
  have hPow (u v : ℕ) (h : u ≤ v) : (N^v)⁻¹ ≤ (N^u)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hN₁ h)
  have hS₁ : 4*N^3*A^2 ≤ 4*(N^10)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hA₁ 2) (by positivity)).trans ?_
    have hEq : 4*N^3*((N^7)⁻¹)^2 = 4*(N^11)⁻¹ := by field_simp [hN₀.ne'] <;> ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (hPow 10 11 (by decide)) (by norm_num)
  have hS₂ : N*τ ≤ (N^10)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hτ₁ hN₀.le).trans ?_
    have hEq : N*(N^16)⁻¹ = (N^15)⁻¹ := by field_simp [hN₀.ne'] <;> ring
    rw [hEq]
    exact hPow 10 15 (by decide)
  have hAux : 4*N^3*A^2+N*τ ≤ (3*(N^5)⁻¹)^2 := by
    have hEq : (3*(N^5)⁻¹)^2 = 9*(N^10)⁻¹ := by field_simp [hN₀.ne'] <;> ring
    rw [hEq]
    linarith only [hS₁,hS₂,show 0 ≤ (N^10)⁻¹ by positivity]
  have hSqrt : Real.sqrt (4*N^3*A^2+N*τ) ≤ 3*(N^5)⁻¹ := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,hAux⟩
  have hLinear : (2*N+1)*A ≤ 3*(N^5)⁻¹ := by
    refine (mul_le_mul (by linarith only [hN₁] : 2*N+1 ≤ 3*N) hA₁ hA (by positivity)).trans ?_
    have hEq : 3*N*(N^7)⁻¹ = 3*(N^6)⁻¹ := by field_simp [hN₀.ne'] <;> ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (hPow 5 6 (by decide)) (by norm_num)
  have hEnd : 6*(N^5)⁻¹ ≤ (N^3)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity : 0 < N^5) (by positivity : 0 < N^3)]
    have hSq : 6 ≤ N^2 := (by norm_num : (6 : ℝ) ≤ 3^2).trans (pow_le_pow_left₀ (by norm_num) hN 2)
    exact (mul_le_mul_of_nonneg_right hSq (by positivity : 0 ≤ N^3)).trans_eq (by ring)
  exact ((add_le_add hSqrt hLinear).trans_eq (by ring)).trans hEnd

/-- At every allowed microscopic height the additional mesh error fits a
single inverse-height unit of the local-law bound. -/
theorem interpolationTraceMesh_error_le_inv_height {N η τ C₀ C₁ X : ℝ} (hN : 4 ≤ N)
    (hη : N⁻¹ ≤ η) (hτ : τ ≤ (N^16)⁻¹) (hC₀ : C₀ ≤ (N^3)⁻¹) (hC₁ : C₁ ≤ (N^3)⁻¹)
    (hX : X ≤ (N^3)⁻¹) :
    (C₀+C₁+τ/η+X)/η^2 ≤ 1/(N*η) := by
  have hN₀ : 0 < N := by linarith only [hN]
  have hη₀ : 0 < η := (inv_pos.mpr hN₀).trans_le hη
  have hN₁ : 1 ≤ N := by linarith only [hN]
  have hInv : η⁻¹ ≤ N := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hN₀) hη
  have hT : τ/η ≤ (N^3)⁻¹ := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right hτ (inv_nonneg.mpr hη₀.le)).trans ?_
    have hEq : (N^16)⁻¹*N = (N^15)⁻¹ := by field_simp [hN₀.ne'] <;> ring
    refine ((mul_le_mul_of_nonneg_left hInv (by positivity)).trans_eq hEq).trans ?_
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN₁ (by decide))
  have hSum : C₀+C₁+τ/η+X ≤ 4*(N^3)⁻¹ := by linarith only [hC₀,hC₁,hT,hX]
  refine (div_le_div_of_nonneg_right hSum (sq_nonneg η)).trans ?_
  rw [div_le_div_iff₀ (sq_pos_of_pos hη₀) (mul_pos hN₀ hη₀),one_mul]
  have hSq : 4*(N^2)⁻¹ ≤ η := by
    have h := (div_le_div_of_nonneg_right hN (by positivity : 0 ≤ N^2))
    rw [show N/N^2 = N⁻¹ by field_simp [hN₀.ne'] <;> ring] at h
    have hInv : 4*(N^2)⁻¹ ≤ N⁻¹ := by simpa only [div_eq_mul_inv] using h
    exact hInv.trans hη
  have hEq : 4*(N^3)⁻¹*(N*η) = (4*(N^2)⁻¹)*η := by field_simp [hN₀.ne'] <;> ring
  rw [hEq,pow_two η]
  exact mul_le_mul_of_nonneg_right hSq hη₀.le

/-- The common Brownian time mesh has any prescribed polynomial tail,
including a polynomial number of cells. -/
theorem eventually_brownian_mesh_tail_le {C p D : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 < T → T ≤ ((n : ℝ)^16)⁻¹ →
      C*(n : ℝ)^p * Real.exp (-((((n : ℝ)^7)⁻¹)^2/(2*T))) ≤ (n : ℝ)^(-D) := by
  have hExp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p+D) (1/2) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hLim : Tendsto (fun n : ℕ => C*((n : ℝ)^(p+D)*Real.exp (-((1/2)*(n : ℝ))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,neg_mul] using hExp.const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℕ),hLim.eventually_lt_const zero_lt_one] with n hn hCut
  intro T hT hT₁
  let N := (n : ℝ)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hRate : N/2 ≤ ((N^7)⁻¹)^2/(2*T) := by
    refine (show N/2 ≤ N^2/2 by
      have h := mul_le_mul_of_nonneg_right hN₁ hN.le
      nlinarith only [h]).trans ?_
    rw [← show ((N^7)⁻¹)^2/(2*(N^16)⁻¹) = N^2/2 by field_simp [hN.ne'] <;> ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hT₁ (by norm_num))
  have hExp := Real.exp_le_exp.mpr (neg_le_neg hRate)
  refine (mul_le_mul_of_nonneg_left hExp (by positivity)).trans ?_
  have hE : C*N^p*Real.exp (-(N/2)) =
      (C*(N^(p+D)*Real.exp (-((1/2)*N))))*N^(-D) := by
    rw [show -(N/2) = -((1/2)*N) by ring,
      show N^p = N^(p+D)*N^(-D) by rw [← Real.rpow_add hN]; congr 1; ring]
    ring
  rw [hE]
  exact (mul_le_mul_of_nonneg_right hCut.le (Real.rpow_nonneg hN.le _)).trans_eq (one_mul _)

end LevyProbe
