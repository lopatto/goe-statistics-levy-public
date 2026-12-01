module

public import Gaussian.NativeCDFPowerRate

/-! The mixed two-height cumulative error has the same microscopic power rate. -/

@[expose] public section

noncomputable section

open Filter Set

namespace LevyProbe

/-- The exact mixed Cauchy-count error is below every larger microscopic
power. The polynomial support cutoff can be chosen after the source exponent. -/
theorem eventually_interpolationAbsoluteCDF_error_le_rpow
    {A U W σ ε : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hAU : 2*U ≤ A) (hσ : 0 < σ) (hσε : σ < ε)
    (p : ℕ) (hpA : A+2 ≤ (p : ℝ)) (hp4 : 4 ≤ (p : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ R ≤ (n : ℝ)^A+(n : ℝ)^2+1,
      let N := (n : ℝ)
      let η := N^(σ-1)
      let B := W*N^σ/N
      let Y := N^p
      4*η*(2*U+B/η)+3*(B/Real.pi)*Real.log (Y/η)+
        (2*R+s/Y)/(Real.pi*Y)+s/(2*Real.pi*Y^2) ≤ N^(ε-1) := by
  let C := 3*W*(p : ℝ)/4
  have hC : 0 ≤ C := by unfold C; positivity
  have hOld := eventually_nativeAbsoluteCDF_error_le_rpow (H := 1) (L := W) (U := 0) (C := C)
    zero_lt_one le_rfl hA hW le_rfl hC hσ hσε p hpA hp4
  filter_upwards [eventually_ge_atTop (1 : ℕ),hOld] with n hn hOld
  intro s hs R hR N η B Y
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hη : 0 < η := Real.rpow_pos_of_pos hN _
  have hY₁ : 1 ≤ Y := one_le_pow₀ hN₁
  have hY : 0 < Y := zero_lt_one.trans_le hY₁
  have hBη : B = W*η := by unfold B η; rw [Real.rpow_sub hN,Real.rpow_one,mul_div_assoc]
  have hS : s/Y ≤ Real.sqrt s := by
    have hSq : s^2 ≤ s := by nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
    exact (div_le_self hs.1 hY₁).trans ((Real.le_sqrt hs.1 hs.1).2 hSq)
  have hOld := hOld s hs
  dsimp only at hOld
  simp only [zero_mul,zero_div,zero_add] at hOld
  have hLog : Real.log (Y/η) = Real.log (1/η)+(p : ℝ)*Real.log N := by
    rw [Real.log_div hY.ne' hη.ne',Real.log_div one_ne_zero hη.ne',Real.log_one,zero_sub]
    have hYlog : Real.log Y = (p : ℝ)*Real.log N := by unfold Y; rw [← Real.rpow_natCast,Real.log_rpow hN]
    rw [hYlog]
    ring
  have hLogTerm : 3*(B/Real.pi)*Real.log (Y/η) =
      3*(B/Real.pi)*Real.log (1/η)+4*η*(C*Real.log N)/Real.pi := by
    rw [hLog,hBη]
    unfold C
    ring
  rw [hLogTerm]
  have hBulk : 4*η*(2*U+B/η) ≤ 4*η*(A+B/η) :=
    mul_le_mul_of_nonneg_left (add_le_add hAU le_rfl) (by positivity)
  have hHigh : (2*R+s/Y)/(Real.pi*Y) ≤
      (2*(N^A+N^2+1)+Real.sqrt s)/(Real.pi*Y) :=
    div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hR (by norm_num)) hS) (by positivity)
  linarith only [hBulk,hHigh,hOld]

end LevyProbe
