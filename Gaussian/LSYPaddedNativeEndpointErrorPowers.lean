module

public import Gaussian.DysonPaddedDilation

/-! The original propagation, center and padding errors vanish after microscopic unfolding. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The paired native microscopic error has the smallest of the three
positive comparison powers and the LSY v4 padding power. All constants
are uniform over the actual endpoint and retained ranks. -/
theorem lsy_padded_native_endpoint_error_le_power {n : ℕ}
    {ρ c d e θ CFlow CShift CCenter flow shift : ℝ}
    (hρ : 0 ≤ ρ) (hCFlow : 0 ≤ CFlow) (hCShift : 0 ≤ CShift) (hCCenter : 0 ≤ CCenter)
    (hc : θ ≤ c) (hd : θ ≤ d) (he : θ ≤ e) (hPad : θ ≤ 99) (hθ : 0 ≤ θ)
    (pos center : Bool → ℝ) :
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    (∀ b, pos b ≤ N^(-100:ℝ)) →
    (∀ b, center b ≤ CCenter*M^(-1-e)) →
    flow ≤ CFlow*M^(-1-c) → shift ≤ CShift*M^(-d) →
    M*ρ*flow+shift+N*ρ*(pos true+pos false)+M*ρ*(center true+center false) ≤
      (ρ*CFlow+CShift+2*ρ+2*ρ*CCenter)*N^(-θ) := by
  intro N M hPos hCtr hFlow hShift
  have hN : 0 < N := by unfold N; positivity
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast Nat.succ_pos n
  have hM : 0 < M := by unfold M; positivity
  have hNM : N ≤ M := by unfold N M; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hCompare {w : ℝ} (hw : θ ≤ w) : M^(-w) ≤ N^(-θ) :=
    (Real.rpow_le_rpow_of_nonpos hN hNM (neg_nonpos.mpr (hθ.trans hw))).trans
      (Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hw))
  have hPow {z : ℝ} (hz : 0 < z) (p : ℝ) : z*z^(-1-p) = z^(-p) := by
    calc
      _ = z^(1:ℝ)*z^(-1-p) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hz,show (1:ℝ)+(-1-p)= -p by ring]
  have hA : M*ρ*flow ≤ ρ*CFlow*N^(-θ) := by
    calc
      _ ≤ M*ρ*(CFlow*M^(-1-c)) := mul_le_mul_of_nonneg_left hFlow (mul_nonneg hM.le hρ)
      _ = ρ*CFlow*(M*M^(-1-c)) := by ring
      _ = ρ*CFlow*M^(-c) := by rw [hPow hM]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hCompare hc) (mul_nonneg hρ hCFlow)
  have hB : shift ≤ CShift*N^(-θ) :=
    hShift.trans (mul_le_mul_of_nonneg_left (hCompare hd) hCShift)
  have hP : N*ρ*(pos true+pos false) ≤ 2*ρ*N^(-θ) := by
    calc
      _ ≤ N*ρ*(N^(-100:ℝ)+N^(-100:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hPos true) (hPos false)) (mul_nonneg hN.le hρ)
      _ = 2*ρ*(N*N^(-1-99:ℝ)) := by rw [show (-1-99:ℝ) = (-100:ℝ) by norm_num]; ring
      _ = 2*ρ*N^(-99:ℝ) := by rw [hPow hN]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hPad)) (by positivity)
  have hC : M*ρ*(center true+center false) ≤ 2*ρ*CCenter*N^(-θ) := by
    calc
      _ ≤ M*ρ*(CCenter*M^(-1-e)+CCenter*M^(-1-e)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hCtr true) (hCtr false)) (mul_nonneg hM.le hρ)
      _ = 2*ρ*CCenter*(M*M^(-1-e)) := by ring
      _ = 2*ρ*CCenter*M^(-e) := by rw [hPow hM]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hCompare he) (by positivity)
  exact (add_le_add (add_le_add (add_le_add hA hB) hP) hC).trans_eq (by ring)

end LevyProbe
