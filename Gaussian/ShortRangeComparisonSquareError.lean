module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A Brownian comparison-energy square leaves only integrable cubic mesh errors. -/

@[expose] public section

set_option autoImplicit false

namespace LevyProbe

/-- The product of the two squared-energy error factors is controlled by
quadratic time and cubic position increments. The Brownian displacement
and the position displacement differ by at most a bounded drift step. -/
theorem abs_shortRangeComparisonSquareError_le
    {dw df dx b g Δ M : ℝ} (hM : 0 ≤ M) (hΔ : 0 ≤ Δ) (hStep : Δ ≤ 1)
    (hW : |dw| ≤ M*Δ) (hPosition : |dx-b| ≤ M*Δ) (hGrad : |g| ≤ M)
    (hValue : |df| ≤ M*(Δ+|dx|)) (hLinear : |df-g*dx| ≤ M*(Δ+dx^2)) :
    |dw-df+g*b| * |dw-df-g*b| ≤ (2*M+M^2)^2*(Δ^2+2*Δ*|dx|+2*|dx|^3) := by
  let K := 2*M+M^2
  let r := |dx|
  have hr : 0 ≤ r := abs_nonneg _
  have hK : 0 ≤ K := by unfold K; positivity
  have hKM : M ≤ K := by unfold K; nlinarith only [hM,sq_nonneg M]
  have hK₂ : 2*M ≤ K := by unfold K; exact le_add_of_nonneg_right (sq_nonneg M)
  have hDrift : |g*(dx-b)| ≤ M^2*Δ := by
    rw [abs_mul,pow_two,mul_assoc]
    exact (mul_le_mul_of_nonneg_right hGrad (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hPosition hM)
  have hB : |b| ≤ r+M*Δ := by
    rw [show b = dx-(dx-b) by ring]
    exact (abs_sub _ _).trans (add_le_add le_rfl hPosition)
  have hG : |g*b| ≤ M*r+M^2*Δ := by
    rw [abs_mul]
    refine ((mul_le_mul_of_nonneg_right hGrad (abs_nonneg b)).trans (mul_le_mul_of_nonneg_left hB hM)).trans_eq ?_
    ring
  have h₁ : |dw-df+g*b| ≤ K*(Δ+r^2) := by
    rw [show dw-df+g*b = (dw-(df-g*dx))-g*(dx-b) by ring]
    calc
      _ ≤ |dw-(df-g*dx)| + |g*(dx-b)| := abs_sub _ _
      _ ≤ |dw| + |df-g*dx| + |g*(dx-b)| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ M*Δ+M*(Δ+dx^2)+M^2*Δ := add_le_add (add_le_add hW hLinear) hDrift
      _ = K*Δ+M*r^2 := by dsimp only [K,r]; rw [sq_abs]; ring
      _ ≤ K*(Δ+r^2) := by rw [mul_add]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hKM (sq_nonneg _))
  have h₂ : |dw-df-g*b| ≤ K*(Δ+r) := by
    calc
      _ ≤ |dw-df| + |g*b| := abs_sub _ _
      _ ≤ |dw| + |df| + |g*b| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ M*Δ+M*(Δ+r)+(M*r+M^2*Δ) := add_le_add (add_le_add hW hValue) hG
      _ = K*Δ+(2*M)*r := by dsimp only [K]; ring
      _ ≤ K*(Δ+r) := by rw [mul_add]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hK₂ hr)
  have hSquare : r^2 ≤ r+r^3 := by
    by_cases h : r ≤ 1
    · have hle := mul_le_mul_of_nonneg_left h hr
      nlinarith only [hle,pow_nonneg hr 3]
    · have hle := mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg r)
      nlinarith only [hle,hr]
  have hMixed : Δ*r^2 ≤ Δ*r+r^3 := by
    have hle := mul_le_mul_of_nonneg_left hSquare hΔ
    have hle' := mul_le_mul_of_nonneg_right hStep (pow_nonneg hr 3)
    nlinarith only [hle,hle']
  calc
    _ ≤ (K*(Δ+r^2))*(K*(Δ+r)) := mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg hK (by positivity))
    _ = K^2*((Δ+r^2)*(Δ+r)) := by ring
    _ ≤ K^2*(Δ^2+2*Δ*r+2*r^3) := mul_le_mul_of_nonneg_left (by nlinarith only [hMixed]) (sq_nonneg _)

end LevyProbe
