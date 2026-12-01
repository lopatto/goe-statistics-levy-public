module

public import Gaussian.DysonLogAlgebra

/-! Exact cancellation between the eigenvalue drift and the logarithmic Gaussian mean. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- Centering the off-diagonal perturbation coefficient and the diagonal logarithmic
square leaves the full quadratic log expansion unchanged. -/
theorem dysonLog_centeredTerms_eq {n : ℕ} {d : Fin n → ℝ} (hd : Function.Injective d)
    (v a : Fin n → ℝ) (s : ℝ) :
    (∑ i, (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) *
      (v i + (a i - s * dysonRepulsion d i))) -
      (4 : ℝ)⁻¹ * (∑ i, ∑ j ∈ Finset.univ.erase i,
        ((d i - d j)⁻¹)^2 * ((v i - v j)^2 - 4*s/(n : ℝ))) =
      (∑ i, (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) * (v i + a i)) -
      (4 : ℝ)⁻¹ * (∑ i, ∑ j, ((v i - v j)/(d i - d j))^2) := by
  let b (i : Fin n) := ∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹
  let D (i j : Fin n) := ((d i - d j)⁻¹)^2
  let C := ∑ i, ∑ j ∈ Finset.univ.erase i, D i j
  let c := 4*s/(n : ℝ)
  have hB : (∑ i, b i * (v i + (a i - s * dysonRepulsion d i))) =
      (∑ i, b i * (v i + a i)) - s * ((n : ℝ)⁻¹ * C) := by
    have hTerm (i : Fin n) : b i * (v i + (a i - s * dysonRepulsion d i)) =
        b i * (v i+a i) - s * (b i * dysonRepulsion d i) := by ring
    simp_rw [hTerm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change _ = (∑ i, b i * (v i+a i)) - s * ((n : ℝ)⁻¹ * C)
    rw [show (∑ i, b i * dysonRepulsion d i) = (n : ℝ)⁻¹ * C from sum_dysonLog_drift_eq hd]
  have hQ (i : Fin n) : (∑ j ∈ Finset.univ.erase i, D i j * (v i - v j)^2) =
      ∑ j, ((v i - v j)/(d i - d j))^2 := by
    have h := Finset.sum_erase_add (s := Finset.univ) (f := fun j => D i j * (v i - v j)^2)
      (Finset.mem_univ i)
    simpa only [D, sub_self, inv_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_mul, add_zero,
      div_eq_mul_inv, mul_pow, mul_comm] using h
  have hDQ : (∑ i, ∑ j ∈ Finset.univ.erase i, D i j * ((v i - v j)^2 - c)) =
      (∑ i, ∑ j, ((v i - v j)/(d i - d j))^2) - C * c := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hQ]
    rfl
  change (∑ i, b i * (v i+(a i-s*dysonRepulsion d i))) -
    (4 : ℝ)⁻¹ * (∑ i, ∑ j ∈ Finset.univ.erase i, D i j * ((v i-v j)^2-c)) = _
  rw [hB, hDQ]
  unfold c
  ring

end LevyProbe
