module

public import Gaussian.DysonPaddedTrace
public import Gaussian.DysonPaddedBrownianSignal

/-! Exact density and time normalization when the number of ghost ranks changes the dimension. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval NNReal

namespace LevyProbe

/-- Compression of the padded spectrum to leave the original physical
bulk spacing unchanged when normalized by the enlarged particle count. -/
def dysonPaddedEnergyScale (n : ℕ) : ℝ :=
  ((n+1:ℕ):ℝ)/((2*n+1:ℕ):ℝ)

theorem dysonPaddedEnergyScale_pos (n : ℕ) : 0 < dysonPaddedEnergyScale n := by
  unfold dysonPaddedEnergyScale
  positivity

theorem dysonPaddedEnergyScale_bounds (n : ℕ) :
    1/2 ≤ dysonPaddedEnergyScale n ∧ dysonPaddedEnergyScale n ≤ 1 := by
  unfold dysonPaddedEnergyScale
  have hM : (0:ℝ) < ((2*n+1:ℕ):ℝ) := by positivity
  refine ⟨(le_div_iff₀ hM).2 ?_,(div_le_one hM).2 ?_⟩ <;> push_cast <;> linarith

theorem mul_dysonPaddedEnergyScale (n : ℕ) :
    (((2*n+1:ℕ):ℝ))*dysonPaddedEnergyScale n = ((n+1:ℕ):ℝ) := by
  unfold dysonPaddedEnergyScale
  have hM : (0:ℝ) < ((2*n+1:ℕ):ℝ) := by positivity
  field_simp

theorem dysonPaddedEnergyScale_mul_clock (n : ℕ) :
    dysonPaddedEnergyScale n*(dysonPaddedClockRatio n:ℝ) = 1 := by
  unfold dysonPaddedEnergyScale dysonPaddedClockRatio
  change (((n+1:ℕ):ℝ)/((2*n+1:ℕ):ℝ))*(((2*n+1:ℕ):ℝ)/((n+1:ℕ):ℝ)) = 1
  have hM : (0:ℝ) < ((2*n+1:ℕ):ℝ) := by positivity
  have hN : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  field_simp

theorem stieltjesVector_smul {ι : Type*} [Fintype ι] (x : ι → ℝ) (z : ℂ) (a : ℝ) :
    stieltjesVector (a • x) ((a:ℂ)*z) = (a:ℂ)⁻¹*stieltjesVector x z := by
  have hTerm (i : ι) : ((((a • x) i:ℝ):ℂ)-(a:ℂ)*z)⁻¹ =
      (a:ℂ)⁻¹*(((x i:ℝ):ℂ)-z)⁻¹ := by
    change (((a*x i:ℝ):ℂ)-(a:ℂ)*z)⁻¹ = _
    rw [Complex.ofReal_mul,← mul_sub,mul_inv_rev, mul_comm]
  simp_rw [stieltjesVector,hTerm,← Finset.mul_sum]
  ring

/-- The energy compression cancels exactly the native mass prefactor.
The native trace normalization and density are preserved in the enlarged
spectrum, up to the explicitly bounded ghost contribution. -/
theorem stieltjesVector_dysonPadded_dilated_eq {n : ℕ} (center : Fin (n+1))
    (y : Fin (2*n+1) → ℝ) (z : ℂ) :
    let a := dysonPaddedEnergyScale n
    stieltjesVector (a • y) ((a:ℂ)*z) = stieltjesVector (y ∘ dysonPaddedRank center) z+
      (a:ℂ)⁻¹*dysonPaddedGhostTrace center y z := by
  intro a
  have hA : 0 < a := dysonPaddedEnergyScale_pos n
  have hEq : (a:ℂ) = ((n+1:ℕ):ℂ)/((2*n+1:ℕ):ℂ) := by
    dsimp [a,dysonPaddedEnergyScale]
    push_cast
    rfl
  rw [stieltjesVector_smul,stieltjesVector_dysonPadded_eq center,← hEq,mul_add,← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hA.ne'),one_mul]

/-- Under compression the usual normalized Dyson clock is `κt`
when (t) is the original physical clock. -/
theorem dysonPadded_dilatedClock (n : ℕ) (t : ℝ) :
    dysonPaddedEnergyScale n^2*((dysonPaddedClockRatio n:ℝ)*t) = dysonPaddedEnergyScale n*t := by
  calc
    _ = dysonPaddedEnergyScale n*
        ((dysonPaddedEnergyScale n*(dysonPaddedClockRatio n:ℝ))*t) := by ring
    _ = _ := by rw [dysonPaddedEnergyScale_mul_clock,one_mul]

/-- Multiplication by the new dimension and the compression factor gives
exactly the original native gap normalization. -/
theorem dysonPadded_dilatedGap (n : ℕ) (ρ x y : ℝ) :
    (((2*n+1:ℕ):ℝ))*ρ*(dysonPaddedEnergyScale n*x-dysonPaddedEnergyScale n*y) =
      (((n+1:ℕ):ℝ))*ρ*(x-y) := by
  rw [← mul_sub]
  calc
    _ = ((((2*n+1:ℕ):ℝ))*dysonPaddedEnergyScale n)*ρ*(x-y) := by ring
    _ = _ := by rw [mul_dysonPaddedEnergyScale]

end LevyProbe
