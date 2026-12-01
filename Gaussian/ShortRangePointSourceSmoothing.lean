module

public import Gaussian.ShortRangeKernel
public import Gaussian.TruncatedCauchyFiniteGridSmoothing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact counting and Lebesgue normalizations for the point-source smoothing. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix NNReal

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `universalityperturbation2`: rescaling a conservative kernel column
produces the finite point-source solution in LSY v4 (3.86). -/
theorem ShortRangeKernelOn.solution_scaled_column {rate : ℝ → ι → ι → ℝ} {a b : ℝ}
    {U : ℝ → ℝ → Matrix ι ι ℝ} (hU : ShortRangeKernelOn rate a b U)
    {s : ℝ} (hs : s ∈ Icc a b) (j : ι) (scale : ℝ) :
    ShortRangeSolutionOn rate (fun t i => scale * U s t i j) (Icc s b) := by
  have h := hU.solution_mulVec hs (Pi.single j scale)
  have hEq : (fun t => (U s t).mulVec (Pi.single j scale)) = fun t i => scale * U s t i j := by
    funext t i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  rwa [hEq] at h

/-- A scaled kernel column has exactly the corresponding counting mass. -/
theorem ShortRangeKernelOn.sum_scaled_column {rate : ℝ → ι → ι → ℝ} {a b : ℝ}
    {U : ℝ → ℝ → Matrix ι ι ℝ} (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (j : ι) (scale : ℝ) :
    (∑ i, scale * U s t i j) = scale := by
  rw [← Finset.mul_sum, hU.sum_column hSym hs ht j, mul_one]

/-- `universalityperturbation2`: the unscaled continuum profile from a
normalized point source has Lebesgue mass `1 / density` at the physical
mesh. Its mass relative to the physical particle density is one. -/
theorem ShortRangeKernelOn.mesh_mul_sum_pointSource {n : ℕ} {rate : ℝ → Fin n → Fin n → ℝ}
    {a b : ℝ} {U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ} (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (j : Fin n) {density : ℝ} (hDensity : 0 < density) :
    ((n : ℝ) * density)⁻¹ * (∑ i, (n : ℝ) * U s t i j) = density⁻¹ := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  rw [hU.sum_scaled_column hSym hs ht j, mul_inv]
  field_simp [hn.ne', hDensity.ne']

/-- `universalityperturbation2`: after dividing the discrete amplitude
back by `N`, the continuum comparison uses a convex mixture of
Lebesgue densities with the original kernel column weights, with
exactly one physical mesh factor (LSY v4 (3.100) and (3.165)). -/
theorem inv_mul_truncatedCauchyGridSmoothing_pointSource_eq {n : ℕ}
    (U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) (j : Fin n)
    (time density cutoff : ℝ≥0) (left mesh x : ℝ) :
    (n : ℝ)⁻¹ * truncatedCauchyGridSmoothing time density cutoff left mesh
      (fun i => (n : ℝ) * U s t i j) x =
      mesh * (∑ i, U s t i j * truncatedCauchyLebesgueDensity time density cutoff
        (x - flatParticleGrid left mesh i)) := by
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
  simp only [truncatedCauchyGridSmoothing, truncatedCauchyFiniteSmoothing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hn]

end LevyProbe
