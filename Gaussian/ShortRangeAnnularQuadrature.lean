module

public import Gaussian.ShortRangeAnnularIntegrand
public import Gaussian.ShortRangeRightGridQuadrature
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic annulus quadrature for the inverse-square generator. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators

namespace LevyProbe

private theorem integral_inv_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in a..b, (r ^ 2)⁻¹) ≤ a⁻¹ := by
  have hArg (r : ℝ) (hr : r ∈ Icc a b) : r ≠ 0 := (ha.trans_le hr.1).ne'
  have hCont : ContinuousOn (fun r : ℝ => (r ^ 2)⁻¹) (Icc a b) :=
    (continuous_id.pow 2).continuousOn.inv₀ fun r hr => pow_ne_zero _ (hArg r hr)
  have hCont' : ContinuousOn (fun r : ℝ => -r⁻¹) (Icc a b) :=
    (continuous_id.continuousOn.inv₀ hArg).neg
  have hDeriv (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun r : ℝ => -r⁻¹) (r ^ 2)⁻¹ r := by
    convert (hasDerivAt_inv (ha.trans hr.1).ne').neg using 1
    exact (neg_neg _).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hCont' hDeriv
    (ContinuousOn.intervalIntegrable_of_Icc hab hCont)]
  have h := inv_nonneg.mpr (ha.le.trans hab)
  linarith only [h]

theorem sum_shifted_inv_sq_le (k n : ℕ) (hk : 0 < k) :
    (∑ j ∈ Finset.range n, (((k + (j + 1) : ℕ) : ℝ)^2)⁻¹) ≤ (k : ℝ)⁻¹ := by
  have hSum : (∑ j ∈ Finset.range n, (((k + (j + 1) : ℕ) : ℝ)^2)⁻¹) =
      ∑ j ∈ Finset.Ioc k (k + n), ((j : ℝ)^2)⁻¹ := by
    refine Finset.sum_bij (fun j _ => k + (j + 1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ h
      omega
    · intro j hj
      obtain ⟨hjLower, hjUpper⟩ := Finset.mem_Ioc.mp hj
      exact ⟨j - k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hSum]
  exact (sum_Ioc_inv_sq_le_sub hk.ne' (by omega : k ≤ k + n)).trans
    (sub_le_self _ (by positivity))

/-- `universalityperturbation2`: rigid perturbations of the right-side
particle annulus approximate the truncated continuum generator. The
same estimate on the left follows by taking the reflected profile.
This is the deterministic quadrature in LSY v4 (3.139)–(3.141). -/
theorem abs_shortRangeAnnularGrid_sub_integral_le {f f' : ℝ → ℝ} {mesh ε M : ℝ}
    (hMesh : 0 < mesh) (hε : 0 ≤ ε) (k n : ℕ) (hk : 0 < k)
    (hSmall : ε ≤ (k : ℝ) * mesh / 2)
    (hDeriv : ∀ x, HasDerivAt f (f' x) x) (hCont : Continuous f')
    (hBound : ∀ x, |f' x| ≤ M) (position : ℕ → ℝ)
    (hShift : ∀ j < n, |position j - ((k : ℝ) * mesh + ((j + 1 : ℕ) : ℝ) * mesh)| ≤ ε) :
    |mesh * (∑ j ∈ Finset.range n, shortRangeAnnularIntegrand f (position j)) -
      ∫ r in ((k : ℝ) * mesh)..((k : ℝ) * mesh + (n : ℝ) * mesh),
        shortRangeAnnularIntegrand f r| ≤
      (12 * M * ε + 3 * M * mesh) / ((k : ℝ) * mesh) := by
  let a : ℝ := (k : ℝ) * mesh
  let b : ℝ := a + (n : ℝ) * mesh
  let grid (j : ℕ) : ℝ := a + ((j + 1 : ℕ) : ℝ) * mesh
  let G := shortRangeAnnularIntegrand f
  let G' (r : ℝ) := (f' r - 2 * (f r - f 0) / r) / r ^ 2
  have hM : 0 ≤ M := (abs_nonneg (f' 0)).trans (hBound 0)
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hMesh.le)
  have hPos (r : ℝ) (hr : r ∈ Icc a b) : 0 < r := ha.trans_le hr.1
  have hG' (r : ℝ) (hr : r ∈ Icc a b) : HasDerivAt G (G' r) r :=
    hasDerivAt_shortRangeAnnularIntegrand (hPos r hr) (hDeriv r)
  have hG'Cont : ContinuousOn G' (Icc a b) := by
    have hf := continuous_iff_continuousAt.mpr fun r => (hDeriv r).continuousAt
    have num : ContinuousOn (fun r : ℝ => 2 * (f r - f 0) / r) (Icc a b) :=
      (continuous_const.mul (hf.sub continuous_const)).continuousOn.div
        continuous_id.continuousOn fun r hr => (hPos r hr).ne'
    exact (hCont.continuousOn.sub num).div (continuous_id.pow 2).continuousOn
      fun r hr => pow_ne_zero _ (hPos r hr).ne'
  have hInvCont : ContinuousOn (fun r : ℝ => 3 * M * (r ^ 2)⁻¹) (Icc a b) :=
    continuous_const.continuousOn.mul ((continuous_id.pow 2).continuousOn.inv₀
      fun r hr => pow_ne_zero _ (hPos r hr).ne')
  have hInt : (∫ r in a..b, |G' r|) ≤ 3 * M / a := by
    have hi := intervalIntegral.integral_mono_on (μ := volume) hab
      (ContinuousOn.intervalIntegrable_of_Icc hab hG'Cont.abs)
      (ContinuousOn.intervalIntegrable_of_Icc hab hInvCont) fun r hr => by
        rw [← div_eq_mul_inv]
        exact abs_shortRangeAnnularIntegrand_deriv_le (hPos r hr) hDeriv hBound
    rw [intervalIntegral.integral_const_mul] at hi
    refine hi.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (integral_inv_sq_le ha hab) (by positivity)
  have hQuad := (abs_right_grid_sum_sub_integral_le a mesh hMesh.le n hG' hG'Cont).trans
    (mul_le_mul_of_nonneg_left hInt hMesh.le)
  have hDist (j : ℕ) : a ≤ grid j :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hMesh.le)
  have hPer (j : ℕ) (hj : j ∈ Finset.range n) :
      |G (position j) - G (grid j)| ≤ 12 * M * ε / mesh^2 *
        (((k + (j + 1) : ℕ) : ℝ)^2)⁻¹ := by
    have h := abs_shortRangeAnnularIntegrand_sub_le (ha.trans_le (hDist j)) hDeriv hBound
      (hShift j (Finset.mem_range.mp hj)) (hSmall.trans (div_le_div_of_nonneg_right (hDist j) (by norm_num)))
    refine h.trans_eq ?_
    have hGrid : grid j = mesh * ((k + (j + 1) : ℕ) : ℝ) := by dsimp [grid, a]; push_cast; ring
    rw [hGrid, mul_pow, div_mul_eq_div_div, div_eq_mul_inv (12 * M * ε / mesh^2)]
  have hSample : |mesh * (∑ j ∈ Finset.range n, G (position j)) -
      mesh * (∑ j ∈ Finset.range n, G (grid j))| ≤ 12 * M * ε / a := by
    rw [← mul_sub, abs_mul, abs_of_pos hMesh, ← Finset.sum_sub_distrib]
    calc
      _ ≤ mesh * (∑ j ∈ Finset.range n, |G (position j) - G (grid j)|) :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hMesh.le
      _ ≤ mesh * (∑ j ∈ Finset.range n, (12 * M * ε / mesh^2 *
          (((k + (j + 1) : ℕ) : ℝ)^2)⁻¹)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hPer) hMesh.le
      _ ≤ mesh * (12 * M * ε / mesh^2 * (k : ℝ)⁻¹) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_shifted_inv_sq_le k n hk) (by positivity)) hMesh.le
      _ = _ := by
        dsimp [a]
        field_simp [hMesh.ne', show (k : ℝ) ≠ 0 by positivity]
  change |mesh * (∑ j ∈ Finset.range n, G (position j)) - ∫ r in a..b, G r| ≤ _
  calc
    _ ≤ |mesh * (∑ j ∈ Finset.range n, G (position j)) -
        mesh * (∑ j ∈ Finset.range n, G (grid j))| +
          |mesh * (∑ j ∈ Finset.range n, G (grid j)) - ∫ r in a..b, G r| := abs_sub_le _ _ _
    _ ≤ 12 * M * ε / a + mesh * (3 * M / a) := add_le_add hSample hQuad
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; dsimp [a]; ring

end LevyProbe
