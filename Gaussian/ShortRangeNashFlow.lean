module

public import Gaussian.ShortRangeNash
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Decay of the squared norm for a finite flow with a Nash inequality. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: integrate the finite Nash differential
inequality, allowing a linear cutoff error and a uniform leakage error.
The reciprocal of the energy grows at least linearly while both error
terms are dominated by the quadratic term (LSY v4, (4.45)–(4.46)). -/
theorem ShortRangeSolutionOn.energy_le_of_nash
    {rate : ℝ → ι → ι → ℝ} {f : ℝ → ι → ℝ} {s t A B D : ℝ}
    (hst : s < t) (hf : ShortRangeSolutionOn rate f (Icc s t))
    (hSym : ∀ u ∈ Icc s t, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc s t, ∀ i j, 0 ≤ rate u i j)
    (hA : 0 < A) (hD : 0 ≤ D)
    (hNash : ∀ u ∈ Icc s t, (∑ i, (f u i)^2)^2 ≤
      A * shortRangeDirichletEnergy (rate u) (f u) + B * (∑ i, (f u i)^2) + D) :
    (∑ i, (f t i)^2) ≤ max (4 * B) (max (Real.sqrt (4 * D)) (2 * A / (t - s))) := by
  let Y (u : ℝ) := ∑ i, (f u i)^2
  let E (u : ℝ) := shortRangeDirichletEnergy (rate u) (f u)
  let K := max (4 * B) (max (Real.sqrt (4 * D)) (2 * A / (t - s)))
  change Y t ≤ K
  by_contra! hLarge
  have ht : t ∈ Icc s t := right_mem_Icc.mpr hst.le
  have hs : s ∈ Icc s t := left_mem_Icc.mpr hst.le
  have hAntitone : AntitoneOn Y (Icc s t) := hf.antitoneOn_energy (convex_Icc s t) hSym hRate
  have hYt : 0 < Y t := (show 0 ≤ K by positivity).trans_lt hLarge
  have hYPos (u : ℝ) (hu : u ∈ Icc s t) : 0 < Y u := hYt.trans_le (hAntitone hu ht hu.2)
  have hA₂ : 0 < 2 * A := by positivity
  have hD₄ : 0 ≤ 4 * D := by positivity
  have hQuadratic (u : ℝ) (hu : u ∈ Icc s t) : Y u ^ 2 ≤ 2 * A * E u := by
    have hYu := hAntitone hu ht hu.2
    have hLinear : 4 * B ≤ Y u := (le_max_left _ _).trans (hLarge.le.trans hYu)
    have hConst : Real.sqrt (4 * D) ≤ Y u :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hLarge.le.trans hYu)
    have hLinMul := mul_le_mul_of_nonneg_right hLinear (hYPos u hu).le
    have hSq := (sq_le_sq₀ (Real.sqrt_nonneg _) (hYPos u hu).le).mpr hConst
    rw [Real.sq_sqrt hD₄] at hSq
    have hU : Y u ^ 2 ≤ A * E u + B * Y u + D := hNash u hu
    nlinarith only [hU, hLinMul, hSq]
  have hReciprocal (u : ℝ) (hu : u ∈ Icc s t) :
      1 / (2 * A) ≤ E u / (Y u)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (hYPos u hu))).mpr
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ hA₂).mpr (by simpa only [mul_comm (E u)] using hQuadratic u hu)
  let Q (u : ℝ) := (Y u)⁻¹ - (u - s) / (2 * A)
  have hQ (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivWithinAt Q (E u / (Y u)^2 - 1 / (2 * A)) (Icc s t) u := by
    have hEnergy : HasDerivWithinAt Y (-E u) (Icc s t) u := hf.hasDerivWithinAt_energy hu (hSym u hu)
    have hInv := hEnergy.fun_inv (hYPos u hu).ne'
    have hTime : HasDerivWithinAt (fun v => (v - s) / (2 * A)) (1 / (2 * A)) (Icc s t) u := by
      simpa using (((hasDerivAt_id u).sub_const s).div_const (2 * A)).hasDerivWithinAt
    simpa only [Q, neg_neg] using hInv.fun_sub hTime
  have hMono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
    (fun u hu => (hQ u hu).continuousWithinAt)
    (fun u hu => (hQ u (interior_subset hu)).mono interior_subset)
    (fun u hu => sub_nonneg.mpr (hReciprocal u (interior_subset hu)))
  have hMonotone := hMono hs ht hst.le
  have hInv : (t - s) / (2 * A) ≤ (Y t)⁻¹ := by
    simp only [Q, sub_self, zero_div, sub_zero] at hMonotone
    have hLeft : 0 ≤ (Y s)⁻¹ := inv_nonneg.mpr (hYPos s hs).le
    linarith only [hMonotone, hLeft]
  have hTime : Y t ≤ 2 * A / (t - s) := by
    have hMul := mul_le_mul_of_nonneg_right hInv hYt.le
    rw [inv_mul_cancel₀ hYt.ne', div_mul_eq_mul_div] at hMul
    apply (le_div_iff₀ (sub_pos.mpr hst)).mpr
    simpa only [one_mul, mul_comm (Y t)] using (div_le_iff₀ hA₂).mp hMul
  exact (not_le.mpr hLarge) (hTime.trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- `universalityperturbation2`: the finite flow estimate with the cutoff
and leakage terms supplied by the localized Nash inequality. -/
theorem ShortRangeSolutionOn.energy_le_of_truncated_nash [DecidableEq ι]
    {rate : ℝ → ι → ι → ℝ} {f : ℝ → ι → ℝ} {s t C leak : ℝ}
    (hst : s < t) (hf : ShortRangeSolutionOn rate f (Icc s t))
    (hSym : ∀ u ∈ Icc s t, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc s t, ∀ i j, 0 ≤ rate u i j)
    (core : Finset ι) (neighbors : ℕ → ι → Finset ι) (hC : 0 < C) (hLeakNonneg : 0 ≤ leak)
    {cutoff : ℕ} (hCutoff : 0 < cutoff)
    (hMass : ∀ u ∈ Icc s t, shortRangeL1Mass (f u) ≤ 1)
    (hSize : ∀ m : ℕ, 1 ≤ m → m ≤ cutoff → ∀ i ∈ core, m ≤ (neighbors m i).card)
    (hEdge : ∀ u ∈ Icc s t, ∀ m : ℕ, 1 ≤ m → m ≤ cutoff →
      ∀ i ∈ core, ∀ j ∈ neighbors m i, i ≠ j → 1 ≤ C * (m : ℝ)^2 * rate u i j)
    (hLeak : ∀ u ∈ Icc s t, (∑ i ∈ Finset.univ \ core, (f u i)^2) ≤ leak) :
    (∑ i, (f t i)^2) ≤ max (32 / (cutoff : ℝ)) (max (Real.sqrt (8 * leak)) (40 * C / (t - s))) := by
  have hQuad (u : ℝ) (hu : u ∈ Icc s t) : (∑ i, (f u i)^2)^2 ≤
      (20 * C) * shortRangeDirichletEnergy (rate u) (f u) +
        (8 / (cutoff : ℝ)) * (∑ i, (f u i)^2) + 2 * leak := by
    have hNash := shortRange_nash_truncated (rate u) (f u) core neighbors hC.le hCutoff
      (hRate u hu) (hMass u hu) hSize (hEdge u hu)
    rw [mul_div_right_comm 8] at hNash
    exact hNash.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hLeak u hu) (by norm_num : (0 : ℝ) ≤ 2)))
  have h := hf.energy_le_of_nash hst hSym hRate (A := 20 * C)
    (B := 8 / (cutoff : ℝ)) (D := 2 * leak) (by positivity) (by positivity) hQuad
  rw [show 4 * (8 / (cutoff : ℝ)) = 32 / (cutoff : ℝ) by ring,
    show 4 * (2 * leak) = 8 * leak by ring,
    show 2 * (20 * C) / (t - s) = 40 * C / (t - s) by ring] at h
  exact h

end LevyProbe
