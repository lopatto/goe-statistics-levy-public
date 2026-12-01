module

public import Gaussian.ShortRangeItoDrift
public import Gaussian.ShortRangeWeightDifferentials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Applying the finite-speed drift bound to the exponential cutoff in Itô's formula. -/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: the scalar Taylor drifts with the actual exponential
cutoff reproduce the finite-range weighted drift in LSY v4 §4.1, including the
Dyson variance `2 / N`. The result drops the remaining nonpositive dissipation. -/
theorem shortRange_weightedItoExponentialDrift_le (rate c : ι → ι → ℝ)
    (x f r : ι → ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {A C N ν L K H : ℝ} (hN : 0 < N) (hν : 0 ≤ ν) (hL : 0 ≤ L)
    (hRateSym : ∀ i j, rate i j = rate j i) (hRate : ∀ i j, 0 ≤ rate i j)
    (hcSym : ∀ i j, c j i = c i j) (hc : ∀ i j, 0 ≤ c i j)
    (hRow : ∀ i, ∑ j, c i j ≤ C)
    (hLocal : ∀ i j, c i j / (N * (x i - x j)^2) ≤ rate i j)
    (hWeightRow : ∀ i, ∑ j,
      rate i j * (Real.exp (ν * ψ (x j) / 2) - Real.exp (ν * ψ (x i) / 2))^2 /
        (Real.exp (ν * ψ (x i) / 2) * Real.exp (ν * ψ (x j) / 2)) ≤ A)
    (hψ' : ∀ i, |deriv ψ (x i)| ≤ 1)
    (hψ'Lip : ∀ i j, c i j ≠ 0 → |deriv ψ (x i) - deriv ψ (x j)| ≤ L * |x i - x j|)
    (hψ'' : ∀ i, |deriv (deriv ψ) (x i)| ≤ K) (hRest : ∀ i, |deriv ψ (x i) * r i| ≤ H) :
    let g (z : ℝ) := Real.exp (ν * ψ z)
    let drift (i : ι) := (∑ j, c i j / (N * (x i - x j))) + r i
    (∑ i, (2 * g (x i) * f i * shortRangeGenerator rate f i +
       (f i)^2 * (deriv g (x i) * drift i + deriv (deriv g) (x i) * (2 / N) / 2))) ≤
      (A + (ν ^ 2 / 2 + ν * L / 2) * (C / N) + ν * H + (ν ^ 2 + ν * K) / N) *
        ∑ i, g (x i) * (f i)^2 := by
  intro g drift
  let w (i : ι) := Real.exp (ν * ψ (x i) / 2)
  let v (i : ι) := w i * f i
  let p (i : ι) := deriv ψ (x i)
  let q (i : ι) := deriv (deriv ψ) (x i)
  have hwSq (i : ι) : (w i)^2 = g (x i) := by
    dsimp [w,g]
    rw [pow_two, ← Real.exp_add, add_halves]
  have hvSq (i : ι) : (v i)^2 = g (x i) * (f i)^2 := by rw [show (v i)^2 = (w i)^2 * (f i)^2 by simp [v, mul_pow], hwSq]
  have hg' (i : ι) : deriv g (x i) = g (x i) * (ν * p i) :=
    (shortRange_expCutoff_hasDerivAt (ν := ν) (hψ.differentiable (by norm_num) (x i))).deriv
  have hg'' (i : ι) : deriv (deriv g) (x i) = g (x i) * (ν^2 * (p i)^2 + ν * q i) :=
    (shortRange_expCutoff_deriv_hasDerivAt hψ ν (x i)).deriv
  have hDrift := shortRange_weightedItoDrift_le rate c x w f p q r hN hν hL hRateSym hRate
    hcSym hc hRow hLocal (fun _ => Real.exp_pos _) hWeightRow hψ' hψ'Lip hψ'' hRest
  have hEnergyNonneg : 0 ≤ ∑ i, ∑ j, rate i j * (v i - v j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hRate i j) (sq_nonneg _)
  have hTerm (i : ι) :
      2 * g (x i) * f i * shortRangeGenerator rate f i +
        (f i)^2 * (deriv g (x i) * drift i + deriv (deriv g) (x i) * (2 / N) / 2) =
      2 * (w i)^2 * f i * shortRangeGenerator rate f i +
        ν * ((∑ j, c i j / (N * (x i - x j))) * (v i)^2 * p i) +
        ν * ((v i)^2 * (p i * r i)) + (1 / N) * ((v i)^2 * (ν ^ 2 * (p i)^2 + ν * q i)) := by
    rw [hg' i, hg'' i, hwSq i, hvSq i]
    dsimp only [drift]
    ring
  have hSum : (∑ i, ν * ((∑ j, c i j / (N * (x i - x j))) * (v i)^2 * p i)) =
      ν * (∑ i, ∑ j, c i j / (N * (x i - x j)) * (v i)^2 * p i) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [hTerm, Finset.sum_add_distrib, hSum, ← Finset.mul_sum]
  calc
    _ ≤ -(∑ i, ∑ j, rate i j * (v i - v j)^2) / 2 +
        (A + (ν ^ 2 / 2 + ν * L / 2) * (C / N) + ν * H + (ν ^ 2 + ν * K) / N) *
          ∑ i, (v i)^2 := hDrift
    _ ≤ _ := by
      simp only [hvSq]
      exact add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hEnergyNonneg) (by norm_num))

end LevyProbe
