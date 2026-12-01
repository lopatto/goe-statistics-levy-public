module

public import Comparison.CenteredSiteTerms
import EntryLaw.LabelMoments

/-! Pointwise update amplitudes for the weighted Taylor remainders. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The site velocity and the Γ shift share the same amplitude. Its
global bound retains just one polynomial standard Gaussian weight. -/
theorem comparisonSite_amplitude_bounds {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n)
    (ht : gaussianTime p law n ≤ 1) :
    let A := smallPart ((n : ℝ)^(-p.ν)) (xw.1 k)
    let Y := Real.sqrt (gaussianTime p law n) * xw.2 k
    let S := |A|+|Y|
    |siteGamma p law γ xw k| ≤ S ∧
    |siteNormalizedVelocity p law γ xw k| ≤ S ∧
    S ≤ 1+|xw.2 k| ∧ |siteLambda p xw.1 k| ≤ 1 := by
  intro A Y S
  have hA : A = xw.1 k-removed p xw.1 k := smallPart_eq_sub_removed p xw.1 k
  have hγ₀ : 0 ≤ γ := hγ.1
  have hγ₁ : γ ≤ 1 := hγ.2
  let d := Real.sqrt (1-γ^2)
  have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
  have hd₁ : d ≤ 1 := by
    simpa only [d, Real.sqrt_one] using
      (Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (sq_nonneg γ)))
  have hΓ : siteGamma p law γ xw k = γ*A+d*Y := by
    unfold siteGamma
    rw [hA]
    dsimp [d, Y]
    ring
  have hv : siteNormalizedVelocity p law γ xw k = d*A-γ*Y := by
    unfold siteNormalizedVelocity
    rw [hA]
  have hbound {a x : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) : |a*x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg ha₀]
    exact mul_le_of_le_one_left (abs_nonneg _) ha₁
  refine ⟨?_,?_,?_,?_⟩
  · rw [hΓ]
    exact (abs_add_le ..).trans (add_le_add (hbound hγ₀ hγ₁) (hbound hd₀ hd₁))
  · rw [hv, sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    exact add_le_add (hbound hd₀ hd₁) (hbound hγ₀ hγ₁)
  · have hN : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hcut : (n : ℝ)^(-p.ρ) ≤ 1 := by
      rw [← Real.rpow_zero (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [p.ρ_pos])
    have hParts := (abs_small_and_middle_le p hn xw.1 k).trans hcut
    have hA₁ : |A| ≤ 1 := by rw [hA]; linarith only [hParts, abs_nonneg (siteLambda p xw.1 k)]
    have hY₁ : |Y| ≤ |xw.2 k| :=
      hbound (Real.sqrt_nonneg _) (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht)
    exact add_le_add hA₁ hY₁
  · have hN : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hcut : (n : ℝ)^(-p.ρ) ≤ 1 := by
      rw [← Real.rpow_zero (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [p.ρ_pos])
    have hParts := (abs_small_and_middle_le p hn xw.1 k).trans hcut
    linarith only [hParts, abs_nonneg (xw.1 k-removed p xw.1 k)]

end LevyProbe
