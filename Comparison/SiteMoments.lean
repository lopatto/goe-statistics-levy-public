module

public import Comparison.CenteredSiteTerms

/-! The exact-size moment scales needed in the one-site comparison. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The largest GOE coordinate variance is the doubled diagonal variance. -/
theorem goeCoordinateVariance_le_two_div {n : ℕ} (k : UpperIndex n) :
    (goeCoordinateVariance k : ℝ) ≤ 2/(n:ℝ) := by
  change (if k.1.1 = k.1.2 then (2:ℝ) else 1)/(n:ℝ) ≤ 2/(n:ℝ)
  exact div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg n)

/-- The exact variance discrepancy vanishes at the ordinary off-diagonal sites. -/
theorem abs_siteVarianceDifference_le {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (hn : 0 < n) (label : UpperIndex n → Bool) (k : UpperIndex n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) :
    |(if label k then 0 else gaussianTime p law n/n) -
      gaussianTime p law n*(goeCoordinateVariance k : ℝ)| ≤
      2*(gaussianTime p law n/n)*(if label k = true ∨ k.1.1 = k.1.2 then 1 else 0) := by
  have h := abs_integral_conditionalLabelLaw_variance_difference_le p law hn label k hp
  rw [integral_conditionalLabelLaw_variance_difference p law hn label k hp] at h
  by_cases hx : label k = true ∨ k.1.1 = k.1.2 <;> simpa only [hx, ite_true, ite_false, mul_one, mul_zero] using h

/-- `papb`: uniform small fourth and middle second moments for the actual
entry law, with their distinct manuscript cutoffs. -/
theorem comparisonSiteMoment_bounds {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : Cutoffs α) (law : EntryLaw α) :
    ∃ C₄ C₂ : ℝ, 0 < C₄ ∧ 0 < C₂ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      (∫ x : ℝ, x^4 ∂cond (scaledEntryLaw law n) (belowCutoff ((n:ℝ)^(-p.ν)))) ≤
        C₄*(n:ℝ)^(p.ν*(α-4)-1) ∧
      ∀ (label : UpperIndex n → Bool) (k : UpperIndex n),
        0 < jointWithGOE law n (labelClass p label) →
          (∫ xw, (siteLambda p xw.1 k)^2 ∂(conditionalLabelLaw p law label)) ≤
            C₂*(n:ℝ)^(p.ρ*(α-2)-1) := by
  obtain ⟨C₄, hC₄, N₄, hN₄⟩ := scaledEntryLaw_conditional_abs_rpow_bounds hα.1
    (show α < (4:ℝ) by linarith [hα.2]) p law
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := conditionalLabelLaw_middle_rpow_bound hα.1 hα.2 p law
  refine ⟨C₄, C₂, hC₄, hC₂, max N₄ N₂, ?_⟩
  intro n hn hnpos
  have h₄ := (hN₄ n ((le_max_left _ _).trans hn) hnpos).1
  have h4 : ∀ x : ℝ, |x|^(4:ℝ) = x^(4:ℕ) := by
    intro x
    have hh : |x|^(4:ℝ) = |x|^(4:ℕ) := by simpa only [Nat.cast_ofNat] using Real.rpow_natCast |x| 4
    exact hh.trans ((show Even (4:ℕ) by decide).pow_abs x)
  have h2 : ∀ x : ℝ, |x|^(2:ℝ) = x^(2:ℕ) := by
    intro x
    have hh : |x|^(2:ℝ) = |x|^(2:ℕ) := by simpa only [Nat.cast_ofNat] using Real.rpow_natCast |x| 2
    exact hh.trans ((show Even (2:ℕ) by decide).pow_abs x)
  refine ⟨by simpa only [h4] using h₄, ?_⟩
  intro label k hp
  rw [show (fun xw : UpperEntries n × UpperEntries n => (siteLambda p xw.1 k)^2) =
    fun xw => |observedMiddlePart ((n:ℝ)^(-p.ν)) ((n:ℝ)^(-p.ρ)) (xw.1 k)|^(2:ℝ) by
      funext xw
      rw [siteLambda_eq_observedMiddlePart p k hnpos, h2]]
  exact hN₂ n ((le_max_right _ _).trans hn) hnpos label k hp

end LevyProbe
