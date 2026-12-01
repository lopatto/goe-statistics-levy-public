module

public import Comparison.SiteDerivativeMass
public import Comparison.SiteTaylorRemainder
public import Comparison.SiteVelocityBounds
public import Comparison.TaylorExpectation

/-! Pointwise Taylor bounds in the actual single-site decomposition. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

private theorem siteTest_contDiff_four {n m d : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContDiff ℝ d F) (h₄ : 4 ≤ d) (X : UpperEntries n) (k : UpperIndex n)
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (hη : ∀ a, η a ≠ 0) :
    ContDiff ℝ (4 : ℕ) (F ∘ projectedSiteCoordinates X k E η proj i j) :=
  (hF.of_le (by exact_mod_cast h₄)).comp
    (contDiff_infty.mp (contDiff_projectedSiteCoordinates X k E η proj i j hη) 4)

/-- On the good event, the three terms in the integrated site expansion
use the derivative masses at the independent starting matrices. -/
theorem comparisonSiteTaylor_good_bounds (m θ : ℕ) :
    ∃ C > (0 : ℝ), ∀ {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
      {n d : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
      (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n)
      (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
      (ε C₀ : ℝ), 0 ≤ ε → 2*ε < p.ρ → (∀ a, η a ≠ 0) →
      θ+5 ≤ d → C₀*ε+3 < (θ : ℝ)*(p.ρ-2*ε) →
      gaussianTime p law n ≤ 1 → 4*(n : ℝ)^(-p.ρ)*(n : ℝ)^ε ≤ 1/2 →
      xw ∉ comparisonSiteBad p law E η ε k →
      ∀ {F : (Fin m → ℝ) → ℝ}, ContDiff ℝ d F →
      (∀ l ≤ d, ∀ j : Fin l → Fin m, ∀ y : Fin m → ℝ,
        (∀ a, |y a| ≤ 2*(n : ℝ)^ε) → |coordinateDerivative F j y| ≤ (n : ℝ)^(C₀*ε)) →
      let R := removedSiteStart p law γ xw k
      let U := largeSiteStart p law γ xw k
      let H (X : UpperEntries n) := F ∘ projectedSiteCoordinates X k E η proj i j
      let mass (X : UpperEntries n) :=
        testDerivativeSum F (4+θ) (projectedSiteCoordinates X k E η proj i j 0) +
          (n : ℝ)^(-3 : ℝ)
      let Γ := siteGamma p law γ xw k
      let Λ := siteLambda p xw.1 k
      let V := siteNormalizedVelocity p law γ xw k
      let A := smallPart ((n : ℝ)^(-p.ν)) (xw.1 k)
      let Y := Real.sqrt (gaussianTime p law n) * xw.2 k
      |V * firstSiteTaylorError (H R) Γ| ≤ C*(n : ℝ)^(8*ε)*mass R*(|A|+|Y|)^4 ∧
      |iteratedDeriv 2 (H U) 0| ≤ C*(n : ℝ)^(4*ε)*mass U ∧
      |Y^2 * secondSiteTaylorError (H U) Λ| ≤ C*(n : ℝ)^(8*ε)*mass U*(Λ^2*Y^2) := by
  obtain ⟨C₄,hC₄,hPath₄⟩ := comparisonSitePath_derivative_le m 4 θ
  obtain ⟨C₂,hC₂,hPath₂⟩ := comparisonSitePath_derivative_le m 2 θ
  refine ⟨C₄+C₂, add_pos hC₄ hC₂, ?_⟩
  intro α p law n d hn γ hγ xw k E η proj i j ε C₀ hε₀ hερ hη hd hdec ht hscale hgood F hF hbox
  intro R U H mass Γ Λ V A Y
  let N := (n : ℝ)
  have hN₀ : 0 < N := Nat.cast_pos.mpr hn
  have hW : |xw.2 k| ≤ N^(-p.ρ) := le_of_not_gt (fun h => hgood (Or.inr h))
  have hG : xw ∉ comparisonBad p law E η (N^ε) := fun h => hgood (Or.inl h)
  have h₄ := hPath₄ p law hn hγ xw k E η proj i j ε C₀ hε₀ hερ hη (by omega) hdec
    ht hW hscale hG hF hbox
  have h₂ := hPath₂ p law hn hγ xw k E η proj i j ε C₀ hε₀ hερ hη (by omega) hdec
    ht hW hscale hG hF hbox
  have hmass (X : UpperEntries n) : 0 ≤ mass X :=
    add_nonneg (testDerivativeSum_nonneg ..) (Real.rpow_nonneg hN₀.le _)
  have hAmp := comparisonSite_amplitude_bounds p law hn hγ xw k ht
  have hA₀ : 0 ≤ |A|+|Y| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hr₄ : (2*ε*(4 : ℝ)) = 8*ε := by ring
  have hr₂ : (2*ε*(2 : ℝ)) = 4*ε := by ring
  have hdom (X : UpperEntries n) : 0 ≤ C₄*N^(8*ε)*mass X :=
    mul_nonneg (mul_nonneg hC₄.le (Real.rpow_nonneg hN₀.le _)) (hmass X)
  have hR₄ (s : ℝ) (hs : s ∈ uIcc 0 Γ) : |iteratedDeriv 4 (H R) s| ≤ C₄*N^(8*ε)*mass R := by
    simpa only [Real.norm_eq_abs, Nat.cast_ofNat, hr₄] using h₄.1 s hs
  have hU₄ (s : ℝ) (hs : s ∈ uIcc 0 Λ) : |iteratedDeriv 4 (H U) s| ≤ C₄*N^(8*ε)*mass U := by
    simpa only [Real.norm_eq_abs, Nat.cast_ofNat, hr₄] using h₄.2 s hs
  have hR := (abs_siteTaylor_remainders_of_fourth_bound
    (siteTest_contDiff_four hF (by omega) R k E η proj i j hη) 0 Γ (hdom R) hR₄).1
  have hU := (abs_siteTaylor_remainders_of_fourth_bound
    (siteTest_contDiff_four hF (by omega) U k E η proj i j hη) 0 Λ (hdom U) hU₄).2
  simp only [sub_zero] at hR hU
  have hC : C₄ ≤ C₄+C₂ := le_add_of_nonneg_right hC₂.le
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    change |V| * |firstSiteTaylorError (H R) Γ| ≤ _
    calc
      _ ≤ |V| *(C₄*N^(8*ε)*mass R * |Γ|^3/6) :=
        mul_le_mul_of_nonneg_left hR (abs_nonneg V)
      _ ≤ (C₄*N^(8*ε)*mass R)*(|A|+|Y|)^4 := by
        have hPow := pow_le_pow_left₀ (abs_nonneg Γ) hAmp.1 3
        have hmul := mul_le_mul hAmp.2.1 hPow (by positivity) hA₀
        have h := mul_le_mul_of_nonneg_left hmul (hdom R)
        have hLeft : 0 ≤ C₄*N^(8*ε)*mass R*(|V| * |Γ|^3) :=
          mul_nonneg (hdom R) (by positivity)
        nlinarith only [h, hLeft, show (|A|+|Y|)^4 = (|A|+|Y|)*(|A|+|Y|)^3 by ring]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC (by positivity)) (hmass R)) (by positivity)
  · have hc := h₂.2 0 left_mem_uIcc
    rw [Real.norm_eq_abs, Nat.cast_ofNat, hr₂] at hc
    refine hc.trans ?_
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₄.le) (by positivity)
    · exact add_le_add (testDerivativeSum_mono (by omega : 2+θ ≤ 4+θ) F _) le_rfl
    · exact add_nonneg (testDerivativeSum_nonneg ..) (by positivity)
    · positivity
  · rw [abs_mul, abs_of_nonneg (sq_nonneg Y)]
    calc
      _ ≤ Y^2*(C₄*N^(8*ε)*mass U * |Λ|^2/2) :=
        mul_le_mul_of_nonneg_left hU (sq_nonneg Y)
      _ ≤ (C₄*N^(8*ε)*mass U)*(Λ^2*Y^2) := by
        rw [sq_abs]
        have h : 0 ≤ (C₄*N^(8*ε)*mass U)*(Λ^2*Y^2) :=
          mul_nonneg (hdom U) (by positivity)
        nlinarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (by positivity)) (hmass U)) (by positivity)

end LevyProbe
