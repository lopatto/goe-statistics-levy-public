module

public import Comparison.SiteTaylorEnvelope

/-! The larger derivative box controls all discarded comparison terms. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The large-box short-height estimates bound the terms of the site
decomposition by one fixed polynomial in the selected Gaussian entry. -/
theorem comparisonSiteTaylor_global_bounds (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
      {n d : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
      (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n)
      (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n) (C₀ : ℝ),
      (∀ a, (n : ℝ)^(-2 : ℝ) < η a) → 4 ≤ d → gaussianTime p law n ≤ 1 →
      ∀ {F : (Fin m → ℝ) → ℝ}, ContDiff ℝ d F →
      (∀ l ≤ d, ∀ j : Fin l → Fin m, ∀ y : Fin m → ℝ,
        (∀ a, |y a| ≤ 2*(n : ℝ)^2) → |coordinateDerivative F j y| ≤ (n : ℝ)^C₀) →
      let R := removedSiteStart p law γ xw k
      let U := largeSiteStart p law γ xw k
      let H (X : UpperEntries n) := F ∘ projectedSiteCoordinates X k E η proj i j
      let Γ := siteGamma p law γ xw k
      let Λ := siteLambda p xw.1 k
      let V := siteNormalizedVelocity p law γ xw k
      let Y := Real.sqrt (gaussianTime p law n) * xw.2 k
      let bound := C*(n : ℝ)^(C₀+16)*(1+|xw.2 k|)^4
      |V * firstSiteTaylorError (H R) Γ| ≤ bound ∧
      |iteratedDeriv 2 (H U) 0| ≤ bound ∧
      |Y^2 * secondSiteTaylorError (H U) Λ| ≤ bound := by
  let c (q : ℕ) := (q.factorial : ℝ) * (max 1 (m : ℝ))^q * (2 * (q.factorial : ℝ))^q
  let C := c 2+c 4
  have hc (q : ℕ) : 0 ≤ c q := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C, c]; positivity
  refine ⟨C,hC,?_⟩
  intro α p law n d hn γ hγ xw k E η proj i j C₀ hη hd ht F hF hbox
  intro R U H Γ Λ V Y Q
  let N := (n : ℝ)
  let W := 1+|xw.2 k|
  let B := C*N^(C₀+16)
  have hN₀ : 0 < N := Nat.cast_pos.mpr hn
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hη' (a : Fin m) : η a ≠ 0 := ((Real.rpow_pos_of_pos hN₀ _).trans (hη a)).ne'
  have hB : 0 ≤ B := mul_nonneg hC.le (Real.rpow_nonneg hN₀.le _)
  have hW : 1 ≤ W := le_add_of_nonneg_right (abs_nonneg _)
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hderiv (q : ℕ) (hq : q ≤ 4) (X : UpperEntries n) (s : ℝ) :
      |iteratedDeriv q (H X) s| ≤ B := by
    rw [← Real.norm_eq_abs]
    refine (norm_iteratedDeriv_siteTest_le_largeBox hn X k E η proj i j s C₀ hη
      (hq.trans hd) hF hbox).trans ?_
    have hq' : (q : ℝ) ≤ 4 := by exact_mod_cast hq
    have hpow : N^(C₀+4*q) ≤ N^(C₀+16) :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hq'])
    have hMax : (max 1 (m : ℝ))^q ≤ (max 1 (m : ℝ))^4 :=
      pow_le_pow_right₀ (le_max_left _ _) hq
    have hFac : (q.factorial : ℝ) ≤ (4 : ℕ).factorial := by exact_mod_cast Nat.factorial_le hq
    have hFac₁ : 1 ≤ 2 * ((4 : ℕ).factorial : ℝ) := by norm_num
    have hprod : (2 * (q.factorial : ℝ))^q ≤ (2 * ((4 : ℕ).factorial : ℝ))^4 :=
      (pow_le_pow_left₀ (by positivity) (by linarith only [hFac]) _).trans
        (pow_le_pow_right₀ hFac₁ hq)
    have hCoeff : c q ≤ c 4 := by
      dsimp [c]
      exact mul_le_mul (mul_le_mul hFac hMax (by positivity) (by positivity)) hprod
        (by positivity) (by positivity)
    exact mul_le_mul (hCoeff.trans (le_add_of_nonneg_left (hc 2))) hpow
      (Real.rpow_nonneg hN₀.le _) hC.le
  have hSmooth (X : UpperEntries n) : ContDiff ℝ (4 : ℕ) (H X) :=
    (hF.of_le (by exact_mod_cast hd)).comp
      (contDiff_infty.mp (contDiff_projectedSiteCoordinates X k E η proj i j hη') 4)
  have hR := (abs_siteTaylor_remainders_of_fourth_bound (hSmooth R) 0 Γ hB
    (fun s _ => hderiv 4 le_rfl R s)).1
  have hU := (abs_siteTaylor_remainders_of_fourth_bound (hSmooth U) 0 Λ hB
    (fun s _ => hderiv 4 le_rfl U s)).2
  simp only [sub_zero] at hR hU
  have hAmp := comparisonSite_amplitude_bounds p law hn hγ xw k ht
  have hV : |V| ≤ W := hAmp.2.1.trans hAmp.2.2.1
  have hΓ : |Γ| ≤ W := hAmp.1.trans hAmp.2.2.1
  have hΛ : |Λ| ≤ 1 := hAmp.2.2.2
  have hY : |Y| ≤ W := calc
    _ ≤ |smallPart (N^(-p.ν)) (xw.1 k)|+|Y| := le_add_of_nonneg_left (abs_nonneg _)
    _ ≤ _ := hAmp.2.2.1
  change _ ≤ B*W^4 ∧ _ ≤ B*W^4 ∧ _ ≤ B*W^4
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    calc
      _ ≤ |V| *(B * |Γ|^3/6) := mul_le_mul_of_nonneg_left hR (abs_nonneg V)
      _ ≤ B*W^4 := by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul hV (pow_le_pow_left₀ (abs_nonneg Γ) hΓ 3) (by positivity) hW₀) hB
        have h₀ : 0 ≤ B*(|V| * |Γ|^3) := by positivity
        nlinarith only [h, h₀, show W^4 = W*W^3 by ring]
  · exact (hderiv 2 (by norm_num) U 0).trans (le_mul_of_one_le_right hB (one_le_pow₀ hW))
  · rw [abs_mul, abs_of_nonneg (sq_nonneg Y)]
    calc
      _ ≤ Y^2*(B * |Λ|^2/2) := mul_le_mul_of_nonneg_left hU (sq_nonneg Y)
      _ ≤ B*W^4 := by
        have hY₂ : Y^2 ≤ W^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg Y) hY 2
        have hΛ₂ : |Λ|^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg Λ) hΛ 2
        have hW₂ : W^2 ≤ W^4 := pow_le_pow_right₀ hW (by norm_num)
        have h := mul_le_mul_of_nonneg_left
          ((mul_le_mul hY₂ hΛ₂ (by positivity) (by positivity)).trans
            (by simpa only [mul_one] using hW₂)) hB
        have h₀ : 0 ≤ B*(Y^2 * |Λ|^2) := by positivity
        nlinarith only [h, h₀]

end LevyProbe
