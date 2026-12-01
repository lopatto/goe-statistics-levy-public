module

public import Comparison.SiteRemainderBounds
public import Comparison.TaylorExpectation
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! The conditional one-site estimate from its three good and bad event bounds. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Nat

namespace LevyProbe

/-- For a fixed positive label and site, the three polynomial-weighted bounds
give the actual conditional contribution in the powers used to sum the sites. -/
theorem abs_integral_siteTaylor_of_good_bad {α : ℝ} {n m : ℕ} (hn : 0 < n)
    (p : Cutoffs α) (law : EntryLaw α) (label : UpperIndex n → Bool)
    (hp : 0 < jointWithGOE law n (labelClass p label))
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n) (hη : ∀ a, 0 < η a)
    (k : UpperIndex n) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) (ht : gaussianTime p law n ≤ 1)
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (ε : ℝ)
    {B : UpperEntries n → ℝ} (hB : Measurable B) (hB₀ : ∀ a, 0 ≤ B a)
    {C : ℝ} (hC : ∀ a, B a ≤ C)
    {Cgood Cmass C₄ C₂ M L : ℝ} (hCgood : 0 ≤ Cgood) (hCmass : 0 ≤ Cmass)
    (hC₄ : 0 ≤ C₄) (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M) (hL : 0 ≤ L)
    {bad : Set (UpperEntries n × UpperEntries n)} (hbad : MeasurableSet bad)
    {r : ℕ} (hr : 4 ≤ 2*r) :
    let μ := conditionalLabelLaw p law label
    let N := (n : ℝ)
    let H (x : UpperEntries n) := F ∘ projectedSiteCoordinates x k E η proj i j
    let D (xw : UpperEntries n × UpperEntries n) := removedSiteStart p law γ xw k
    let U (xw : UpperEntries n × UpperEntries n) := largeSiteStart p law γ xw k
    let V (xw : UpperEntries n × UpperEntries n) := siteNormalizedVelocity p law γ xw k
    let Γ (xw : UpperEntries n × UpperEntries n) := siteGamma p law γ xw k
    let Λ (xw : UpperEntries n × UpperEntries n) := siteLambda p xw.1 k
    let A (xw : UpperEntries n × UpperEntries n) := smallPart (N^(-p.ν)) (xw.1 k)
    let Y (xw : UpperEntries n × UpperEntries n) := Real.sqrt (gaussianTime p law n)*xw.2 k
    let smallFourth := N^(p.ν*(α-4)-1)
    let middleSecond := N^(p.ρ*(α-2)-1)
    let s := gaussianTime p law n/N
    let f₁ (xw : UpperEntries n × UpperEntries n) := V xw * firstSiteTaylorError (H (D xw)) (Γ xw)
    let f₂ (xw : UpperEntries n × UpperEntries n) := (Y xw)^2 * secondSiteTaylorError (H (U xw)) (Λ xw)
    let f₃ (xw : UpperEntries n × UpperEntries n) := iteratedDeriv 2 (H (U xw)) 0
    let T := L*2^4*(μ.real bad + ((2*r-1)‼ : ℝ)*(2/N)^r)
    let K := 96*Cgood*Cmass*(C₄+C₂+1)+4
    (∫ t : ℝ, t^4 ∂cond (scaledEntryLaw law n) (belowCutoff (N^(-p.ν)))) ≤ C₄*smallFourth →
    (∫ xw, (Λ xw)^2 ∂μ) ≤ C₂*middleSecond →
    (∫ xw, B (D xw) ∂μ) ≤ Cmass*M →
    (∫ xw, B (U xw) ∂μ) ≤ Cmass*M →
    (∀ xw ∉ bad,
      ‖f₁ xw‖ ≤ (Cgood*N^(8*ε))*(B (D xw)*(|A xw|+|Y xw|)^4) ∧
      ‖f₂ xw‖ ≤ (Cgood*N^(8*ε))*(B (U xw)*((Λ xw)^2*(Y xw)^2)) ∧
      ‖f₃ xw‖ ≤ (Cgood*N^(4*ε))*B (U xw)) →
    (∀ xw ∈ bad, ‖f₁ xw‖ ≤ L*(1+|xw.2 k|)^4 ∧
      ‖f₂ xw‖ ≤ L*(1+|xw.2 k|)^4 ∧ ‖f₃ xw‖ ≤ L*(1+|xw.2 k|)^4) →
    |∫ xw, V xw * deriv (H (D xw)) (Γ xw) ∂μ| ≤
      K*(N^(8*ε)*(smallFourth+s^2+s*middleSecond)*M +
        N^(4*ε)*s*M*(if label k = true ∨ k.1.1 = k.1.2 then 1 else 0)+T) := by
  intro μ N H D U V Γ Λ A Y smallFourth middleSecond s f₁ f₂ f₃ T K
    hm₄ hm₂ hmassD hmassU hgood hbadF
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hs : 0 ≤ s := div_nonneg (gaussianTime_nonneg p law n) hN.le
  have hs₁ : s ≤ 1 := (div_le_one hN).2 (ht.trans hN₁)
  have h₄ : 0 ≤ smallFourth := Real.rpow_nonneg hN.le _
  have h₂ : 0 ≤ middleSecond := Real.rpow_nonneg hN.le _
  have hf₁ := norm_integral_removed_fourth_le_good_bad p law hn label k hp hγ ht
    (f := f₁) hB hB₀ hC hr hbad
    (show 0 ≤ Cgood*N^(8*ε) by positivity) hL (mul_nonneg hC₄ h₄) hm₄
    (fun xw hx => (hgood xw hx).1) (fun xw hx => (hbadF xw hx).1)
  have hf₂ := norm_integral_large_middle_noise_le_good_bad p law hn label k hp hγ ht
    (f := f₂) hB hB₀ hC hr hbad
    (show 0 ≤ Cgood*N^(8*ε) by positivity) hL (mul_nonneg hC₂ h₂) hm₂
    (fun xw hx => (hgood xw hx).2.1) (fun xw hx => (hbadF xw hx).2.1)
  have hf₃ := norm_integral_large_le_good_bad p law hn label k hp γ
    (f := f₃) hB hB₀ hC hr hbad
    (show 0 ≤ Cgood*N^(4*ε) by positivity) hL
    (fun xw hx => (hgood xw hx).2.2) (fun xw hx => (hbadF xw hx).2.2)
  have hSite := abs_integral_siteTaylor_le hn p law label hp E η proj i j hη k hγ ht hF
    (by simpa only [Real.norm_eq_abs] using hf₁)
    (by simpa only [Real.norm_eq_abs] using hf₂)
    (by simpa only [Real.norm_eq_abs] using hf₃)
  let I : ℝ := if label k = true ∨ k.1.1 = k.1.2 then 1 else 0
  have hI : 0 ≤ I := by dsimp only [I]; split <;> norm_num
  have hI₁ : I ≤ 1 := by dsimp only [I]; split <;> norm_num
  have hT : 0 ≤ T := by
    dsimp only [T]
    positivity
  let c := 96*Cgood*Cmass*(C₄+C₂+1)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let R₁ := N^(8*ε)*(smallFourth+s^2)*M
  let R₂ := N^(8*ε)*(s*middleSecond)*M
  let R₃ := N^(4*ε)*s*M*I
  have hR₁ : 0 ≤ R₁ := by dsimp only [R₁]; positivity
  have hR₂ : 0 ≤ R₂ := by dsimp only [R₂]; positivity
  have hR₃ : 0 ≤ R₃ := by dsimp only [R₃]; positivity
  have hD : (Cgood*N^(8*ε))*(8*(C₄*smallFourth+12*s^2)*(∫ xw, B (D xw) ∂μ))+T ≤ c*R₁+T := by
    have hCoeff : 8*(C₄*smallFourth+12*s^2) ≤ 96*(C₄+C₂+1)*(smallFourth+s^2) := by
      nlinarith only [h₄, mul_nonneg hC₄ h₄, mul_nonneg hC₂ h₄, mul_nonneg hC₄ (sq_nonneg s),
        mul_nonneg hC₂ (sq_nonneg s)]
    calc
      _ ≤ (Cgood*N^(8*ε))*(8*(C₄*smallFourth+12*s^2)*(Cmass*M))+T := by gcongr
      _ ≤ (Cgood*N^(8*ε))*(96*(C₄+C₂+1)*(smallFourth+s^2)*(Cmass*M))+T := by gcongr
      _ = _ := by dsimp only [c, R₁]; ring
  have hU₂ : (Cgood*N^(8*ε))*(2*s*(C₂*middleSecond)*(∫ xw, B (U xw) ∂μ))+T ≤ c*R₂+T := by
    have hCoeff : 2*C₂ ≤ 96*(C₄+C₂+1) := by linarith
    calc
      _ ≤ (Cgood*N^(8*ε))*(2*s*(C₂*middleSecond)*(Cmass*M))+T := by gcongr
      _ = (Cgood*N^(8*ε))*((2*C₂)*(s*middleSecond)*(Cmass*M))+T := by ring
      _ ≤ (Cgood*N^(8*ε))*((96*(C₄+C₂+1))*(s*middleSecond)*(Cmass*M))+T := by gcongr
      _ = _ := by dsimp only [c, R₂]; ring
  have hU₃ : 2*s*I*((Cgood*N^(4*ε))*(∫ xw, B (U xw) ∂μ)+T) ≤ c*R₃+2*T := by
    have hCoeff : 2*Cgood*Cmass ≤ c := by
      have hbase : 2 ≤ 96*(C₄+C₂+1) := by linarith
      dsimp only [c]
      nlinarith only [mul_le_mul_of_nonneg_right hbase (mul_nonneg hCgood hCmass)]
    have hsI : s*I ≤ 1 := by simpa only [one_mul] using (mul_le_mul hs₁ hI₁ hI zero_le_one)
    calc
      _ ≤ 2*s*I*((Cgood*N^(4*ε))*(Cmass*M)+T) := by gcongr
      _ = (2*Cgood*Cmass)*R₃+2*(s*I)*T := by dsimp only [R₃]; ring
      _ ≤ _ := by gcongr; simpa only [mul_one] using mul_le_mul_of_nonneg_left hsI (by norm_num : (0:ℝ) ≤ 2)
  change |∫ xw, V xw * deriv (H (D xw)) (Γ xw) ∂μ| ≤
    K*(N^(8*ε)*(smallFourth+s^2+s*middleSecond)*M+R₃+T)
  calc
    _ ≤ (c*R₁+T)+(c*R₂+T)+(c*R₃+2*T) := hSite.trans (add_le_add (add_le_add hD hU₂) hU₃)
    _ = c*(R₁+R₂+R₃)+4*T := by ring
    _ ≤ (c+4)*(R₁+R₂+R₃+T) := by nlinarith only [hR₁, hR₂, hR₃, mul_nonneg hc hT]
    _ = _ := by dsimp only [K, c, R₁, R₂]; ring

end LevyProbe
