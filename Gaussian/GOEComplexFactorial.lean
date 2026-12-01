module

public import Gaussian.GOECentralLabelLocalization
public import Gaussian.GOEOddFactorialTranslation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Complex factorial expectations use the same unfolding and ordered
distinct multiplicities as the real GOE test. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- A factorial sum evaluated on ascending unfolded GOE coordinates. -/
def goeUnfoldedFactorialSum {n k : ℕ} (J : Finset (Fin k ↪ Fin n))
    (G : (Fin k → ℝ) → ℂ) (s : ℝ) (x : UpperEntries n) : ℂ :=
  ∑ ρ ∈ J, G (fun i => goeAscendingUnfoldedTuple x (ρ i) + s)

/-- Expectation of the full or a label-restricted ascending GOE factorial sum. -/
def goeUnfoldedFactorialExpectation {n k : ℕ} (J : Finset (Fin k ↪ Fin n))
    (G : (Fin k → ℝ) → ℂ) (s : ℝ) : ℂ :=
  ∫ x, goeUnfoldedFactorialSum J G s x ∂goe n

private theorem measurable_goeUnfoldedFactorialArgument {n k : ℕ} (ρ : Fin k ↪ Fin n) (s : ℝ) :
    Measurable (fun x : UpperEntries n => (fun i => goeAscendingUnfoldedTuple x (ρ i) + s)) :=
  Measurable.of_eval fun i => ((measurable_pi_apply (ρ i)).comp (measurable_goeAscendingUnfoldedTuple n)).add_const s

/-- Every bounded measurable tuple test gives an integrable finite factorial sum. -/
theorem integrable_goeUnfoldedFactorialSum {n k : ℕ} (J : Finset (Fin k ↪ Fin n))
    {G : (Fin k → ℝ) → ℂ} (hG : Measurable G) {B : ℝ} (hB : ∀ v, ‖G v‖ ≤ B) (s : ℝ) :
    Integrable (goeUnfoldedFactorialSum J G s) (goe n) := by
  apply integrable_finsetSum
  intro ρ _
  exact (integrable_const B).mono' (hG.comp (measurable_goeUnfoldedFactorialArgument ρ s)).aestronglyMeasurable
    (ae_of_all _ fun x => hB _)

private theorem integral_real_goeUnfoldedFactorialSum_eq_factorialTest {n k : ℕ} {G : (Fin k → ℝ) → ℝ}
    (hG : Measurable G) {B : ℝ} (hB : ∀ v, ‖G v‖ ≤ B) (s : ℝ) :
    (∫ x : UpperEntries n, ∑ ρ : Fin k ↪ Fin n, G (fun i => goeAscendingUnfoldedTuple x (ρ i) + s) ∂goe n) =
      factorialTest (goe n) 0 (semicircleDensity 0) (fun v => G (fun i => v i + s)) := by
  let H (v : Fin k → ℝ) := G (fun i => ((n : ℝ) * semicircleDensity 0) * v i + s)
  have hH : Measurable H := hG.comp (Measurable.of_eval fun i =>
    ((measurable_pi_apply i).const_mul _).add_const _)
  have hTest : factorialTest (goe n) 0 (semicircleDensity 0) (fun v => G (fun i => v i + s)) =
      ∫ v, H v ∂correlation (goe n) k := by simp only [factorialTest, sub_zero, H]
  rw [hTest, integral_correlation (goe n) H hH (fun v => hB _)]
  apply integral_congr_ae
  filter_upwards with x
  obtain ⟨σ, hσ⟩ := exists_perm_ascendingGOEEigenvalue x
  change tupleFactorialSum H (ascendingGOEEigenvalue x) = tupleFactorialSum H (eigenvalue x)
  rw [hσ]
  exact tupleFactorialSum_comp_perm H (eigenvalue x) σ

private theorem re_goeUnfoldedFactorialExpectation_univ {n k : ℕ} {G : (Fin k → ℝ) → ℂ}
    (hG : Measurable G) {B : ℝ} (hB : ∀ v, ‖G v‖ ≤ B) (s : ℝ) :
    (goeUnfoldedFactorialExpectation (n := n) Finset.univ G s).re =
      factorialTest (goe n) 0 (semicircleDensity 0) (fun v => (G (fun i => v i + s)).re) := by
  have hInt := integrable_goeUnfoldedFactorialSum (n := n) Finset.univ hG hB s
  unfold goeUnfoldedFactorialExpectation
  rw [show (∫ x, goeUnfoldedFactorialSum (n := n) Finset.univ G s x ∂goe n).re =
    ∫ x, (goeUnfoldedFactorialSum Finset.univ G s x).re ∂goe n from (integral_re hInt).symm]
  simp only [goeUnfoldedFactorialSum, Complex.re_sum]
  apply integral_real_goeUnfoldedFactorialSum_eq_factorialTest (Complex.continuous_re.measurable.comp hG)
  exact fun v => (RCLike.abs_re_le_norm (G v)).trans (hB v)

private theorem im_goeUnfoldedFactorialExpectation_univ {n k : ℕ} {G : (Fin k → ℝ) → ℂ}
    (hG : Measurable G) {B : ℝ} (hB : ∀ v, ‖G v‖ ≤ B) (s : ℝ) :
    (goeUnfoldedFactorialExpectation (n := n) Finset.univ G s).im =
      factorialTest (goe n) 0 (semicircleDensity 0) (fun v => (G (fun i => v i + s)).im) := by
  have hInt := integrable_goeUnfoldedFactorialSum (n := n) Finset.univ hG hB s
  unfold goeUnfoldedFactorialExpectation
  rw [show (∫ x, goeUnfoldedFactorialSum (n := n) Finset.univ G s x ∂goe n).im =
    ∫ x, (goeUnfoldedFactorialSum Finset.univ G s x).im ∂goe n from (integral_im hInt).symm]
  simp only [goeUnfoldedFactorialSum, Complex.im_sum]
  apply integral_real_goeUnfoldedFactorialSum_eq_factorialTest (Complex.continuous_im.measurable.comp hG)
  exact fun v => (RCLike.abs_im_le_norm (G v)).trans (hB v)

/-- The all-size central-strip comparison also holds for compact continuous complex tests. -/
theorem exists_norm_goeUnfoldedFactorialExpectation_translate_sub_le {k : ℕ} (hk : 0 < k)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {n : ℕ}, k ≤ n → ∀ {a b : ℝ}, a ≤ b →
      ∀ G : (Fin k → ℝ) → ℂ, Continuous G → HasCompactSupport G →
      (∀ v ∈ tsupport G, (∀ i j : Fin k, |v i - v j| ≤ L) ∧
        ∀ i t, t ∈ Icc a b → |goeHermiteMicroscopicScale n * (v i + t)| ≤ 1 / 2) →
      ‖goeUnfoldedFactorialExpectation (n := n) Finset.univ G (-b) -
        goeUnfoldedFactorialExpectation (n := n) Finset.univ G (-a)‖ ≤
        2 * Real.sqrt (C * ((Real.sqrt n)⁻¹ + (b - a) / n)) * ∫ v, ‖G v‖ := by
  obtain ⟨C, hC, hT⟩ := exists_norm_goe_factorialTest_translate_sub_le_continuous hk hL
  refine ⟨C, hC, fun {n} hn {a b} hab G hG hS hGeo => ?_⟩
  let G₁ (v : Fin k → ℝ) := (G v).re
  let G₂ (v : Fin k → ℝ) := (G v).im
  let K := Real.sqrt (C * ((Real.sqrt n)⁻¹ + (b - a) / n))
  let z := goeUnfoldedFactorialExpectation (n := n) Finset.univ G (-b) -
    goeUnfoldedFactorialExpectation (n := n) Finset.univ G (-a)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuous hG
  have h₁ : Continuous G₁ := Complex.continuous_re.comp hG
  have h₂ : Continuous G₂ := Complex.continuous_im.comp hG
  have hs₁ : tsupport G₁ ⊆ tsupport G := closure_mono fun v hv h => hv (by simp [G₁, h])
  have hs₂ : tsupport G₂ ⊆ tsupport G := closure_mono fun v hv h => hv (by simp [G₂, h])
  have hc₁ : HasCompactSupport G₁ := hS.of_isClosed_subset isClosed_closure hs₁
  have hc₂ : HasCompactSupport G₂ := hS.of_isClosed_subset isClosed_closure hs₂
  have hn₁ (v : Fin k → ℝ) : ‖G₁ v‖ ≤ ‖G v‖ := by
    rw [Real.norm_eq_abs]
    exact RCLike.abs_re_le_norm (G v)
  have hn₂ (v : Fin k → ℝ) : ‖G₂ v‖ ≤ ‖G v‖ := by
    rw [Real.norm_eq_abs]
    exact RCLike.abs_im_le_norm (G v)
  have hInt : Integrable (fun v => ‖G v‖) := hG.norm.integrable_of_hasCompactSupport hS.norm
  have hInt₁ : Integrable (fun v => ‖G₁ v‖) := h₁.norm.integrable_of_hasCompactSupport hc₁.norm
  have hInt₂ : Integrable (fun v => ‖G₂ v‖) := h₂.norm.integrable_of_hasCompactSupport hc₂.norm
  have hBound₁ : ‖z.re‖ ≤ K * ∫ v, ‖G v‖ := by
    unfold z
    rw [Complex.sub_re, re_goeUnfoldedFactorialExpectation_univ hG.measurable hB,
      re_goeUnfoldedFactorialExpectation_univ hG.measurable hB]
    have h := hT hn hab G₁ h₁ hc₁ (fun v hv => hGeo v (hs₁ hv))
    simpa only [sub_eq_add_neg, G₁, K] using h.trans (mul_le_mul_of_nonneg_left
      (integral_mono hInt₁ hInt hn₁) (Real.sqrt_nonneg _))
  have hBound₂ : ‖z.im‖ ≤ K * ∫ v, ‖G v‖ := by
    unfold z
    rw [Complex.sub_im, im_goeUnfoldedFactorialExpectation_univ hG.measurable hB,
      im_goeUnfoldedFactorialExpectation_univ hG.measurable hB]
    have h := hT hn hab G₂ h₂ hc₂ (fun v hv => hGeo v (hs₂ hv))
    simpa only [sub_eq_add_neg, G₂, K] using h.trans (mul_le_mul_of_nonneg_left
      (integral_mono hInt₂ hInt hn₂) (Real.sqrt_nonneg _))
  change ‖z‖ ≤ 2 * K * ∫ v, ‖G v‖
  calc
    _ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = ‖z.re‖ + ‖z.im‖ := by simp
    _ ≤ (K * ∫ v, ‖G v‖) + K * ∫ v, ‖G v‖ := add_le_add hBound₁ hBound₂
    _ = _ := by ring

end LevyProbe
