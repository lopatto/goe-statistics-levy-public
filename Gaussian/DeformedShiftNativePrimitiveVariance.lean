module

public import Gaussian.DeformedShiftPhysicalPrimitive
public import Gaussian.DeformedShiftNativeDeletionMesoscopic

/-! The actual cutoff heat primitive satisfies the native deletion
variance estimate, with the distant spectral cutoff kept explicitly. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval NNReal

namespace LevyProbe

/-- The source mesoscopic primitive at its actual heat time has deleted
statistic variance of order `1/(n*time)` in the centered native chart. -/
theorem eventually_integral_sq_deformedShiftDeletionStatistic_le_rawHeatProfile
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A)
    {density : ℝ≥0} (hρ : 0 < density) :
    let h := 1/(32*A^2)
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
        RegularAt u 0 r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ (time cutoff : ℝ≥0) (rInner R : ℝ), 0 < time → time ≤ 1 → time ≤ cutoff →
          (time : ℝ) ≤ rInner → 2*rInner < (density : ℝ)*(r/4) →
          let q : ℝ := time
          let ℓ := 2*(n : ℝ)^(4*δ-1)
          ℓ ≤ q → q ≤ h → h < R → 1 ≤ R → 1 ≤ (density : ℝ)*R →
          Real.sqrt ((n : ℝ)*q) ≤ R → ℓ*Real.sqrt ((n : ℝ)*q) ≤ q →
          ∀ i : Fin n,
            let f := deformedShiftGrowingRawHeatProfileTest time density cutoff rInner R
            (∫ w, (deformedShiftDeletionStatistic (gaussianFrom u t) f i w)^2 ∂gaussianFrom u t) ≤
              C/((n : ℝ)*q) := by
  intro h
  obtain ⟨V,hV,hVar⟩ := eventually_integral_sq_deformedShiftDeletionStatistic_le_mesoscopic hδ hδ₄ hA
  obtain ⟨B,hB,hNorm⟩ := exists_deformedShiftGrowingRawHeatProfileTest_norms hρ
  refine ⟨V*(2*B)^2,by positivity,?_⟩
  filter_upwards [hVar] with n hVar
  intro u r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu time cutoff rInner R ht htime₁ htc hrInner hInner
    q ℓ hℓq hqh hhR hR₁ hρR hRN hℓN i f
  let xLeft := -(3*R)
  let xRight := 3*R
  let c := -(r/4)
  let d := r/4
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  obtain ⟨hf,hfS,hfSupp,_,h₀,h₁,h₂,hc₀,ha₀,hFar⟩ :=
    hNorm time cutoff rInner R ht htime₁ htc hrInner hR hρR
  have hxc : xLeft ≤ c := by dsimp only [xLeft,c]; linarith only [hr₁,hR₁]
  have hdx : d ≤ xRight := by dsimp only [xRight,d]; linarith only [hr₁,hR₁]
  have hcd : |c| = r/4 := by unfold c; rw [abs_neg,abs_of_pos (by positivity)]
  have hdd : |d| = r/4 := by unfold d; rw [abs_of_pos (by positivity)]
  have hdc : r/4 < R := by linarith only [hr₁,hR₁]
  have hdc₀ : deriv f c = 0 := hc₀ c (hcd.symm ▸ hdc) (hcd.symm ▸ hInner)
  have hdd₀ : deriv f d = 0 := hc₀ d (hdd.symm ▸ hdc) (hdd.symm ▸ hInner)
  have hxLeft : deriv f xLeft = 0 := ha₀ xLeft (by
    unfold xLeft
    rw [abs_neg,abs_of_pos (by positivity)]
    linarith only [hR])
  have hxRight : deriv f xRight = 0 := ha₀ xRight (by
    unfold xRight
    rw [abs_of_pos (by positivity)]
    linarith only [hR])
  have hSupport : tsupport f ⊆ Icc xLeft xRight := hfSupp.trans (Icc_subset_Icc
    (by dsimp only [xLeft]; linarith only [hR]) (by dsimp only [xRight]; linarith only [hR]))
  have hFarLeft : (∫ x in xLeft..c, |deriv (deriv f) x|) ≤ B/R := by
    rw [intervalIntegral.integral_of_le hxc]
    apply hFar _ measurableSet_Ioc
    intro x hx
    have hx₀ : x ≤ -(r/4) := hx.2
    rw [abs_of_neg (hx₀.trans_lt (by linarith only [hr]))]
    exact hInner.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hx₀]) (by positivity))
  have hFarRight : (∫ x in d..xRight, |deriv (deriv f) x|) ≤ B/R := by
    rw [intervalIntegral.integral_of_le hdx]
    apply hFar _ measurableSet_Ioc
    intro x hx
    have hx₀ : r/4 < x := hx.1
    rw [abs_of_pos ((show 0 < r/4 by positivity).trans hx₀)]
    exact hInner.trans_le (mul_le_mul_of_nonneg_left hx₀.le (by positivity))
  have hL : (∫ x in xLeft..c, |deriv (deriv f) x|)+(∫ x in d..xRight, |deriv (deriv f) x|) ≤ (2*B)/R :=
    (add_le_add hFarLeft hFarRight).trans_eq (by ring)
  have hBB : B ≤ 2*B := by linarith only [hB]
  have h := hVar u 0 r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu i f xLeft xRight q R (2*B)
    (hf.of_le (by simp)) hfS hSupport (by simp only [zero_sub]; exact hxc) (by simp only [zero_add]; exact hdx)
    hxLeft hxRight (by simp only [zero_sub]; exact hdc₀) (by simp only [zero_add]; exact hdd₀)
    hℓq hqh hhR hR₁ hRN hℓN (by positivity)
    (h₀.trans (mul_le_mul_of_nonneg_right hBB hR.le)) (h₁.trans hBB)
    (h₂.trans (div_le_div_of_nonneg_right hBB (by positivity)))
    (by simpa only [zero_sub,zero_add] using hL)
  exact h

end LevyProbe
