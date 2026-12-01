module

public import Gaussian.DeformedShiftDeletionAllHeights
public import Gaussian.DeformedShiftDeletionContourL2
public import Gaussian.DeformedShiftVerticalCutoffTail
import Gaussian.GOEConditioning

/-! The source's quadratic phase remainder uses the square mean of the
actual centered Gaussian deletion, with the same contour scale.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

private theorem intervalIntegral_abs_le_whole_of_compact {g : ℝ → ℝ} (hg : Integrable g)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, |g x|) ≤ ∫ x, |g x| := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_le_integral hg.abs (ae_of_all _ fun _ => abs_nonneg _)

/-- Quantitative (6.74), retaining the lower strip, the balance height,
the outer spatial derivative, and the far vertical cutoff. -/
theorem eventually_sqrt_integral_sq_deformedShiftDeletionStatistic_le_native_contours
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let h := 1/(32*A^2)
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ (i : Fin n) (f : ℝ → ℝ) (a b q R : ℝ),
          let c := E₀-r/4
          let d := E₀+r/4
          let ℓ := 2*(n : ℝ)^(4*δ-1)
          let V := C/(n : ℝ)
          ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ Icc a b →
          a ≤ c → d ≤ b → deriv f a = 0 → deriv f b = 0 → deriv f c = 0 → deriv f d = 0 →
          ℓ ≤ q → q ≤ h → h < R →
          let L₀ := ∫ x, |f x|
          let L₁ := ∫ x, |deriv f x|
          let L₂ := ∫ x, |deriv (deriv f) x|
          let Lfar := (∫ x in a..c, |deriv (deriv f) x|)+(∫ x in d..b, |deriv (deriv f) x|)
          Real.sqrt (∫ w, (deformedShiftDeletionStatistic (gaussianFrom u t) f i w)^2 ∂gaussianFrom u t) ≤
            (8*ℓ*L₂+4*Real.sqrt V*Real.sqrt q*L₂+16*Real.sqrt V/Real.sqrt q*L₁+
              8*h*Lfar+2*(∫ y, |deriv unitShiftBump y|)*Real.sqrt (V/R^3)*L₀)/(2*Real.pi) := by
  intro h
  obtain ⟨C,hC,hV⟩ := eventually_deformedShift_native_deletionTrace_ward_all_heights hδ hδ₄ hA
  refine ⟨C,hC,?_⟩
  filter_upwards [hV,eventually_gt_atTop (0:ℕ)] with n hV hn
  intro u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu i f a b q R c d ℓ V
    hf hfS hfSupp hac hdb hfa hfb hfc hfd hℓq hqh hhR L₀ L₁ L₂ Lfar
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hℓ : 0 < ℓ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hN _)
  have hq := hℓ.trans_le hℓq
  have hh := hq.trans_le hqh
  have hR := hh.trans hhR
  have hR₂ : h ≤ 2*R := by linarith only [hhR,hR]
  have hV₀ : 0 ≤ V := by unfold V; positivity
  have hcd : c ≤ d := by dsimp only [c,d]; linarith only [hr]
  have hab := hac.trans (hcd.trans hdb)
  let χ := scaledShiftCutoff R
  have hχ : ContDiff ℝ 1 χ := (contDiff_scaledShiftCutoff R).of_le (by simp)
  have hχS : HasCompactSupport χ := hasCompactSupport_scaledShiftCutoff hR
  have hVar (z : ℂ) (_ : z.re ∈ Icc a b) (hz : |z.im| ∈ Icc ℓ (2*R))
      (hzD : z.re ∈ Icc c d ∨ h ≤ |z.im|) :
      (∫ w, ‖deformedShiftDeletionTrace i z w-
        (∫ v, deformedShiftDeletionTrace i z v ∂gaussianFrom u t)‖^2 ∂gaussianFrom u t) ≤ V/|z.im|^3 := by
    have hhID : h = (1/(16*A^2))/2 := by unfold h; ring
    rw [hhID] at hzD
    refine (hV u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu z hz.1 hzD i).trans_eq ?_
    unfold V
    ring
  have hPhase := sqrt_integral_sq_deformedShiftDeletionStatistic_le_of_contours
    (μ := gaussianFrom u t) i hf hχ hfS hχS hac hcd hdb hℓ hℓq hqh hR₂ hhR hfSupp
    (by simpa only [neg_mul] using tsupport_scaledShiftCutoff_subset hR)
    hfa hfb hfc hfd (fun y hy => scaledShiftCutoff_eq_one hR (abs_lt.mpr hy).le)
    (even_scaledShiftCutoff R) (fun y => by
      obtain ⟨hy₀,hy₁⟩ := scaledShiftCutoff_mem_Icc R y
      rwa [abs_of_nonneg hy₀]) hV₀ hVar
  dsimp only at hPhase
  have hf₁ : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2
  have hI₀ := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hfS
  have hI₁ := hf₁.continuous.integrable_of_hasCompactSupport (μ := volume) hfS.deriv
  have hI₂ := hf₁.continuous_deriv_one.integrable_of_hasCompactSupport (μ := volume) hfS.deriv.deriv
  have hCut := intervalIntegral_abs_deriv_scaledShiftCutoff_ward_le hV₀ hR hh hR₂
  have hFar : Lfar*(4*(h-ℓ)) ≤ Lfar*(4*h) := by
    apply mul_le_mul_of_nonneg_left (by linarith only [hℓ])
    unfold Lfar
    exact add_nonneg (intervalIntegral.integral_nonneg hac fun _ _ => abs_nonneg _)
      (intervalIntegral.integral_nonneg hdb fun _ _ => abs_nonneg _)
  have hH : 4*Real.sqrt V/Real.sqrt h ≤ 4*Real.sqrt V/Real.sqrt q :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hq) (Real.sqrt_le_sqrt hqh)
  have hTop : (∫ x in a..b, |deriv f x|)*(4*Real.sqrt V/Real.sqrt h) ≤ L₁*(4*Real.sqrt V/Real.sqrt q) :=
    mul_le_mul (intervalIntegral_abs_le_whole_of_compact hI₁ hab) hH (by positivity)
      (integral_nonneg (fun _ => abs_nonneg _))
  have hTail : (∫ x in a..b, |f x|)*(∫ y in h..2*R, |deriv χ y| * Real.sqrt (V/y^3)) ≤
      L₀*((∫ y, |deriv unitShiftBump y|)*Real.sqrt (V/R^3)) :=
    mul_le_mul (intervalIntegral_abs_le_whole_of_compact hI₀ hab) hCut
      (intervalIntegral.integral_nonneg hR₂ fun _ _ => by positivity)
      (integral_nonneg (fun _ => abs_nonneg _))
  have hLow : (∫ x in c..d, |deriv (deriv f) x|)*(2*Real.sqrt V*Real.sqrt q) ≤
      L₂*(2*Real.sqrt V*Real.sqrt q) :=
    mul_le_mul_of_nonneg_right (intervalIntegral_abs_le_whole_of_compact hI₂ hcd) (by positivity)
  have hMid : (∫ x in c..d, |deriv f x|)*(4*Real.sqrt V/Real.sqrt q) ≤
      L₁*(4*Real.sqrt V/Real.sqrt q) :=
    mul_le_mul_of_nonneg_right (intervalIntegral_abs_le_whole_of_compact hI₁ hcd) (by positivity)
  have hUpper := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add hLow hMid) hFar) hTop) hTail) (by norm_num : 0 ≤ (2:ℝ))
  refine hPhase.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact (add_le_add (le_refl (8*ℓ*L₂)) hUpper).trans_eq (by ring)

end LevyProbe
