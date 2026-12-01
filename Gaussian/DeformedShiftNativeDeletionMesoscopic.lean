module

public import Gaussian.DeformedShiftDeletionMesoscopicScale
public import Gaussian.DeformedShiftNativeDeletionL2

/-! The deleted statistic has the variance scale used by the mesoscopic
phase expansion in (6.78).
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology Interval

namespace LevyProbe

/-- Under the original native assumptions, a compact mesoscopic primitive
with the stated derivative bounds has deletion variance of order `1/(n*q)`. -/
theorem eventually_integral_sq_deformedShiftDeletionStatistic_le_mesoscopic
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let h := 1/(32*A^2)
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ (i : Fin n) (f : ℝ → ℝ) (a b q R B : ℝ),
          let c := E₀-r/4
          let d := E₀+r/4
          let ℓ := 2*(n : ℝ)^(4*δ-1)
          ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ Icc a b →
          a ≤ c → d ≤ b → deriv f a = 0 → deriv f b = 0 → deriv f c = 0 → deriv f d = 0 →
          ℓ ≤ q → q ≤ h → h < R → 1 ≤ R → Real.sqrt ((n : ℝ)*q) ≤ R →
          ℓ*Real.sqrt ((n : ℝ)*q) ≤ q → 0 ≤ B →
          (∫ x, |f x|) ≤ B*R → (∫ x, |deriv f x|) ≤ B →
          (∫ x, |deriv (deriv f) x|) ≤ B/q →
          (∫ x in a..c, |deriv (deriv f) x|)+(∫ x in d..b, |deriv (deriv f) x|) ≤ B/R →
          (∫ w, (deformedShiftDeletionStatistic (gaussianFrom u t) f i w)^2 ∂gaussianFrom u t) ≤
            C*B^2/((n : ℝ)*q) := by
  intro h
  obtain ⟨D,hD,hVar⟩ := eventually_sqrt_integral_sq_deformedShiftDeletionStatistic_le_native_contours hδ hδ₄ hA
  let J := ∫ y, |deriv unitShiftBump y|
  have hJ : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
  have hh : 0 < h := by unfold h; positivity
  have hh₁ : h ≤ 1 := by
    unfold h
    exact (div_le_one (by positivity)).2 (by nlinarith only [hA,sq_nonneg (A-1)])
  let K := (8+20*Real.sqrt D+8*h+2*J*Real.sqrt D)/(2*Real.pi)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K^2,sq_pos_of_pos hK,?_⟩
  filter_upwards [hVar,eventually_gt_atTop (0:ℕ)] with n hv hn
  intro u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu i f a b q R B c d ℓ
    hf hfc hfs hac hdb hfa hfb hfd₁ hfd₂ hℓq hqh hhR hR hRN hℓN hB h₀ h₁ h₂ hfar
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hℓ : 0 < ℓ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hn' _)
  have hq : 0 < q := hℓ.trans_le hℓq
  have hv := hv u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu i f a b q R hf hfc hfs
    hac hdb hfa hfb hfd₁ hfd₂ hℓq hqh hhR
  have hm := deformedShiftDeletionContour_bound_mesoscopic hn' hD.le hh.le hℓ.le hq
    (hqh.trans hh₁) hJ hB hR hRN hℓN h₀ h₁ h₂ hfar
  let V := ∫ w, (deformedShiftDeletionStatistic (gaussianFrom u t) f i w)^2 ∂gaussianFrom u t
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hb : Real.sqrt V ≤ K*B/Real.sqrt ((n : ℝ)*q) := by
    refine (hv.trans hm).trans_eq ?_
    unfold K
    ring
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg V) hb 2
  rw [Real.sq_sqrt hV,div_pow,mul_pow,Real.sq_sqrt (mul_nonneg hn'.le hq.le)] at hsq
  exact hsq

end LevyProbe
