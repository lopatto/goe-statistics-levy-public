module

public import Gaussian.DeformedShiftT2InnerHighArea
public import Gaussian.DeformedShiftT2OffRealEnvelope
public import Gaussian.DeformedShiftT2InnerHighCovariance
import Gaussian.GOEConditioning

/-! The actual high inner deletion covariance gains one factor of the
inverse square root of the matrix size under the outer Schur weight. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace LevyProbe

set_option maxHeartbeats 550000 in
theorem eventually_norm_integral_deformedShiftT2_inner_high_covariance_le
    {h : ℝ} (hh : 0 < h) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n)
      (_hu : ∀ j k, j ≠ k → symmetricFill u j k = 0) (i : Fin n) (t : ℝ),
      0 < t → t ≤ min 1 (min (h/4) ((h/4)^2/4)) →
      ∀ (W : UpperEntries n → ℂ), Measurable W → MemLp W 2 (gaussianFrom u t) →
      ∀ {f : ℝ → ℝ}, ContDiff ℝ 2 f → HasCompactSupport f →
      ∀ {a b R B : ℝ}, a ≤ b → h < R → 1 ≤ R → 0 ≤ B →
        deriv f a=0 → deriv f b=0 → (∀ x ∉ Icc a b, deriv (deriv f) x=0) →
        (∫ x, |f x|) ≤ B*R → (∫ x, |deriv f x|) ≤ B →
        let χ := scaledShiftCutoff R
        let μ := gaussianFrom u t
        let F := deformedShiftComplexDeletionCovariance μ i W
        let S : Set (ℝ × ℝ) := {p | h ≤ |p.2|}
        let L := Real.sqrt (∫ w, ‖W w‖^2 ∂μ)
        ‖∫ p in S, helfferDbarTwice f χ p.1 p.2*F ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖ ≤
          C*B*(L/Real.sqrt n)*(1+Real.log (2*R/h)) := by
  let h₀ := h/4
  have hh₀ : 0 < h₀ := by unfold h₀; positivity
  obtain ⟨A,hA,hCov⟩ := eventually_norm_deformedShiftComplexDeletionCovariance_deriv_le_high hh₀
  obtain ⟨D,hD,hHigh⟩ := exists_norm_integral_deformedShiftT2_inner_high_le
  refine ⟨(16/Real.sqrt h+D)*A,by positivity,?_⟩
  filter_upwards [hCov] with n hCov
  intro u hu i t ht htHi W hW hW₂ f hf hfSupp a b R B hab hhR hR₁ hB ha hb hSupp hLf hLd χ μ F S L
  let C := A*(L/Real.sqrt n)
  let K := 8*C/Real.sqrt h
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hR : 0 < R := hh.trans hhR
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hsN := Real.sqrt_pos.mpr hn
  obtain ⟨hV,hDeri⟩ := hCov u hu i t ht htHi W hW hW₂
  have hPt (x y : ℝ) (hy : R ≤ |y|) : ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C*|y|^(-(3/2:ℝ)) := by
    let z := (x:ℂ)+(y:ℂ)*Complex.I
    have hZ : z.im=y := by simp [z,Complex.mul_im]
    have hY : 0 < |y| := hR.trans_le hy
    have hY' : 2*h₀ ≤ |z.im| := by rw [hZ]; unfold h₀; linarith only [hhR,hy,hh]
    have h := hV z hY'
    rw [hZ] at h
    refine h.trans_eq ?_
    have hPow : |y|^(3/2:ℝ)=|y| *Real.sqrt |y| := by
      rw [Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one |y|]
      rw [← Real.rpow_add hY]
      congr 1
      ring
    rw [Real.rpow_neg hY.le,hPow]
    unfold C
    ring
  have hDPt (x y : ℝ) (hy : h ≤ |y|) : ‖deriv F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ K/y^2 := by
    let z := (x:ℂ)+(y:ℂ)*Complex.I
    have hZ : z.im=y := by simp [z,Complex.mul_im]
    have hY : 0 < |y| := hh.trans_le hy
    have hY' : 4*h₀ ≤ |z.im| := by rw [hZ]; unfold h₀; linarith only [hy]
    have h := hDeri z hY'
    rw [hZ] at h
    refine h.trans ?_
    calc
      _ = (8*C/Real.sqrt |y|)/y^2 := by unfold C; rw [sq_abs]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hh) (Real.sqrt_le_sqrt hy))
        (sq_nonneg y)
  have hS : MeasurableSet S := (isClosed_le continuous_const (continuous_abs.comp continuous_snd)).measurableSet
  have hWI := hW₂.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hFlat (y : ℝ) (hy : |y| < R) : deriv χ y=0 :=
    (eventuallyEq_one_scaledShiftCutoff hR hy).deriv_eq.trans (deriv_const _ _)
  have hI := integrableOn_helfferDbarTwice_mul_deletionCovariance i hW hWI hf
    ((contDiff_scaledShiftCutoff R).of_le (by simp)) hfSupp (hasCompactSupport_scaledShiftCutoff hR)
    hR hFlat hS (fun p hp => abs_pos.mp (hh.trans_le hp))
  have hF := differentiableOn_deformedShiftComplexDeletionCovariance_of_integrable_weight i hW hWI
  have hFI : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfSupp
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hDfI : Integrable (deriv f) := hf₁.continuous_deriv_one.integrable_of_hasCompactSupport hfSupp.deriv
  have hMain := hHigh hf hFI hDfI hab hh hhR hB hC hK ha hb hSupp hLf hLd hF hPt hDPt hI
  refine hMain.trans ?_
  have hLog : 0 ≤ Real.log (2*R/h) := Real.log_nonneg
    ((le_div_iff₀ hh).mpr (by linarith only [hhR,hR]))
  have hRpow : R^(-(1/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR₁ (by norm_num)
  calc
    _ ≤ 2*B*K*Real.log (2*R/h)+D*B*C*1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hRpow (by positivity))
    _ = (16/Real.sqrt h*Real.log (2*R/h)+D)*(B*C) := by unfold K; ring
    _ ≤ ((16/Real.sqrt h+D)*(1+Real.log (2*R/h)))*(B*C) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith only [mul_nonneg hD.le hLog,show 0 ≤ 16/Real.sqrt h by positivity]
    _ = _ := by unfold C; ring

end LevyProbe
