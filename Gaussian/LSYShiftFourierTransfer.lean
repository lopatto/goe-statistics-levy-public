module

public import Gaussian.ShiftFourierCutoff
public import Gaussian.ShiftFourierLocalization

/-! A common Fourier amplitude transfers the two independent microscopic shifts. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The error of averaging a locally constant Fourier observable is the
local translation error plus its uniform bound times the shift tail. -/
theorem norm_shiftFourierEval_integral_sub_anchor_le
    {q : ℝ → ℂ} (hq : Integrable q) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : ℝ) {R ε : ℝ} (hε : 0 ≤ ε)
    (hClose : ∀ x : ℝ, |x| ≤ R → ‖shiftFourierEval q x-shiftFourierEval q 0‖ ≤ ε) :
    ‖(∫ y, shiftFourierEval q (s+y) ∂μ)-shiftFourierEval q 0‖ ≤
      ε+2*(∫ ξ, ‖q ξ‖)*μ.real {y | R < |s+y|} := by
  let L := ∫ ξ, ‖q ξ‖
  let f (y : ℝ) := shiftFourierEval q (s+y)
  let a := shiftFourierEval q 0
  let good : Set ℝ := {y | |s+y| ≤ R}
  have hGood : MeasurableSet good :=
    (isClosed_le ((continuous_const.add continuous_id).abs) continuous_const).measurableSet
  have hBad : goodᶜ = {y | R < |s+y|} := by
    ext y
    change (¬ |s+y| ≤ R) ↔ R < |s+y|
    exact not_le
  have hf : Continuous f := (continuous_shiftFourierEval hq).comp (continuous_const.add continuous_id)
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hPoint (y : ℝ) : ‖f y‖ ≤ L := norm_shiftFourierEval_le q (s+y)
  have hFInt : Integrable f μ := (integrable_const L).mono'
    hf.aestronglyMeasurable (ae_of_all _ hPoint)
  have hAbs : Integrable (fun y => ‖f y-a‖) μ := (hFInt.sub (integrable_const a)).norm
  have hBound (y : ℝ) : ‖f y-a‖ ≤ 2*L :=
    (norm_sub_le _ _).trans ((add_le_add (hPoint y) (norm_shiftFourierEval_le q 0)).trans_eq (by ring))
  change ‖(∫ y, f y ∂μ)-a‖ ≤ ε+2*L*μ.real _
  have hConst : (∫ _ : ℝ, a ∂μ) = a := by rw [integral_const,probReal_univ,one_smul]
  rw [← hConst,← integral_sub hFInt (integrable_const a)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_add_compl hGood hAbs,← hBad]
  apply add_le_add
  · calc
      _ ≤ ∫ _ : ℝ in good, ε ∂μ := setIntegral_mono_on hAbs.integrableOn
        (integrable_const ε).integrableOn hGood (fun y hy => hClose (s+y) hy)
      _ = μ.real good*ε := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ε := by
        have h := measureReal_mono (μ:=μ) (subset_univ good)
        rw [probReal_univ] at h
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h hε
  · calc
      _ ≤ ∫ _ : ℝ in goodᶜ, (2*L) ∂μ := setIntegral_mono_on hAbs.integrableOn
        (integrable_const (2*L)).integrableOn hGood.compl (fun y _ => hBound y)
      _ = 2*L*μ.real goodᶜ := by rw [setIntegral_const,smul_eq_mul,mul_comm]

/-- Given damping for each shift and a local translation bound after
the common Fourier cutoff, the full expectations differ by the cutoff,
translation and shift-tail errors. The two shifts need not have the same
distribution or deterministic offset. -/
theorem norm_shiftFourierEval_integrals_sub_le_of_cutoff_and_local
    {q : ℝ → ℂ} (hq : Integrable q) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hRange : ∀ ξ, χ ξ ∈ Icc (0:ℝ) 1)
    {σ A R εx εz ε : ℝ} (hεx : 0 ≤ εx) (hεz : 0 ≤ εz) (hε : 0 ≤ ε)
    (hCut : ∀ ξ, |ξ| ≤ σ → χ ξ = 1)
    (hDampX : ∀ ξ, σ < |ξ| → |ξ| ≤ A → ‖charFun μ (2*Real.pi*ξ)‖ ≤ εx)
    (hDampZ : ∀ ξ, σ < |ξ| → |ξ| ≤ A → ‖charFun ν (2*Real.pi*ξ)‖ ≤ εz)
    (sx sz : ℝ) :
    let qBand (ξ : ℝ) := q ξ*(χ ξ:ℂ)
    let L := ∫ ξ, ‖q ξ‖
    let tail := ∫ ξ in (Icc (-A) A)ᶜ, ‖q ξ‖
    (∀ x : ℝ, |x| ≤ R → ‖shiftFourierEval qBand x-shiftFourierEval qBand 0‖ ≤ ε) →
    ‖(∫ y, shiftFourierEval q (sx+y) ∂μ)-(∫ y, shiftFourierEval q (sz+y) ∂ν)‖ ≤
      (εx+εz)*L+2*tail+2*ε+2*L*(μ.real {y | R < |sx+y|}+ν.real {y | R < |sz+y|}) := by
  intro qBand L tail hLocal
  have hNorm (ξ : ℝ) : ‖(χ ξ:ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hRange ξ).1] using (hRange ξ).2
  have hQBand (ξ : ℝ) : ‖qBand ξ‖ ≤ ‖q ξ‖ := by
    dsimp only [qBand]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hNorm ξ)
  have hBand : Integrable qBand := hq.norm.mono'
    (hq.aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.comp hχ).aestronglyMeasurable)
    (ae_of_all _ hQBand)
  have hBandNorm : (∫ ξ, ‖qBand ξ‖) ≤ L := integral_mono hBand.norm hq.norm hQBand
  let X := ∫ y, shiftFourierEval q (sx+y) ∂μ
  let Xband := ∫ y, shiftFourierEval qBand (sx+y) ∂μ
  let Z := ∫ y, shiftFourierEval q (sz+y) ∂ν
  let Zband := ∫ y, shiftFourierEval qBand (sz+y) ∂ν
  let anchor := shiftFourierEval qBand 0
  have hX : ‖X-Xband‖ ≤ εx*L+tail :=
    norm_shiftFourierEval_cutoff_integral_shift_sub_le hq μ χ hχ hRange hεx hCut hDampX sx
  have hZ : ‖Z-Zband‖ ≤ εz*L+tail :=
    norm_shiftFourierEval_cutoff_integral_shift_sub_le hq ν χ hχ hRange hεz hCut hDampZ sz
  have hXB : ‖Xband-anchor‖ ≤ ε+2*L*μ.real {y | R < |sx+y|} :=
    (norm_shiftFourierEval_integral_sub_anchor_le hBand μ sx hε hLocal).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBandNorm (by norm_num : (0:ℝ) ≤ 2)) ENNReal.toReal_nonneg))
  have hZB : ‖Zband-anchor‖ ≤ ε+2*L*ν.real {y | R < |sz+y|} :=
    (norm_shiftFourierEval_integral_sub_anchor_le hBand ν sz hε hLocal).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBandNorm (by norm_num : (0:ℝ) ≤ 2)) ENNReal.toReal_nonneg))
  change ‖X-Z‖ ≤ _
  have hEq : X-Z = ((X-Xband)+(Xband-anchor))+((anchor-Zband)+(Zband-Z)) := by abel
  rw [hEq]
  calc
    _ ≤ (‖X-Xband‖+‖Xband-anchor‖)+(‖Zband-anchor‖+‖Z-Zband‖) := by
      refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
      exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev anchor Zband,norm_sub_rev Zband Z])
    _ ≤ (εx*L+tail+(ε+2*L*μ.real {y | R < |sx+y|}))+
        (ε+2*L*ν.real {y | R < |sz+y|}+(εz*L+tail)) :=
      add_le_add (add_le_add hX hXB) (add_le_add hZB hZ)
    _ = _ := by ring

end LevyProbe
