module

public import Gaussian.LSYShiftFourierTransfer
public import Gaussian.GOEFourierInverseHeatRates

/-! The two independent shifts have a common quantitative factorial comparison. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal

namespace LevyProbe

/-- The small-frequency comparison with translated GOE and its Gaussian
shift gives the local translation bound needed for both original
expectations. The raw amplitude may have unrestricted Fourier support. -/
theorem exists_eventually_lsy_shiftFourier_twoExpectations
    {k : ℕ} {δ ρ η εfreq : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hρ : 0 < ρ)
    (hRate : ρ+η ≤ 1/4)
    {Q : (Fin (k+1) → ℝ) → ℂ} (hQ : ContDiff ℝ ∞ Q) (hQC : HasCompactSupport Q)
    (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ContDiff ℝ ∞ (fun ξ => (χ ξ:ℂ)))
    (hχC : HasCompactSupport (fun ξ => (χ ξ:ℂ))) (hRange : ∀ ξ, χ ξ ∈ Icc (0:ℝ) 1)
    {σ : ℝ} (hCut : ∀ ξ, |ξ| ≤ σ → χ ξ = 1)
    {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hκCut : ∀ ξ, χ ξ = 0 ∨ κ ξ = 1)
    {S V : ℝ} (hS : 0 ≤ S) (hV : 0 ≤ V)
    (hBand : tsupport κ ⊆ Icc (-S) S) (hEta : 2*Real.pi^2*V*S^2 < η)
    {Cmass Cspec Cx Cz Px Pz B D : ℝ}
    (hMass : 0 ≤ Cmass) (hSpec : 0 ≤ Cspec) (hCx : 0 ≤ Cx) (hCz : 0 ≤ Cz)
    (hPx : 0 ≤ Px) (hPz : 0 ≤ Pz) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let γ := (k+1:ℕ)*δ
      let R := N^(δ/2)
      let A := N^εfreq
      ∀ {q : ℝ → ℂ}, Integrable q → (∫ ξ, ‖q ξ‖) ≤ Cmass*N^γ →
      (∫ ξ in (Icc (-A) A)ᶜ, ‖q ξ‖) ≤ Cspec*N^(-ρ) →
      let qBand (ξ : ℝ) := q ξ*(χ ξ:ℂ)
      ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (v : ℝ≥0) (b sx sz : ℝ),
      (v:ℝ) ≤ V*Real.log N → |b| ≤ R →
      (∀ ξ, σ < |ξ| → |ξ| ≤ A → ‖charFun μ (2*Real.pi*ξ)‖ ≤ Cx*N^(-(ρ+γ))) →
      (∀ ξ, σ < |ξ| → |ξ| ≤ A → ‖charFun ν (2*Real.pi*ξ)‖ ≤ Cz*N^(-(ρ+γ))) →
      μ.real {y | R < |sx+y|} ≤ Px*N^(-(ρ+γ)) →
      ν.real {y | R < |sz+y|} ≤ Pz*N^(-(ρ+γ)) →
      (∀ t : ℝ, |t| ≤ 5*R →
        ‖(∫ y, shiftFourierEval qBand (t+y) ∂ν) -
          goeUnfoldedFactorialExpectation (goeCentralLabelTuples n k ⌊N^δ⌋₊)
            (goeFourierBandTupleTest Q (fun ξ => (χ ξ:ℂ))) t‖ ≤ B*N^(-(ρ+η))) →
      (∀ᵐ ξ ∂volume, qBand ξ = 0 ∨
        ‖charFun ν (2*Real.pi*ξ)-charFun (gaussianReal b v) (2*Real.pi*ξ)‖ ≤ D*N^(-(ρ+η+γ))) →
      ‖(∫ y, shiftFourierEval q (sx+y) ∂μ)-(∫ y, shiftFourierEval q (sz+y) ∂ν)‖ ≤ C*N^(-ρ) := by
  obtain ⟨Cflat,hFlat,hInverse⟩ :=
    exists_eventually_norm_shiftFourierEval_sub_translate_le_of_goeBandComparison_rates
      hδ hδ' hρ hRate hQ hQC hχ hχC hκ hS hV hBand hEta hMass hB hD
  refine ⟨(Cx+Cz)*Cmass+2*Cspec+2*Cflat+2*Cmass*(Px+Pz),by positivity,?_⟩
  filter_upwards [hInverse,eventually_gt_atTop (0:ℕ)] with n hi hn
  intro N γ R A q hq hNorm hFreqTail qBand μ ν _ _ v b sx sz hv hMean hDampX hDampZ hTailX hTailZ hCompare hChar
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  have hL : 0 ≤ ∫ ξ, ‖q ξ‖ := integral_nonneg fun _ => norm_nonneg _
  have hPoint (ξ : ℝ) : ‖qBand ξ‖ ≤ ‖q ξ‖ := by
    dsimp only [qBand]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hRange ξ).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hRange ξ).2
  have hqBand : Integrable qBand := hq.norm.mono'
    (hq.aestronglyMeasurable.mul hχ.continuous.aestronglyMeasurable) (ae_of_all _ hPoint)
  have hBandNorm : (∫ ξ, ‖qBand ξ‖) ≤ Cmass*N^γ :=
    (integral_mono hqBand.norm hq.norm hPoint).trans hNorm
  have hSupport : ∀ᵐ ξ ∂volume, qBand ξ = 0 ∨ κ ξ = 1 := ae_of_all _ fun ξ =>
    (hκCut ξ).imp (fun hz => by simp [qBand,hz]) id
  have hLocal (x : ℝ) (hx : |x| ≤ R) : ‖shiftFourierEval qBand x-shiftFourierEval qBand 0‖ ≤ Cflat*N^(-ρ) := by
    have hWindow : |(0:ℝ)-b|+R+|x| ≤ 5*R := by
      rw [zero_sub,abs_neg]
      linarith only [hMean,hR,hx]
    simpa only [zero_add] using hi hqBand hBandNorm hSupport ν v b 0 x hv hWindow hCompare hChar
  have hRaw := norm_shiftFourierEval_integrals_sub_le_of_cutoff_and_local hq μ ν χ hχM hRange
    (show 0 ≤ Cx*N^(-(ρ+γ)) by positivity) (show 0 ≤ Cz*N^(-(ρ+γ)) by positivity)
    (show 0 ≤ Cflat*N^(-ρ) by positivity) hCut hDampX hDampZ sx sz hLocal
  let L := ∫ ξ, ‖q ξ‖
  let P := μ.real {y | R < |sx+y|}+ν.real {y | R < |sz+y|}
  have hP : 0 ≤ P := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hPow : N^(-(ρ+γ))*N^γ = N^(-ρ) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hDamping : (Cx*N^(-(ρ+γ))+Cz*N^(-(ρ+γ)))*L ≤ ((Cx+Cz)*Cmass)*N^(-ρ) := by
    calc
      _ ≤ ((Cx+Cz)*N^(-(ρ+γ)))*(Cmass*N^γ) := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_left hNorm (by positivity)
      _ = _ := by calc
        _ = ((Cx+Cz)*Cmass)*(N^(-(ρ+γ))*N^γ) := by ring
        _ = _ := by rw [hPow]
  have hShiftTail : 2*L*P ≤ (2*Cmass*(Px+Pz))*N^(-ρ) := by
    have hProb : P ≤ (Px+Pz)*N^(-(ρ+γ)) :=
      (add_le_add hTailX hTailZ).trans_eq (add_mul _ _ _).symm
    calc
      _ ≤ (2*(Cmass*N^γ))*((Px+Pz)*N^(-(ρ+γ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hNorm (by norm_num)) hProb hP (by positivity)
      _ = _ := by calc
        _ = (2*Cmass*(Px+Pz))*(N^(-(ρ+γ))*N^γ) := by ring
        _ = _ := by rw [hPow]
  calc
    _ ≤ _ := hRaw
    _ ≤ ((Cx+Cz)*Cmass)*N^(-ρ)+2*(Cspec*N^(-ρ))+2*(Cflat*N^(-ρ))+
        (2*Cmass*(Px+Pz))*N^(-ρ) :=
      add_le_add (add_le_add (add_le_add hDamping (mul_le_mul_of_nonneg_left hFreqTail (by norm_num))) le_rfl) hShiftTail
    _ = _ := by ring

end LevyProbe
