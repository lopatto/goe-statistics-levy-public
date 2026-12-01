module

public import Gaussian.DeformedShiftVarianceContourAreaReality
public import Gaussian.GOESpectralPhase

/-! The full-area stochastic residual has the exact coefficient of the
characteristic differential equation. Both centerings are finite-size. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The integrated difference between the actual covariance and the
retained deterministic covariance in the centered characteristic loop. -/
def deformedShiftCharacteristicAreaResidual {n : ℕ} (u : UpperEntries n)
    (t : ℝ) (f χ : ℝ → ℝ) (ε s : ℝ) : ℂ :=
  let μ := gaussianFrom u t
  let W := shiftSpectralPhase μ f s
  let ψ := charFun (μ.map (centeredShiftSpectralStatistic μ f))
  let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
  (∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2*shiftResolventCovariance μ W p.1 p.2) -
    (Complex.I*(s:ℂ)/(Real.pi:ℂ))*ψ s*
      deformedShiftVarianceContourAreaPair f f χ S S (deformedShiftVarianceContourActual u t)

theorem deriv_charFun_gaussianFrom_centeredGrowing_add_variance_eq_areaResidual
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    (time density cutoff : ℝ≥0) (r : ℝ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 (deformedShiftGrowingRawHeatProfileTest time density cutoff r R)) (s : ℝ) :
    let μ := gaussianFrom u t
    let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
    let χ := scaledShiftCutoff R
    let ψ := charFun (μ.map (centeredShiftSpectralStatistic μ f))
    let V := deformedShiftVarianceContourVariance u t f χ (-(3*R)) (3*R) ε (2*R)
    deriv ψ s + (V*s) • ψ s =
      (Complex.I/((2*Real.pi:ℝ):ℂ))*deformedShiftCharacteristicAreaResidual u t f χ ε s := by
  intro μ f χ ψ V
  let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
  let A := deformedShiftVarianceContourAreaPair f f χ S S (deformedShiftVarianceContourActual u t)
  let J := ∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2 *
    shiftResolventCovariance μ (shiftSpectralPhase μ f s) p.1 p.2
  let c := Complex.I/((2*Real.pi:ℝ):ℂ)
  let β := ((1/(2*Real.pi^2):ℝ):ℂ)
  have hχ : ContDiff ℝ 1 χ := (contDiff_scaledShiftCutoff R).of_le (by norm_num)
  have hχs : HasCompactSupport χ := hasCompactSupport_scaledShiftCutoff hR
  have hfs : HasCompactSupport f := hχs.mul_right
  have hflat (y : ℝ) (hy : y ∈ Ioo (-R) R) : χ y = 1 :=
    scaledShiftCutoff_eq_one hR (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
  have hEq : deriv ψ s = c*J :=
    deriv_charFun_map_centeredShiftSpectralStatistic_helffer (μ:=μ) hf hχ hfs hχs hR hflat
      (even_scaledShiftCutoff R) s
  have hV := ofReal_deformedShiftVarianceContourVariance_growing_eq_full_area_deriv
    hn u ht time density cutoff r hR hε hf
  change (V:ℂ)=β*deformedShiftVarianceContourAreaPair f f χ S S
    (fun z w => deriv (deformedShiftVarianceContourPrimitive u t z) w) at hV
  rw [← deformedShiftVarianceContourAreaPair_retained_actual_eq_deriv hn u ht f f χ hε] at hV
  change (V:ℂ)=β*A at hV
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hMain : c*(Complex.I*(s:ℂ)/(Real.pi:ℂ)) = -β*(s:ℂ) := by
    unfold c β
    push_cast
    calc
      _ = (Complex.I*Complex.I)*(s:ℂ)/(2*(Real.pi:ℂ)^2) := by
        field_simp [hπ]
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hTerm : c*((Complex.I*(s:ℂ)/(Real.pi:ℂ))*ψ s*A) = -((V*s) • ψ s) := by
    calc
      _ = (c*(Complex.I*(s:ℂ)/(Real.pi:ℂ)))*ψ s*A := by ring
      _ = _ := by rw [hMain,Complex.real_smul,Complex.ofReal_mul,hV]; ring
  rw [hEq]
  change c*J+(V*s) • ψ s =
    c*(J-(Complex.I*(s:ℂ)/(Real.pi:ℂ))*ψ s*A)
  rw [mul_sub,hTerm,sub_neg_eq_add]

theorem norm_deriv_charFun_gaussianFrom_centeredGrowing_add_variance_le_of_areaResidual
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    (time density cutoff : ℝ≥0) (r : ℝ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 (deformedShiftGrowingRawHeatProfileTest time density cutoff r R))
    (s : ℝ) {E : ℝ} :
    let μ := gaussianFrom u t
    let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
    let χ := scaledShiftCutoff R
    let ψ := charFun (μ.map (centeredShiftSpectralStatistic μ f))
    let V := deformedShiftVarianceContourVariance u t f χ (-(3*R)) (3*R) ε (2*R)
    ‖deformedShiftCharacteristicAreaResidual u t f χ ε s‖ ≤ E →
    ‖deriv ψ s+(V*s) • ψ s‖ ≤ E/(2*Real.pi) := by
  intro μ f χ ψ V hErr
  rw [deriv_charFun_gaussianFrom_centeredGrowing_add_variance_eq_areaResidual
    hn u ht time density cutoff r hR hε hf s,norm_mul,norm_div,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  rw [div_eq_mul_inv,one_mul,mul_comm]
  exact div_le_div_of_nonneg_right hErr (by positivity)

end LevyProbe
