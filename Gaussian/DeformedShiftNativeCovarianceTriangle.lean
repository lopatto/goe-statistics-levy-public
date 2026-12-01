module

public import Gaussian.ShiftHelfferCovarianceAreaPartition
public import Gaussian.ShiftHelfferFlatAreaParts
public import Gaussian.ShiftHelfferSignedArea
public import Gaussian.DeformedShiftT2PhaseAreaReflection
public import Gaussian.DeformedShiftHolomorphicLoop
import Mathlib.Tactic.Ring

/-! Exact outer loop decomposition and the seven retained error terms. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Function MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

set_option maxHeartbeats 600000 in
/-- The full centered covariance versus any prescribed reference is
bounded by the physical outer-region errors and the three central
terms. The inner-area comparison remains a single integral error. -/
theorem norm_deformedShift_full_covariance_area_sub_reference_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hfS : HasCompactSupport f)
    {r ε h R : ℝ} (hε : 0 < ε) (hεh : ε ≤ h) (hR : 0 < R) (hh : h < R)
    (hStable : ∀ p ∈ Icc (-r) r ×ˢ {y : ℝ | ε ≤ |y| ∧ |y| ≤ h},
      1-deformedShiftExpectedSchurResponse u t ((p.1:ℂ)+(p.2:ℂ)*Complex.I) ≠ 0)
    (s : ℝ) (J : ℂ) :
    let χ := scaledShiftCutoff R
    let μ := gaussianFrom u t
    let W := shiftSpectralPhase μ f s
    let Z := shiftComplexResolventCovariance μ W
    let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
    let H (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
    let F (p : ℝ × ℝ) := H p*shiftResolventCovariance μ W p.1 p.2
    let X := shiftHighHorizontalIntegrand f χ Z
    let Y (p : ℝ × ℝ) := helfferDbarTwiceVertical f χ p.1 p.2*Z (z p)
    let low := {p : ℝ × ℝ | |p.2| ≤ ε}
    let D := Icc (-r) r ×ˢ {y : ℝ | ε ≤ |y| ∧ |y| ≤ h}
    let high := Icc (-r) r ×ˢ {y : ℝ | h ≤ |y|}
    let exterior := (Iic (-r) ∪ Ici r) ×ˢ {y : ℝ | ε ≤ |y|}
    let retained := {p : ℝ × ℝ | ε ≤ |p.2|}
    let T₁ := deformedShiftT1SolvedResidual u t f s
    let E₂ := deformedShiftT2PhaseRemainder u t f χ s
    let A₂ := deformedShiftT2SolvedFullArea u t f χ s
    ‖(∫ p,F p)-J‖ ≤ ‖∫ p in low,F p‖+‖∫ p in high,X p‖+‖∫ p in exterior,X p‖+‖∫ p in retained,Y p‖+
      ‖∫ p in D,H p*T₁ (z p)‖+‖∫ p in D,H p*E₂ (z p)‖+‖(∫ p in D,H p*A₂ (z p))-J‖ := by
  intro χ μ W Z z H F X Y low D high exterior retained T₁ E₂ A₂
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hχ : ContDiff ℝ 1 χ := (contDiff_scaledShiftCutoff R).of_le (by simp)
  have hχS : HasCompactSupport χ := hasCompactSupport_scaledShiftCutoff hR
  have hEven : ∀ y, χ (-y) = χ y := even_scaledShiftCutoff R
  have hFlat (y : ℝ) (hy : y ∈ Ioo (-R) R) : χ y = 1 :=
    scaledShiftCutoff_eq_one hR (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
  have hW : Measurable W := measurable_shiftSpectralPhase μ hf.continuous.measurable s
  have hW₁ (w : UpperEntries n) : ‖W w‖ ≤ 1 := (norm_shiftSpectralPhase μ f s w).le
  have hPartition := integral_shiftHelffer_covariance_full_area_eq_parts (μ:=μ) (a:=-r) (b:=r)
    hf hχ hfS hχS hR hFlat hEven hε hεh hW zero_le_one hW₁
  change (∫ p,F p) = (∫ p in low,F p)+(∫ p in D,X p)+(∫ p in high,X p)+
    (∫ p in exterior,X p)+(∫ p in retained,Y p) at hPartition
  have hD : IsCompact D := by
    change IsCompact (Icc (-r) r ×ˢ {y : ℝ | ε ≤ |y| ∧ |y| ≤ h})
    rw [← deformedShiftVarianceContourStrip_union_eq_abs_band (-r) r ε h hε.le]
    exact (isCompact_deformedShiftVarianceContourStrip _ _ _ _ true).union
      (isCompact_deformedShiftVarianceContourStrip _ _ _ _ false)
  let S : Set ℂ := {w | w.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t w ≠ 0}
  have hzC : Continuous z := (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hzS (p : ℝ × ℝ) (hp : p ∈ D) : z p ∈ S := by
    have hy := abs_pos.mp (hε.trans_le (show ε ≤ |p.2| from hp.2.1))
    exact ⟨by simpa [z,Complex.mul_im] using hy,hStable p hp⟩
  have hH : Continuous H := continuous_uncurry_helfferDbarTwice hf hχ
  have hInt {G : ℂ → ℂ} (hG : ContinuousOn G S) : IntegrableOn (fun p => H p*G (z p)) D :=
    (hH.continuousOn.mul (hG.comp hzC.continuousOn hzS)).integrableOn_compact hD
  have hT₁ : DifferentiableOn ℂ T₁ S := differentiableOn_deformedShift_T1_solvedResidual u hu ht
    hf.continuous.measurable s
  have hE₂ : DifferentiableOn ℂ E₂ S :=
    differentiableOn_deformedShiftT2PhaseRemainder u hu ht s hf hχ hfS hχS hR hFlat hEven
  have hA₂ : DifferentiableOn ℂ A₂ S :=
    differentiableOn_deformedShiftT2SolvedFullArea u hu ht s hf hχ hfS hχS hR hFlat hEven
  have hI₁ := hInt hT₁.continuousOn
  have hI₂ := hInt hE₂.continuousOn
  have hI₃ := hInt hA₂.continuousOn
  let L := ∫ p in low,F p
  let G := ∫ p in high,X p
  let O := ∫ p in exterior,X p
  let V := ∫ p in retained,Y p
  let C₁ := ∫ p in D,H p*T₁ (z p)
  let C₂ := ∫ p in D,H p*E₂ (z p)
  let C₃ := ∫ p in D,H p*A₂ (z p)
  have hCentral : (∫ p in D,X p) = C₁+C₂+C₃ := by
    rw [integral_shiftHighHorizontal_central_eq_helffer (f:=f) (Z:=Z) hR hh]
    have hPoint (p : ℝ × ℝ) : H p*Z (z p) =
        (H p*T₁ (z p)+H p*E₂ (z p))+H p*A₂ (z p) := by
      unfold T₁ E₂ A₂ Z deformedShiftT1SolvedResidual deformedShiftT2PhaseRemainder W μ
      ring
    change (∫ p in D,H p*Z (z p)) = _
    simp_rw [hPoint]
    have hI₁₂ : IntegrableOn (fun p => H p*T₁ (z p)+H p*E₂ (z p)) D := hI₁.add hI₂
    rw [integral_add hI₁₂ hI₃,integral_add hI₁ hI₂]
  have hSum : (∫ p,F p)-J = L+G+O+V+C₁+C₂+(C₃-J) := by
    rw [hPartition,hCentral]
    change L+(C₁+C₂+C₃)+G+O+V-J = _
    abel
  rw [hSum]
  change ‖L+G+O+V+C₁+C₂+(C₃-J)‖ ≤ ‖L‖+‖G‖+‖O‖+‖V‖+‖C₁‖+‖C₂‖+‖C₃-J‖
  have hShell : ‖L+G+O+V‖ ≤ ‖L‖+‖G‖+‖O‖+‖V‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have h1 : ‖L+G+O+V+C₁‖ ≤ ‖L‖+‖G‖+‖O‖+‖V‖+‖C₁‖ :=
    (norm_add_le _ _).trans (add_le_add hShell le_rfl)
  have h2 : ‖L+G+O+V+C₁+C₂‖ ≤ ‖L‖+‖G‖+‖O‖+‖V‖+‖C₁‖+‖C₂‖ :=
    (norm_add_le _ _).trans (add_le_add h1 le_rfl)
  exact (norm_add_le _ _).trans (add_le_add h2 le_rfl)

end LevyProbe
