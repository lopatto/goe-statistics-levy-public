module

public import Gaussian.GOEFourierBandComparison
import Mathlib.Analysis.Calculus.MeanValue

/-! A compact frequency cutoff preserves the global Lipschitz estimate needed in (7.31).
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff FourierTransform NNReal SchwartzMap

namespace LevyProbe

/-- In the relative coordinates, the frequency cutoff is convolution in
the first coordinate by a single integrable kernel. This gives a
Lipschitz constant uniform in both the offsets and the ranks. -/
theorem exists_lipschitzWith_goeFourierBandTupleTest {k : ℕ}
    {Q : (Fin (k+1) → ℝ) → ℂ} (hQ : ContDiff ℝ ∞ Q) (hQcompact : HasCompactSupport Q)
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχcompact : HasCompactSupport χ) :
    ∃ C : ℝ≥0, LipschitzWith C (goeFourierBandTupleTest Q χ) := by
  let L := factorialRelativeCoordinates k
  let P := Q ∘ L.symm
  have hP : ContDiff ℝ ∞ P := hQ.comp L.symm.contDiff
  have hCompact : HasCompactSupport P := hQcompact.comp_homeomorph L.symm.toHomeomorph
  let K₀ := hχcompact.toSchwartzMap hχ
  let K : 𝓢(ℝ,ℂ) := 𝓕⁻ K₀
  have hRecover : 𝓕 (K:ℝ→ℂ) = χ := by
    have h := congrArg (fun T : 𝓢(ℝ,ℂ) => (T:ℝ→ℂ))
      (FourierTransform.fourier_fourierInv_eq (F:=𝓢(ℝ,ℂ)) K₀)
    rwa [SchwartzMap.fourier_coe] at h
  obtain ⟨C,hC,hInt,hWeight,hEnvelope⟩ := exists_integrable_shiftPartialFourierTest_envelope hP hCompact
  have hConv (p : ℝ × (Fin k → ℝ)) :
      shiftFourierBandEval P χ p.1 p.2 = ∫ y, K y * P (p.1-y,p.2) := by
    let q (ξ : ℝ) := shiftPartialFourierTest P ξ p.2
    have hq : Integrable q := hInt.mono'
      ((continuous_shiftPartialFourierTest hP.continuous hCompact).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun ξ => hEnvelope ξ p.2)
    have h := shiftFourierEval_convolution hq K.integrable p.1
    rw [hRecover] at h
    simp_rw [q,shiftFourierEval_shiftPartialFourierTest hP hCompact] at h
    exact h.symm
  have hDf := hP.continuous_fderiv (by simp)
  have hSupp : HasCompactSupport (fderiv ℝ P) :=
    hCompact.of_isClosed_subset isClosed_closure (tsupport_fderiv_subset ℝ)
  obtain ⟨A,hA⟩ := hSupp.exists_bound_of_continuous hDf
  let A₀ : ℝ≥0 := ⟨A, (norm_nonneg _).trans (hA 0)⟩
  have hLip : LipschitzWith A₀ P := lipschitzWith_of_nnNorm_fderiv_le
    (hP.differentiable (by norm_num)) (fun p => NNReal.coe_le_coe.mp (hA p))
  obtain ⟨B,hB⟩ := hCompact.exists_bound_of_continuous hP.continuous
  have hIntegrable (p : ℝ × (Fin k → ℝ)) : Integrable (fun y => K y*P (p.1-y,p.2)) := by
    have hCont : Continuous (fun y : ℝ => K y*P (p.1-y,p.2)) :=
      K.continuous.mul (hP.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_const))
    exact (K.integrable.norm.mul_const B).mono' hCont.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  let D := ∫ y, ‖K y‖
  have hD : 0 ≤ D := integral_nonneg fun _ => norm_nonneg _
  let D₀ : ℝ≥0 := ⟨(A₀:ℝ)*D,mul_nonneg A₀.coe_nonneg hD⟩
  have hLipBand : LipschitzWith D₀ (fun p : ℝ × (Fin k → ℝ) => shiftFourierBandEval P χ p.1 p.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm,dist_eq_norm,hConv p,hConv q,← integral_sub (hIntegrable p) (hIntegrable q)]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ y, ‖K y‖*((A₀:ℝ)*‖p-q‖) := integral_mono
        ((hIntegrable p).sub (hIntegrable q)).norm (K.integrable.norm.mul_const _) (fun y => by
          change ‖K y*P (p.1-y,p.2)-K y*P (q.1-y,q.2)‖ ≤ _
          rw [← mul_sub,norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have h := hLip.dist_le_mul (p.1-y,p.2) (q.1-y,q.2)
          have he : (p.1-y,p.2)-(q.1-y,q.2) = p-q := by
            apply Prod.ext
            · change p.1-y-(q.1-y)=p.1-q.1
              ring
            · rfl
          simpa only [dist_eq_norm,he] using h)
      _ = (D₀:ℝ)*‖p-q‖ := by
        rw [integral_mul_const]
        change D*((A₀:ℝ)*‖p-q‖) = ((A₀:ℝ)*D)*‖p-q‖
        ring
  exact ⟨D₀*‖L.toContinuousLinearMap‖₊,hLipBand.comp L.toContinuousLinearMap.lipschitzWith⟩

end LevyProbe
