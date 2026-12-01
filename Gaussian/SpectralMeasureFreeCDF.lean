module

public import Gaussian.AffineFreeCDFDerivative

/-! The energy derivative of the logarithmic cumulative for a fixed starting law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The cumulative logarithmic potential evaluated at an already selected
physical transform (m). -/
def spectralMeasureFreeCDFAt (μ : Measure ℝ) (t : ℝ) (z m : ℂ) : ℝ :=
  affineFreeCDFAt μ id (fun _ => 0) t 0 z m

theorem affineFreeCDFAt_eq_spectralMeasureFreeCDFAt_map {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    (t a : ℝ) (z m : ℂ) :
    affineFreeCDFAt μ base speed t a z m =
      spectralMeasureFreeCDFAt (μ.map (affineSpectralPosition base speed a)) t z m := by
  unfold spectralMeasureFreeCDFAt affineFreeCDFAt
  rw [integral_map (measurable_affineSpectralPosition hBase hSpeed a).aemeasurable
    (measurable_affineLogArgument measurable_id measurable_const 0 _).aestronglyMeasurable]
  simp only [affineLogArgument,affineSpectralPosition,id_eq,mul_zero,add_zero]

/-- In the real bulk where the physical branch is continuous and has
positive internal height, the logarithmic cumulative has density Im(m)/π. -/
theorem hasDerivAt_spectralMeasureFreeCDFAt_real
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : Set ℝ} {E t : ℝ} {m : ℝ → ℂ}
    (hE : E ∈ s) (hs : s ∈ 𝓝 E) (ht : 0 < t)
    (hM : ContinuousWithinAt m s E) (hHeight : 0 < ((E : ℂ)+(t : ℂ)*m E).im)
    (hFixed : ∀ e ∈ s, m e = spectralMeasureStieltjes μ ((e : ℂ)+(t : ℂ)*m e)) :
    HasDerivAt (fun e : ℝ => spectralMeasureFreeCDFAt μ t (e : ℂ) (m e))
      ((m E).im/Real.pi) E := by
  have hZ : HasDerivWithinAt (fun e : ℝ => (e : ℂ)) (1 : ℂ) s E := by
    have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt E (hasDerivAt_id E)
    simpa only [Function.comp_def,id_eq,Complex.ofRealCLM_apply,Complex.ofReal_one] using
      hd.hasDerivWithinAt (s := s)
  have hId (e : ℝ) : affineSpectralPosition id (fun _ : ℝ => (0 : ℝ)) e = id := by
    funext x
    simp [affineSpectralPosition]
  have hF : ∀ e ∈ s, m e = spectralMeasureStieltjes
      (μ.map (affineSpectralPosition id (fun _ : ℝ => 0) e)) ((e : ℂ)+(t : ℂ)*m e) := by
    intro e he
    simpa only [hId,Measure.map_id] using hFixed e he
  have hD := hasDerivWithinAt_affineFreeCDFAt μ (base := id) (speed := fun _ : ℝ => 0)
    measurable_id measurable_const (D := 0) (ae_of_all _ fun _ => by simp)
    hE hZ hM ht (by rw [Complex.ofReal_im]) hHeight hF
  apply HasDerivWithinAt.hasDerivAt _ hs
  simpa only [spectralMeasureFreeCDFAt,affineFreeCDFAt,affineLogArgument,hId,id_eq,
    Complex.ofReal_zero,zero_mul,integral_zero,sub_zero,one_mul] using hD

end LevyProbe
