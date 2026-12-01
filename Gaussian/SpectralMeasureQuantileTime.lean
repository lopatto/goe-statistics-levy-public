module

public import Gaussian.SpectralMeasureFreeCDFTime
public import Gaussian.ParametricQuantileContinuity

/-! The real velocity of a fixed full cumulative rank under free diffusion. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- At a positive-time interior rank, constant full left mass gives the
negative real Stieltjes velocity in the manuscript's resolvent convention. -/
theorem hasDerivWithinAt_spectralMeasureFreeCDFAt_quantile_time
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s : Set ℝ} {a lo hi : ℝ} (ha : a ∈ s) (hTimes : ∀ b ∈ s, 0 < b)
    {E : ℝ → ℝ} {m : ℝ → ℝ → ℂ}
    (hWindow : ∀ b ∈ s, E b ∈ Ioo lo hi)
    (hC : ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) (s ×ˢ Ioo lo hi))
    (hM : ∀ b ∈ s, ∀ e ∈ Ioo lo hi, 0 < (m b e).im ∧
      m b e = spectralMeasureStieltjes μ ((e : ℂ)+(b : ℂ)*m b e))
    (hRank : ∀ b ∈ s, spectralMeasureFreeCDFAt μ b (E b : ℂ) (m b (E b)) =
      spectralMeasureFreeCDFAt μ a (E a : ℂ) (m a (E a))) :
    HasDerivWithinAt E (-(m a (E a)).re) s a := by
  let F := fun (b e : ℝ) => spectralMeasureFreeCDFAt μ b (e : ℂ) (m b e)
  let d := fun (b e : ℝ) => (m b e).im/Real.pi
  have haE := hWindow a ha
  have hPos (b e : ℝ) (hb : b ∈ s) (he : e ∈ Ioo lo hi) : 0 < ((e : ℂ)+(b : ℂ)*m b e).im := by
    rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
    exact mul_pos (hTimes b hb) (hM b hb e he).1
  have hCL (b : ℝ) (hb : b ∈ s) (e : ℝ) (he : e ∈ Ioo lo hi) :
      ContinuousWithinAt (m b) (Ioo lo hi) e := by
    have hPair : ContinuousWithinAt (fun x : ℝ => (b,x)) (Ioo lo hi) e :=
      continuousWithinAt_const.prodMk continuousWithinAt_id
    exact (hC (b,e) ⟨hb,he⟩).comp hPair (fun _ hx => ⟨hb,hx⟩)
  have hCA (e : ℝ) (he : e ∈ Ioo lo hi) : ContinuousWithinAt (fun b => m b e) s a := by
    have hPair : Tendsto (fun b : ℝ => (b,e)) (𝓝[s] a) (𝓝 (a,e)) :=
      continuousWithinAt_id.prodMk continuousWithinAt_const
    have hMaps : ∀ᶠ b in 𝓝[s] a, (b,e) ∈ s ×ˢ Ioo lo hi :=
      Filter.mem_of_superset self_mem_nhdsWithin (fun b hb => ⟨hb,he⟩)
    exact (hC (a,e) ⟨ha,he⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hPair,hMaps⟩)
  have hSpatial (b : ℝ) (hb : b ∈ s) (e : ℝ) (he : e ∈ Ioo lo hi) :
      HasDerivAt (F b) (d b e) e :=
    hasDerivAt_spectralMeasureFreeCDFAt_real μ he (isOpen_Ioo.mem_nhds he)
      (hTimes b hb) (hCL b hb e he) (hPos b e hb he) (fun x hx => (hM b hb x hx).2)
  have hParam (e : ℝ) (he : e ∈ Ioo lo hi) : HasDerivWithinAt (fun b => F b e)
      ((m a e).re*(m a e).im/Real.pi) s a := by
    have hE : HasDerivWithinAt (fun _ : ℝ => e) 0 s a := hasDerivWithinAt_const _ _ _
    simpa only [F,zero_add] using hasDerivWithinAt_spectralMeasureFreeCDFAt_time_real μ ha
      (hTimes a ha) hE (hCA e he) (hPos a e ha he) (fun b hb => (hM b hb e he).2)
  have hStrict (b : ℝ) (hb : b ∈ s) : StrictMonoOn (F b) (Ioo lo hi) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo lo hi)
      (fun e he => (hSpatial b hb e he).continuousAt.continuousWithinAt)
    rw [isOpen_Ioo.interior_eq]
    intro e he
    rw [(hSpatial b hb e he).deriv]
    exact div_pos (hM b hb e he).1 Real.pi_pos
  have hE := continuousWithinAt_of_parametric_constant_level ha hWindow hStrict
    (fun e he => (hParam e he).continuousWithinAt) hRank
  have hDC : ContinuousWithinAt (fun p : ℝ × ℝ => d p.1 p.2) (s ×ˢ Ioo lo hi) (a,E a) :=
    (Complex.continuous_im.continuousAt.comp_continuousWithinAt (hC (a,E a) ⟨ha,haE⟩)).div_const _
  have hy : 0 < (m a (E a)).im := (hM a ha (E a) haE).1
  have hDer := hasDerivWithinAt_of_parametric_constant_level haE hE hRank
    (hParam _ haE) hSpatial hDC (div_ne_zero hy.ne' Real.pi_pos.ne')
  convert hDer using 1
  unfold d
  field_simp [hy.ne',Real.pi_pos.ne']

end LevyProbe
