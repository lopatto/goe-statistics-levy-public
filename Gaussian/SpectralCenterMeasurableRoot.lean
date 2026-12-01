module

public import Gaussian.MeasurableCompactZero
public import Gaussian.SpectralTransportMeasurability
public import Gaussian.AffineSpectralCDFContinuity

/-! Joint Borel selection of a positive-height physical center and its transform. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace LevyProbe

/-- On any compact search window of positive trial heights, the physical fixed
point and cumulative level are two jointly Borel equations. Their unique joint
root therefore has a Borel version. -/
theorem exists_measurable_spectralCenter_of_compact_root
    {Ω X K : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MetricSpace K] [CompactSpace K] [Nonempty K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    (ν : Measure X) [IsProbabilityMeasure ν] {ψ : Ω × X → ℝ} (hψ : Measurable ψ)
    {t ℓ : Ω → ℝ} (ht : Measurable t) (htPos : ∀ ω, 0 < t ω) (hℓ : Measurable ℓ)
    {E : K → ℝ} {m : K → ℂ} (hE : Continuous E) (hm : Continuous m)
    (hIm : ∀ z, 0 < (m z).im) :
    let μ (ω : Ω) := ν.map (fun x => ψ (ω,x))
    let Fits (ω : Ω) (z : K) :=
      spectralMeasureStieltjes (μ ω) ((E z:ℂ)+(t ω:ℂ)*m z) = m z ∧
      spectralMeasureFreeCDFAt (μ ω) (t ω) (E z:ℂ) (m z) = ℓ ω
    ∃ f : Ω → K, Measurable f ∧ ∀ ω z, Fits ω z → (∀ z', Fits ω z' → z' = z) → f ω = z := by
  intro μ Fits
  let τ (u : Ω × K) := t u.1
  let e (u : Ω × K) : ℂ := (E u.2:ℂ)
  let v (u : Ω × K) := m u.2
  let w (u : Ω × K) := e u+(τ u:ℂ)*v u
  let φ (q : (Ω × K) × X) := ψ (q.1.1,q.2)
  have hφ : Measurable φ := hψ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hτ : Measurable τ := ht.comp measurable_fst
  have he : Measurable e := (Complex.continuous_ofReal.comp hE).measurable.comp measurable_snd
  have hv : Measurable v := hm.measurable.comp measurable_snd
  have hw : Measurable w := he.add ((Complex.continuous_ofReal.measurable.comp hτ).mul hv)
  have hwPos (u : Ω × K) : 0 < (w u).im := by
    simp only [w,e,τ,v,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
      Complex.ofReal_re,zero_mul,add_zero,zero_add]
    exact mul_pos (htPos u.1) (hIm u.2)
  have hψω (ω : Ω) : Measurable (fun x : X => ψ (ω,x)) :=
    hψ.comp (measurable_const.prodMk measurable_id)
  let A (u : Ω × K) := spectralMeasureStieltjes (μ u.1) (w u)
  let G (u : Ω × K) := spectralMeasureFreeCDFAt (μ u.1) (τ u) (e u) (v u)
  have hAeq (u : Ω × K) : A u = ∫ x, spectralCauchyKernel (w u) (φ (u,x)) ∂ν :=
    spectralMeasureStieltjes_map_eq_integral_transport ν (hψω u.1) (hwPos u)
  have hGeq (u : Ω × K) : G u = affineFreeCDFAt ν (fun x => φ (u,x)) (fun _ => 0) (τ u) 0 (e u) (v u) := by
    have h := affineFreeCDFAt_eq_spectralMeasureFreeCDFAt_map ν (speed:=fun _ : X => 0)
      (hψω u.1) measurable_const (τ u) 0 (e u) (v u)
    have hId : affineSpectralPosition (fun x : X => ψ (u.1,x)) (fun _ : X => 0) 0 =
        (fun x => ψ (u.1,x)) := by
      funext x
      simp [affineSpectralPosition]
    rw [hId] at h
    exact h.symm
  have hAM : Measurable A := by
    rw [funext hAeq]
    exact measurable_spectralTransportStieltjes ν hφ hw
  have hGM : Measurable G := by
    rw [funext hGeq]
    exact measurable_spectralTransportFreeCDF ν hφ hτ he hv
  let R (u : Ω × K) := ‖A u-v u‖+|G u-ℓ u.1|
  have hRM : Measurable R :=
    (hAM.sub hv).norm.add ((continuous_id.abs.measurable).comp (hGM.sub (hℓ.comp measurable_fst)))
  have hAC (ω : Ω) : Continuous (fun z : K => A (ω,z)) := by
    let _ : IsProbabilityMeasure (μ ω) := (Measure.isProbabilityMeasure_map_iff (hψω ω).aemeasurable).2 inferInstance
    have hW : Continuous (fun z : K => w (ω,z)) := by
      change Continuous ((fun z => (E z:ℂ))+(fun _ : K => (t ω:ℂ))*m)
      exact (Complex.continuous_ofReal.comp hE).add (continuous_const.mul hm)
    apply continuous_iff_continuousAt.2
    intro z
    have h := (hasDerivAt_spectralMeasureStieltjes (μ ω) (hwPos (ω,z))).continuousAt
    exact ContinuousAt.comp (f:=fun z : K => w (ω,z)) (x:=z) h hW.continuousAt
  have hGC (ω : Ω) : Continuous (fun z : K => G (ω,z)) := by
    rw [show (fun z : K => G (ω,z)) =
      (fun z : K => affineFreeCDFAt ν (fun x => ψ (ω,x)) (fun _ => 0) (t ω) 0 (E z:ℂ) (m z))
      from funext fun z => hGeq (ω,z)]
    exact continuous_affineFreeCDFAt_of_positive_height ν (hψω ω) measurable_const
      continuous_const continuous_const (Complex.continuous_ofReal.comp hE) hm (fun z => hwPos (ω,z))
  have hRC (ω : Ω) : Continuous (fun z : K => R (ω,z)) := by
    change Continuous ((fun z : K => ‖A (ω,z)-m z‖)+(fun z => |G (ω,z)-ℓ ω|))
    have hRight : Continuous (fun z => |G (ω,z)-ℓ ω|) := by
      change Continuous (fun z => |((fun z => G (ω,z))-(fun _ : K => ℓ ω)) z|)
      exact ((hGC ω).sub continuous_const).abs
    exact ((hAC ω).sub hm).norm.add hRight
  have hZero (ω : Ω) (z : K) : R (ω,z) = 0 ↔ Fits ω z := by
    change ‖A (ω,z)-v (ω,z)‖ + |G (ω,z)-ℓ ω| = 0 ↔ _
    rw [add_eq_zero_iff_of_nonneg (norm_nonneg _) (abs_nonneg _), norm_eq_zero, abs_eq_zero,
      sub_eq_zero, sub_eq_zero]
  obtain ⟨f,hf,hfRoot⟩ := exists_measurable_compactZero hRM hRC
  exact ⟨f,hf,fun ω z hz hq => hfRoot ω z ((hZero ω z).2 hz)
    (fun z' hz' => hq z' ((hZero ω z').1 hz'))⟩

end LevyProbe
