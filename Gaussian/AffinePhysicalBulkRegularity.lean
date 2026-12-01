module

public import Gaussian.AffineFreeCenterVelocity
public import Gaussian.SpectralMeasureBulkBoundary

/-! The quantitative real physical branch for affine reference laws. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- A uniform linear mass bound near the internal window gives a jointly
continuous physical branch in the affine parameter and external energy. -/
theorem continuousOn_freeSpectralMeasureStieltjes_map_affine_bulk
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {s J : Set ℝ} {t c r : ℝ} (ht : 0 < t) (hc : 0 < c) (hr : Real.sqrt t < r)
    (hMass : ∀ a ∈ s, ∀ E ∈ J, ∀ e : ℝ, |e-E| ≤ Real.sqrt t →
      ∀ y ∈ Ioo (0 : ℝ) r, c*y ≤
        (μ.map (affineSpectralPosition base speed a)).real (Icc (e-y) (e+y))) :
    let ν := fun a => μ.map (affineSpectralPosition base speed a)
    let m := fun (a E : ℝ) => freeSpectralMeasureStieltjes (ν a) t (E : ℂ)
    ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) (s ×ˢ J) ∧
      (∀ a ∈ s, ∀ E ∈ J, c/2 ≤ (m a E).im ∧
        m a E = spectralMeasureStieltjes (ν a) ((E : ℂ)+(t : ℂ)*m a E)) := by
  intro ν m
  have hProb (a : ℝ) : IsProbabilityMeasure (ν a) :=
    ⟨by rw [Measure.map_apply (measurable_affineSpectralPosition hBase hSpeed a)
      MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hSpec (a : ℝ) (ha : a ∈ s) (E : ℝ) (hE : E ∈ J) :
      c/2 ≤ (m a E).im ∧ m a E = spectralMeasureStieltjes (ν a) ((E : ℂ)+(t : ℂ)*m a E) := by
    let _ := hProb a
    have h := freeSpectralMeasureStieltjes_bulk_boundary (ν a) ht hc hr (hMass a ha E hE)
    exact ⟨h.1,h.2.1.symm⟩
  refine ⟨?_,hSpec⟩
  intro p hp
  let f := 𝓝[s ×ˢ J] p
  have hA : Tendsto Prod.fst f (𝓝 p.1) := continuous_fst.continuousWithinAt
  have hZ : Tendsto (fun q : ℝ × ℝ => (q.2 : ℂ)) f (𝓝 (p.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousWithinAt
  have hFixed : ∀ᶠ q : ℝ × ℝ in f, spectralMeasureStieltjes (ν q.1)
      ((q.2 : ℂ)+(t : ℂ)*m q.1 q.2) = m q.1 q.2 :=
    Filter.mem_of_superset self_mem_nhdsWithin (fun q hq => (hSpec q.1 hq.1 q.2 hq.2).2.symm)
  have hAbove : ∀ᶠ q : ℝ × ℝ in f, 0 ≤ (q.2 : ℂ).im ∧ c/2 ≤ (m q.1 q.2).im :=
    Filter.mem_of_superset self_mem_nhdsWithin (fun q hq => ⟨by rw [Complex.ofReal_im],
      (hSpec q.1 hq.1 q.2 hq.2).1⟩)
  exact tendsto_affineSubordination_of_positive_im μ hBase hSpeed ht (half_pos hc)
    (by rw [Complex.ofReal_im]) hA (t := fun _ : ℝ × ℝ => t) tendsto_const_nhds hZ hAbove hFixed
    ((half_pos hc).trans_le (hSpec p.1 hp.1 p.2 hp.2).1) (hSpec p.1 hp.1 p.2 hp.2).2.symm

/-- A fixed-rank curve of the actual physical affine law obeys the
Poisson center-speed and the real-drift derivative at positive times. -/
theorem hasDerivWithinAt_freeSpectralMeasureStieltjes_affine_center
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD : ∀ᵐ x ∂μ, |speed x| ≤ D)
    {s : Set ℝ} {a lo hi t c r : ℝ} (ha : a ∈ s) (ht : 0 < t) (hc : 0 < c)
    (hr : Real.sqrt t < r)
    (hMass : ∀ b ∈ s, ∀ E ∈ Ioo lo hi, ∀ e : ℝ, |e-E| ≤ Real.sqrt t →
      ∀ y ∈ Ioo (0 : ℝ) r, c*y ≤
        (μ.map (affineSpectralPosition base speed b)).real (Icc (e-y) (e+y)))
    (E : ℝ → ℝ) (hWindow : ∀ b ∈ s, E b ∈ Ioo lo hi) (rank : ℝ)
    (hRank : ∀ b ∈ s, affineFreeCDFAt μ base speed t b (E b : ℂ)
      (freeSpectralMeasureStieltjes (μ.map (affineSpectralPosition base speed b)) t (E b : ℂ)) =
        rank) :
    let m := fun (b e : ℝ) => freeSpectralMeasureStieltjes
      (μ.map (affineSpectralPosition base speed b)) t (e : ℂ)
    let f := affineSpectralKernel base speed a ((E a : ℂ)+(t : ℂ)*m a (E a))
    let v := (∫ x, (speed x:ℂ)*f x ∂μ).im/(m a (E a)).im
    let K := ∫ x, (f x)^2 ∂μ
    let L := ∫ x, (speed x:ℂ)*(f x)^2 ∂μ
    HasDerivWithinAt E v s a ∧ |v| ≤ D ∧
      HasDerivWithinAt (fun b => (m b (E b)).re)
        ((((v:ℂ)*K-L)/(1-(t : ℂ)*K)).re) s a := by
  intro m f v K L
  obtain ⟨hC,hM⟩ := continuousOn_freeSpectralMeasureStieltjes_map_affine_bulk μ
    hBase hSpeed ht hc hr hMass
  exact hasDerivWithinAt_affineFreeCenter_and_drift μ hBase hSpeed hD ha ht hWindow hC
    (fun b hb e he => ⟨(half_pos hc).trans_le (hM b hb e he).1,(hM b hb e he).2⟩)
    (fun b hb => (hRank b hb).trans (hRank a ha).symm)

end LevyProbe
