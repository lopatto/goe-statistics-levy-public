module

public import Gaussian.AffineSpectralContinuity
public import Gaussian.SpectralMeasureRealUniqueness
public import Gaussian.SpectralMeasurePoissonMass
import Mathlib.Topology.Ultrafilter

/-! Limits of physical branches where the internal height stays positive. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- For affine starting measures, every positive-height cluster value
of physical transforms satisfies the limiting scalar equation. -/
theorem mapClusterPt_affineSubordination_fixed {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {base speed : X → ℝ}
    (hBase : Measurable base) (hSpeed : Measurable speed)
    {l : Filter Y} {a t : Y → ℝ} {z m : Y → ℂ}
    {a₀ t₀ : ℝ} {z₀ u : ℂ} (hA : Tendsto a l (𝓝 a₀))
    (hT : Tendsto t l (𝓝 t₀)) (hZ : Tendsto z l (𝓝 z₀))
    (hUc : MapClusterPt u l m) (hHeight : 0 < (z₀+(t₀ : ℂ)*u).im)
    (hFixed : ∀ᶠ y in l, spectralMeasureStieltjes
      (μ.map (affineSpectralPosition base speed (a y))) (z y+(t y : ℂ)*m y) = m y) :
    spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed a₀))
      (z₀+(t₀ : ℂ)*u) = u := by
  rcases mapClusterPt_iff_ultrafilter.mp hUc with ⟨F,hF,hU⟩
  have hTc : Tendsto (fun y => (t y : ℂ)) (↑F : Filter Y) (𝓝 (t₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hT.mono_left hF)
  have hW : Tendsto (fun y => z y+(t y : ℂ)*m y) (↑F : Filter Y) (𝓝 (z₀+(t₀ : ℂ)*u)) := by
    exact ((hZ.mono_left hF).add (hTc.mul hU)).congr' (Eventually.of_forall fun _ => rfl)
  have hPair := (hA.mono_left hF).prodMk_nhds hW
  have hS := (continuousAt_spectralMeasureStieltjes_map_affine μ hBase hSpeed a₀ hHeight).tendsto
    |>.comp hPair
  exact tendsto_nhds_unique (hS.congr' (hFixed.filter_mono hF)) hU

/-- Uniformly positive imaginary parts select the same physical branch
through a boundary limit, including with varying affine label and time. -/
theorem tendsto_affineSubordination_of_positive_im {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {base speed : X → ℝ}
    (hBase : Measurable base) (hSpeed : Measurable speed)
    {l : Filter Y} {a t : Y → ℝ} {z m : Y → ℂ}
    {a₀ t₀ c : ℝ} {z₀ m₀ : ℂ} (ht₀ : 0 < t₀) (hc : 0 < c) (hz₀ : 0 ≤ z₀.im)
    (hA : Tendsto a l (𝓝 a₀)) (hT : Tendsto t l (𝓝 t₀)) (hZ : Tendsto z l (𝓝 z₀))
    (hAbove : ∀ᶠ y in l, 0 ≤ (z y).im ∧ c ≤ (m y).im)
    (hFixed : ∀ᶠ y in l, spectralMeasureStieltjes
      (μ.map (affineSpectralPosition base speed (a y))) (z y+(t y : ℂ)*m y) = m y)
    (hm₀ : 0 < m₀.im)
    (hM₀ : spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed a₀))
      (z₀+(t₀ : ℂ)*m₀) = m₀) :
    Tendsto m l (𝓝 m₀) := by
  let R := Real.sqrt (t₀/2)⁻¹
  let K := Metric.closedBall (0 : ℂ) R ∩ {v : ℂ | c ≤ v.im}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hProb (a' : ℝ) : IsProbabilityMeasure (μ.map (affineSpectralPosition base speed a')) :=
    ⟨by rw [Measure.map_apply (measurable_affineSpectralPosition hBase hSpeed a')
      MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hMem : ∀ᶠ y in l, m y ∈ K := by
    filter_upwards [hAbove,hFixed,hT (lt_mem_nhds (half_lt_self ht₀))] with y hy hY hTY
    let _ := hProb (a y)
    have hTP := (half_pos ht₀).trans hTY
    have hN := (sq_norm_subordination_le_inv_time _ hTP hy.1 (hc.trans_le hy.2) hY).trans
      (inv_anti₀ (half_pos ht₀) hTY.le)
    have hSq : ‖m y‖ ≤ R := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      change ‖m y‖^2 ≤ (Real.sqrt (t₀/2)⁻¹)^2
      rwa [Real.sq_sqrt (by positivity)]
    exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hSq, hy.2⟩
  apply hK.tendsto_nhds_of_unique_mapClusterPt hMem
  intro u hu hU
  let _ := hProb a₀
  have hu' : 0 < u.im := hc.trans_le hu.2
  have hHeight : 0 < (z₀+(t₀ : ℂ)*u).im := by
    rw [Complex.add_im,Complex.im_ofReal_mul]
    exact add_pos_of_nonneg_of_pos hz₀ (mul_pos ht₀ hu')
  exact subordination_eq_of_positive_internal_height _ hz₀ ht₀ hu' hm₀
    (mapClusterPt_affineSubordination_fixed μ hBase hSpeed hA hT hZ hU hHeight hFixed) hM₀

end LevyProbe
