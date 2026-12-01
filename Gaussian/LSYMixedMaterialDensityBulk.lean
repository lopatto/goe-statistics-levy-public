module

public import Gaussian.SpectralMeasureMaterialDensity
public import Gaussian.SpectralMeasureBulkDensityChart
public import Gaussian.SpectralMeasureBulkCDFTimeModulus

/-! Spatial and material density errors in the true mixed comparison frame. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The actual mixed bulk density differs from its matched initial center
density by one spatial error and one material time error, with both
constants coming from the original initial squared pole estimate. -/
theorem mixed_density_at_physical_energy_sub_initial_center_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {T lo hi P t₀ b D ρ₀ : ℝ}
    (hT : 0 ≤ T) (ht₀ : 0 < t₀) (hP : 0 ≤ P) (hb : 0 < b)
    {γ : ℝ → ℝ} {m : ℝ → ℝ → ℂ}
    (hγ : ContinuousOn γ (Icc 0 T))
    (hWindow : ∀ t ∈ Ioc 0 T, γ t ∈ Ioo lo hi)
    (hC : ContinuousOn (fun q : ℝ×ℝ => m q.1 q.2) (Ioc 0 T ×ˢ Ioo lo hi))
    (hM : ∀ t ∈ Ioc 0 T, ∀ e ∈ Ioo lo hi, 0 < (m t e).im ∧ (m t e).im/Real.pi ≤ D ∧
      m t e = spectralMeasureStieltjes μ ((e:ℂ)+(t:ℂ)*m t e))
    (hRank : ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioc 0 T,
      spectralMeasureFreeCDFAt μ t (γ t:ℂ) (m t (γ t)) =
      spectralMeasureFreeCDFAt μ s (γ s:ℂ) (m s (γ s)))
    (hInitial : Tendsto (fun t => (m t (γ t)).im/Real.pi) (𝓝[Ioc 0 T] 0) (𝓝 ρ₀))
    (hStable : ∀ t ∈ Ioc 0 T, ∀ e ∈ Ioo lo hi,
      let w := (e:ℂ)+(t:ℂ)*m t e
      let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
      ‖K‖ ≤ P/t₀ ∧ b ≤ (1-(t:ℂ)*K).re)
    {t e : ℝ} (ht : t ∈ Ioc 0 T) (he : e ∈ Ioo lo hi) :
    |(m t e).im/Real.pi-(m t (γ t)).im/Real.pi| ≤ ((P/(b*Real.pi))/t₀)*|e-γ t| ∧
    |(m t (γ t)).im/Real.pi-ρ₀| ≤ ((D*P/b)/t₀)*t := by
  let S := Ioc (0 : ℝ) T
  let J := Ioo lo hi
  let d := fun s => if s = 0 then ρ₀ else (m s (γ s)).im/Real.pi
  have hCenter (s : ℝ) (hs : s ∈ S) : d s = (m s (γ s)).im/Real.pi := ite_eq_right hs.1.ne'
  have hD₀ : d 0 = ρ₀ := ite_eq_left rfl
  have hD : ContinuousOn d (Icc 0 T) := by
    apply continuousOn_Icc_zero_of_initial_limit hT
    · have hPair : ContinuousOn (fun s : ℝ => (s,γ s)) S :=
        continuous_id.continuousOn.prodMk (hγ.mono Ioc_subset_Icc_self)
      have hComplex : ContinuousOn (fun s => m s (γ s)) S :=
        hC.comp' hPair (fun s hs => ⟨hs,hWindow s hs⟩)
      have hReal : ContinuousOn (fun s => (m s (γ s)).im/Real.pi) S :=
        (Complex.continuous_im.comp_continuousOn hComplex).div_const _
      exact hReal.congr hCenter
    · rw [hD₀]
      apply hInitial.congr'
      exact Filter.mem_of_superset self_mem_nhdsWithin (fun s hs => (hCenter s hs).symm)
  have hTemp := abs_spectralMeasure_quantile_density_sub_initial_le μ (div_nonneg hP ht₀.le) hb
    (fun s hs => hWindow s (Ioo_subset_Ioc_self hs))
    (hC.mono (fun q hq => ⟨Ioo_subset_Ioc_self hq.1,hq.2⟩))
    (fun s hs e he => ⟨(hM s (Ioo_subset_Ioc_self hs) e he).1,
      (hM s (Ioo_subset_Ioc_self hs) e he).2.2⟩)
    (fun s hs t ht => hRank s (Ioo_subset_Ioc_self hs) t (Ioo_subset_Ioc_self ht))
    hD (fun s hs => hCenter s (Ioo_subset_Ioc_self hs))
    (fun s hs => (hCenter s (Ioo_subset_Ioc_self hs)).trans_le
      (hM s (Ioo_subset_Ioc_self hs) _ (hWindow s (Ioo_subset_Ioc_self hs))).2.1)
    (fun s hs => hStable s (Ioo_subset_Ioc_self hs) _ (hWindow s (Ioo_subset_Ioc_self hs)))
    (Ioc_subset_Icc_self ht)
  have hm : ContinuousOn (m t) J :=
    hC.comp' (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht,hx⟩)
  have hChart := spectralMeasure_bulkDensityChart_of_physical_bounds μ ht.1 hb hm
    (fun e he => ⟨(hM t ht e he).1,(hM t ht e he).2.2⟩) (hStable t ht)
  refine ⟨(hChart.2.2.2 (γ t) (hWindow t ht) e he).trans_eq (by ring),?_⟩
  rw [hCenter t ht,hD₀] at hTemp
  exact hTemp.trans_eq (by ring)

end LevyProbe
