module

public import Gaussian.CanonicalMixedBulkWindow
public import Gaussian.SpectralMeasureBulkDensityChart
public import Gaussian.FreeSpectralMeasureDistribution
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The true mixed law has its physical density on every closed inner interval. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology Interval ENNReal

namespace LevyProbe

/-- Exact CDF increments of an atom-free finite measure determine its restriction
to the interval. This retains the boundary points used as matching cell ends. -/
theorem measure_restrict_Icc_eq_withDensity_of_cdf_integrals
    (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν]
    {a b : ℝ} (ρ : ℝ → ℝ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hContinuity : ContinuousOn ρ (Icc a b))
    (hMass : ∀ v ∈ Icc a b, ν.real (Iic v)-ν.real (Iic a) = ∫ x in a..v, ρ x) :
    ν.restrict (Icc a b) = (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict (Icc a b) := by
  let D := volume.withDensity (fun x => ENNReal.ofReal (ρ x))
  let _ : NullSingletonClass D := ⟨fun x => (withDensity_absolutelyContinuous _ _) (measure_singleton x)⟩
  apply Measure.ext_of_Iic
  intro e
  rw [Measure.restrict_apply measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
  by_cases hE : a ≤ e
  · by_cases hB : a ≤ b
    · let v := min b e
      have hv : v ∈ Icc a b := ⟨le_min hB hE,min_le_left _ _⟩
      have hSet : Iic e ∩ Icc a b = Icc a v := by
        ext x
        simp only [mem_inter_iff,mem_Iic,mem_Icc,v,le_min_iff]
        tauto
      rw [hSet]
      have hI : IntegrableOn ρ (Ioc a v) := by
        have hSub : Icc a v ⊆ Icc a b := Icc_subset_Icc_right hv.2
        exact ((hContinuity.mono hSub).intervalIntegrable_of_Icc hv.1).1
      have hν : ν.real (Ioc a v) = ν.real (Iic v)-ν.real (Iic a) := by
        rw [← Iic_sdiff_Iic,measureReal_sdiff (Iic_subset_Iic.mpr hv.1) measurableSet_Iic]
      calc
        ν (Icc a v) = ν (Ioc a v) := (measure_congr (Ioc_ae_eq_Icc (μ:=ν))).symm
        _ = ENNReal.ofReal (ν.real (Ioc a v)) := (ofReal_measureReal (measure_ne_top ν _)).symm
        _ = ENNReal.ofReal (∫ x in a..v,ρ x) := by rw [hν,hMass v hv]
        _ = D (Ioc a v) := by
          rw [show D (Ioc a v) = ∫⁻ x in Ioc a v, ENNReal.ofReal (ρ x) ∂volume from
            withDensity_apply _ measurableSet_Ioc,intervalIntegral.integral_of_le hv.1,
            ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hρ₀)]
        _ = D (Icc a v) := measure_congr (Ioc_ae_eq_Icc (μ:=D))
    · rw [Icc_eq_empty hB,inter_empty,measure_empty,measure_empty]
  · have hSet : Iic e ∩ Icc a b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hy,_⟩
      exact hE (hy.trans hx)
    rw [hSet,measure_empty,measure_empty]

/-- At positive time, the physical boundary density is the actual spectral law
on a closed interior interval. The density inherits its two-sided modulus and
can be used in the exact matched-cell decomposition. -/
theorem canonicalMixedBulkWindow_local_density_measure
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {E R T t₀ c D b V P ρ₀ : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hBulk : CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀)
    {t a u : ℝ} (ht : t ∈ Ioc (0:ℝ) T) (ha : a ∈ Ioo (E-2*R) (E+2*R))
    (hu : u ∈ Ioo (E-2*R) (E+2*R)) :
    let ν := freeSpectralMeasureLaw μ t
    ∃ ρ : ℝ → ℝ, Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ContinuousOn ρ (Icc a u) ∧
      (∀ x ∈ Icc a u, ρ x = (freeSpectralMeasureStieltjes μ t (x:ℂ)).im/Real.pi ∧ c ≤ ρ x ∧ ρ x ≤ D) ∧
      (∀ x ∈ Icc a u, ∀ y ∈ Icc a u, |ρ x-ρ y| ≤ (P/t₀)/(b*Real.pi)*|x-y|) ∧
      (∀ x : ℝ, ν {x} = 0) ∧ ν.restrict (Icc a u) =
        (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict (Icc a u) := by
  classical
  intro ν
  let J := Ioo (E-2*R) (E+2*R)
  let m (e : ℝ) := freeSpectralMeasureStieltjes μ t (e:ℂ)
  let ρ (e : ℝ) := (m e).im/Real.pi
  let ext : ℝ → ℝ := J.piecewise ρ (fun _ => 0)
  have hC : ContinuousOn m J := hBulk.continuousBranch.comp' (continuous_const.prodMk continuous_id).continuousOn
    (fun e he => ⟨ht,he⟩)
  have hPhys (e : ℝ) (he : e ∈ J) := hBulk.physical t ht e he
  have hSub : Icc a u ⊆ J := Icc_subset_Ioo ha.1 hu.2
  have hFix (e : ℝ) (he : e ∈ J) :
      0 < (m e).im ∧ m e = spectralMeasureStieltjes μ ((e:ℂ)+(t:ℂ)*m e) := by
    have h := hPhys e he
    exact ⟨(div_pos_iff_of_pos_right Real.pi_pos).mp (hc.trans_le h.1),h.2.2.1.symm⟩
  obtain ⟨_,hρC,hMass,hLip⟩ := spectralMeasure_bulkDensityChart_of_physical_bounds μ ht.1 hb
    hC hFix (fun e he => hBulk.stable t ht e he)
  have hExt : Measurable ext := hρC.measurable_piecewise continuous_zero.continuousOn measurableSet_Ioo
  have hAt (e : ℝ) (he : e ∈ J) : ext e = ρ e := Set.piecewise_eq_of_mem J ρ _ he
  have hPos : ∀ e, 0 ≤ ext e := by
    intro e
    by_cases he : e ∈ J
    · rw [hAt e he]
      exact hc.le.trans (hPhys e he).1
    · rw [show ext e = 0 from Set.piecewise_eq_of_notMem J ρ _ he]
  have hExtC : ContinuousOn ext (Icc a u) := (hρC.mono hSub).congr (fun e he => hAt e (hSub he))
  let _ : NullSingletonClass ν := nullSingletonClass_of_freeSpectralMeasureStieltjes_eq μ ν ht.1
    (fun _ hz => (freeSpectralMeasureLaw_stieltjes μ ht.1.le hz).symm)
  refine ⟨ext,hExt,hPos,hExtC,?_,?_,fun e => measure_singleton e,
    measure_restrict_Icc_eq_withDensity_of_cdf_integrals ν ext hPos hExtC ?_⟩
  · intro e he
    rw [hAt e (hSub he)]
    exact ⟨rfl,(hPhys e (hSub he)).1,(hPhys e (hSub he)).2.1⟩
  · intro x hx y hy
    rw [hAt x (hSub hx),hAt y (hSub hy)]
    exact hLip y (hSub hy) x (hSub hx)
  · intro v hv
    have hA : a ∈ J := ha
    have hV : v ∈ J := hSub hv
    rw [(hPhys v hV).2.2.2,(hPhys a hA).2.2.2,hMass a hA v hV]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hv.1]
    intro x hx
    exact (hAt x (hSub (Icc_subset_Icc_right hv.2 hx))).symm

end LevyProbe
