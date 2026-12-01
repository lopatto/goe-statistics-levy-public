module

public import Gaussian.ShortRangeShiftedPrefix
public import Gaussian.ShortRangeUncappedAdapted

/-! A collision-free recentred representative preserves every augmented observation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- A shortened path on a deterministic later window can be recentered and made
collision-free everywhere. This modification agrees almost surely with the original
recentered path and preserves every prefix in the same shifted augmented filtration. -/
theorem exists_dysonWindowLater_recentered_distinct
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m)
    {n : ℕ} {q U T : ℝ≥0} (hqU : q+U ≤ T)
    (X : Ω → DysonWindowPath n T) (hX : Measurable[mΩ] X)
    (center : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ))
    (hCenter : Measurable[mΩ] center)
    (hSimple : ∀ᵐ w ∂P, ∀ t, Function.Injective (X w t)) :
    let ℱ : Filtration ℝ≥0 mΩ := dysonAugmentedFiltration P m hm
    let C (w : Ω) := dysonWindowCommonRate n (center w)
    (∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hr) (X w))) →
    (∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hr) (C w))) →
    ∃ Y : Ω → DysonWindowPath n U,
      Measurable[mΩ] Y ∧ (∀ w, Y w ∈ shortRangeDistinctParticlePaths n 0 U) ∧
      (Y =ᵐ[P] fun w => dysonWindowLater hqU (X w-C w)) ∧
      ∀ (r : ℝ≥0) (hr : r ≤ U), Measurable[(ℱ.comp (monotone_id.const_add q)) r] (fun w =>
        restrictDysonWindowPath (NNReal.coe_le_coe.mpr hr) (Y w)) := by
  intro ℱ C hXP hCP
  let Z (w : Ω) := dysonWindowLater hqU (X w-C w)
  have hCommon : Continuous (dysonWindowCommonRate (T:=(T:ℝ)) n) :=
    (dysonWindowPack n T).continuous.comp (continuous_pi fun _ => continuous_id)
  have hCM : Measurable[mΩ] C := hCommon.measurable.comp hCenter
  have hZ : Measurable[mΩ] Z := (continuous_dysonWindowLater hqU).measurable.comp (hX.sub hCM)
  have hD : ∀ᵐ w ∂P, Z w ∈ shortRangeDistinctParticlePaths n 0 U := by
    filter_upwards [hSimple] with w hw
    intro t i j he
    have hb : (q:ℝ)+(U:ℝ) ≤ (T:ℝ) := by exact_mod_cast hqU
    let s : Icc (0:ℝ) (T:ℝ) := ⟨t.val+(q:ℝ),add_nonneg t.property.1 q.coe_nonneg,
      by linarith only [hb,t.property.2]⟩
    apply hw s
    have hE : X w s i-center w s = X w s j-center w s := he
    linarith only [hE]
  obtain ⟨Y,hY,hSY,hEq⟩ := exists_measurable_shortRangeDistinct_path Z hZ hD
  refine ⟨Y,hY,hSY,hEq,?_⟩
  intro r hr
  let restrict := restrictDysonWindowPath (n:=n) (NNReal.coe_le_coe.mpr hr)
  have hYM : Measurable[mΩ] (fun w => restrict (Y w)) :=
    (measurable_restrictDysonWindowPath _).comp hY
  have hZP := measurable_dysonWindowLater_prefix hqU (fun w => X w-C w)
    (measurable_dysonWindow_sub_common_prefix X C hXP hCP) r hr
  rw [Filtration.measurable_comp_iff] at hZP ⊢
  change Measurable[dysonAugmentedPast P (m (q+r))] (fun w => restrict (Y w))
  apply measurable_dysonAugmentedPast_congr hYM hZP
  filter_upwards [hEq] with w hw using congrArg restrict hw

end LevyProbe
