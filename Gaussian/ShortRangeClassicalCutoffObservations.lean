module

public import Gaussian.ShortRangeCenterObservations

/-! Time-zero observations of the true classical center and relative grid. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped NNReal Interval

namespace LevyProbe

/-- A compact initial-data classical path and its closed-time relative center velocity
supply the original time-zero observations. The primitive agrees on the source good
event with the difference of the canonical rank curves. The reference path is
always the full classical grid translated by the chosen anchor. -/
theorem exists_shortRange_classicalCutoffObservations
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {T : ℝ≥0} (Γ : Ω → DysonWindowPath n T) (hΓ : Measurable[ℱ 0] Γ)
    (origin anchor : Fin n) (velocity : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ))
    (hVelocity : Measurable[ℱ 0] velocity) (good : Set Ω) :
    let hT := NNReal.coe_nonneg T
    let start : Icc (0:ℝ) (T:ℝ) := ⟨0,left_mem_Icc.mpr hT⟩
    let v (s : ℝ) (w : Ω) := velocity w (projIcc (0:ℝ) T hT s)
    (∀ᵐ w ∂P, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ),
      (Γ w t anchor-Γ w t origin)-(Γ w start anchor-Γ w start origin) =
        ∫ s in (0:ℝ)..t.val, v s w) →
    ∃ (center : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ)) (ref : Ω → DysonWindowPath n T),
      Measurable[mΩ] center ∧
      (∀ w, Continuous (fun s => v s w)) ∧
      (∀ w (a b : Icc (0:ℝ) (T:ℝ)), center w b-center w a = ∫ s in a.val..b.val, v s w) ∧
      (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
        restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (dysonWindowCommonRate n (center w)))) ∧
      (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
        restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (ref w))) ∧
      (∀ s : ℝ≥0, Measurable[ℱ s] (v s)) ∧
      (∀ w (t : Icc (0:ℝ) (T:ℝ)) i, ref w t i = Γ w t i-Γ w t anchor) ∧
      (∀ᵐ w ∂P, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ), center w t = Γ w t anchor-Γ w t origin) := by
  intro hT start v hDifference
  let initial (w : Ω) := Γ w start anchor-Γ w start origin
  have hInitial : Measurable[ℱ 0] initial := by
    have hC (i : Fin n) := (measurable_pi_apply i).comp ((ContinuousMap.measurable_eval start).comp hΓ)
    exact (hC anchor).sub (hC origin)
  let center (w : Ω) := ContinuousMap.const (Icc (0:ℝ) (T:ℝ)) (initial w)+
    dysonWindowScalarPrimitive hT (velocity w)
  let ref (w : Ω) := Γ w-dysonWindowCommonRate n (dysonWindowCoordinate anchor (Γ w))
  have hCommon : Continuous (dysonWindowCommonRate (T:=(T:ℝ)) n) :=
    (dysonWindowPack n T).continuous.comp (continuous_pi fun _ => continuous_id)
  have hRef : Measurable[ℱ 0] ref :=
    hΓ.sub (hCommon.measurable.comp ((dysonWindowCoordinate anchor).continuous.measurable.comp hΓ))
  have hRefPrefix (s : ℝ≥0) (hs : s ≤ T) : Measurable[ℱ s] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (ref w)) :=
    ((measurable_restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs)).comp hRef).mono (ℱ.mono (zero_le (a:=s))) le_rfl
  obtain ⟨hC,hV,hVC,hCP,hFTC⟩ :=
    shortRange_centerObservations_of_initial_rate initial velocity hInitial hVelocity n
  refine ⟨center,ref,hC,hVC,hFTC,hCP,hRefPrefix,hV,fun _ _ _ => rfl,?_⟩
  filter_upwards [hDifference] with w hw hgood t
  have hZero : center w start = initial w := by
    simp [center,dysonWindowScalarPrimitive_eval,start]
  have hInt := hFTC w start t
  have hTrue := hw hgood t
  change center w t-center w start = ∫ s in (0:ℝ)..t.val, v s w at hInt
  rw [hZero] at hInt
  linarith only [hInt,hTrue]

end LevyProbe
