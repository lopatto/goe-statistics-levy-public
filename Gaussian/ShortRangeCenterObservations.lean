module

public import Gaussian.DysonWindowCenteredMasked
public import Gaussian.DysonRankMeasurableDriver

/-! A time-zero observed center and velocity give the exact adapted centering path. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal Interval

namespace LevyProbe

/-- The scalar primitive is the one-coordinate version of the same compact
path primitive used for the original force. -/
def dysonWindowScalarPrimitive {T : ℝ} (hT : 0 ≤ T) (v : C(Icc (0:ℝ) T,ℝ)) :
    C(Icc (0:ℝ) T,ℝ) :=
  dysonWindowCoordinate (0:Fin 1) (dysonWindowSignalPrimitive hT (dysonWindowCommonRate 1 v))

theorem continuous_dysonWindowScalarPrimitive {T : ℝ} (hT : 0 ≤ T) :
    Continuous (dysonWindowScalarPrimitive hT) := by
  have hCommon : Continuous (dysonWindowCommonRate (T:=T) 1) :=
    (dysonWindowPack 1 T).continuous.comp (continuous_pi fun _ => continuous_id)
  exact (dysonWindowCoordinate (0:Fin 1)).continuous.comp
    ((lipschitzWith_dysonWindowSignalPrimitive hT).continuous.comp hCommon)

theorem dysonWindowScalarPrimitive_eval {T : ℝ} (hT : 0 ≤ T) (v : C(Icc (0:ℝ) T,ℝ))
    (t : Icc (0:ℝ) T) :
    dysonWindowScalarPrimitive hT v t = ∫ s in (0:ℝ)..t.val, v (projIcc (0:ℝ) T hT s) := by
  let f := extendDysonWindowPath hT (dysonWindowCommonRate 1 v)
  have hInt : IntervalIntegrable f volume 0 t.val :=
    (continuous_extendDysonWindowPath hT _).intervalIntegrable 0 t.val
  exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 1 => ℝ) 0).intervalIntegral_comp_comm hInt).symm

/-- As soon as the initial center and its continuous velocity are known at
time zero, the whole center path and each prefix are observed in the original
filtration. Its coordinate increments are exact velocity integrals. -/
theorem shortRange_centerObservations_of_initial_rate
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} (initial : Ω → ℝ) (rate : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ))
    (hInitial : Measurable[ℱ 0] initial) (hRate : Measurable[ℱ 0] rate) (n : ℕ) :
    let hT := NNReal.coe_nonneg T
    let X (w : Ω) := ContinuousMap.const (Icc (0:ℝ) (T:ℝ)) (initial w)+dysonWindowScalarPrimitive hT (rate w)
    let v (s : ℝ) (w : Ω) := rate w (projIcc (0:ℝ) T hT s)
    Measurable[mΩ] X ∧ (∀ s : ℝ≥0, Measurable[ℱ s] (v s)) ∧
    (∀ w, Continuous (fun s => v s w)) ∧
    (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (dysonWindowCommonRate n (X w)))) ∧
    ∀ w (a b : Icc (0:ℝ) (T:ℝ)), X w b-X w a = ∫ s in a.val..b.val, v s w := by
  intro hT X v
  have hX₀ : Measurable[ℱ 0] X := by
    letI : MeasurableSpace Ω := ℱ 0
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    exact hInitial.add ((ContinuousMap.measurable_eval t).comp ((continuous_dysonWindowScalarPrimitive hT).measurable.comp hRate))
  have hvC (w : Ω) : Continuous (fun s => v s w) := (rate w).continuous.comp continuous_projIcc
  refine ⟨hX₀.mono (ℱ.le 0) le_rfl,?_,hvC,?_,?_⟩
  · intro s
    exact ((ContinuousMap.measurable_eval _).comp hRate).mono (ℱ.mono (zero_le (a:=s))) le_rfl
  · intro s hs
    have hCommon : Continuous (dysonWindowCommonRate (T:=(T:ℝ)) n) :=
      (dysonWindowPack n T).continuous.comp (continuous_pi fun _ => continuous_id)
    exact ((measurable_restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs)).comp
      (hCommon.measurable.comp hX₀)).mono (ℱ.mono (zero_le (a:=s))) le_rfl
  · intro w a b
    simp only [X,ContinuousMap.add_apply,ContinuousMap.const_apply,dysonWindowScalarPrimitive_eval]
    have h := intervalIntegral.integral_add_adjacent_intervals ((hvC w).intervalIntegrable (μ := volume) 0 a.val)
      ((hvC w).intervalIntegrable (μ := volume) a.val b.val)
    change (initial w+(∫ s in (0:ℝ)..b.val, v s w))-(initial w+(∫ s in (0:ℝ)..a.val, v s w)) = _
    linarith only [h]

end LevyProbe
