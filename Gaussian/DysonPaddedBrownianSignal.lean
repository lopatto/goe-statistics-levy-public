module

public import Gaussian.DysonPaddedWindowClock
public import Gaussian.BrownianDysonWindowSignal
public import Gaussian.BrownianMeasurePreserving

/-! One enlarged Brownian signal supplies both native rank projections. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- The physical clock of a (2N-1)-particle padding of an (N)-particle system. -/
def dysonPaddedClockRatio (n : ℕ) : ℝ≥0 :=
  ⟨(((2*n+1:ℕ):ℝ))/((n+1:ℕ):ℝ),by positivity⟩

/-- Observe the enlarged path at native times and select a fixed rank block. -/
def dysonPaddedWindowObserve {n : ℕ} {T : ℝ≥0} {ι : Type*} [Fintype ι]
    (rank : ι → Fin (2*n+1)) :
    DysonWindowPath (2*n+1) (dysonPaddedClockRatio n*T:ℝ≥0) →L[ℝ]
      C(Icc (0:ℝ) (T:ℝ),ι → ℝ) :=
  shortRangeRankTimeProjection (dysonWindowClockMap (dysonPaddedClockRatio n:ℝ)
    (NNReal.coe_nonneg _)) rank

theorem dysonPaddedWindowObserve_apply {n : ℕ} {T : ℝ≥0} {ι : Type*} [Fintype ι]
    (rank : ι → Fin (2*n+1))
    (Z : DysonWindowPath (2*n+1) (dysonPaddedClockRatio n*T:ℝ≥0))
    (t : Icc (0:ℝ) (T:ℝ)) (i : ι) :
    dysonPaddedWindowObserve rank Z t i =
      Z (dysonWindowClockMap (dysonPaddedClockRatio n:ℝ) (NNReal.coe_nonneg _) t) (rank i) := rfl

/-- A measurable signal on the enlarged normalized clock has a standard
Brownian representation on native time, with exactly the native noise strength.
The same family supplies all the native and ghost projections. -/
theorem exists_dysonPaddedBrownianSignal {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin (2*n+1) → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i, IsBrownianReal (W i) P) (hInd : iIndepFun (fun i p t => W i t p) P)
    (T : ℝ≥0) :
    let U := dysonPaddedClockRatio n*T
    ∃ (V : Fin (2*n+1) → ℝ≥0 → Ω → ℝ) (C : Ω → DysonWindowPath (2*n+1) U),
      (∀ i, IsBrownianReal (V i) P) ∧
      iIndepFun (fun i p t => V i t p) P ∧ Measurable C ∧
      (∀ᵐ p ∂P, ∀ t : Icc (0:ℝ) (U:ℝ),
        C p t = Real.sqrt (2/((2*n+1:ℕ):ℝ)) • (fun i => W i t.val.toNNReal p)) ∧
      ∀ᵐ p ∂P, ∀ (t : Icc (0:ℝ) (T:ℝ)) i,
        dysonPaddedWindowObserve (id : Fin (2*n+1) → Fin (2*n+1)) (C p) t i =
          Real.sqrt (2/((n+1:ℕ):ℝ))*V i t.val.toNNReal p := by
  intro U
  let c := dysonPaddedClockRatio n
  obtain ⟨V,hV,hVInd,hScale⟩ := exists_dysonNativeNormalizedBrownian
    (m:=2*n+1) (N:=((n+1:ℕ):ℝ)) (by omega) (by positivity) hW hInd
  obtain ⟨C,hC,hEq⟩ := exists_brownianDysonWindowSignal hW U (Real.sqrt (2/((2*n+1:ℕ):ℝ)))
  refine ⟨V,C,hV,hVInd,hC,hEq,?_⟩
  filter_upwards [hEq] with p hp
  intro t i
  let u : Icc (0:ℝ) (U:ℝ) := dysonWindowClockMap (c:ℝ) (NNReal.coe_nonneg c) t
  change C p u i = _
  calc
    _ = Real.sqrt (2/((2*n+1:ℕ):ℝ))*W i ((c:ℝ)*t.val).toNNReal p :=
      congrArg (fun v : Fin (2*n+1) → ℝ => v i) (hp u)
    _ = _ := by
      rw [Real.toNNReal_mul (NNReal.coe_nonneg c),Real.toNNReal_coe]
      exact hScale i t.val.toNNReal p

end LevyProbe
