module

public import Gaussian.ShortRangeReciprocalPathDerivative
public import Gaussian.AdditiveDriftWindowPrimitiveDerivative

/-! Removing the additive primitive gives an ordinary forced comparison equation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- Subtract the exact difference of the driving primitives. The resulting difference
satisfies an ordinary differential equation with continuous forcing even if the
primitives have no time derivative at the initial endpoint. -/
theorem AdditiveDriftWindowSolves.shortRangeMasked_shifted_primitive_difference
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (J : Fin n → Finset (Fin n)) (N : ℝ)
    {d e : Fin n → ℝ} {B P Q X Y : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) d (B+P) X)
    (hY : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) e (B+Q) Y)
    (hP : P ⟨0,left_mem_Icc.2 hT⟩ = 0) (hQ : Q ⟨0,left_mem_Icc.2 hT⟩ = 0)
    (hsX : ∀ t, Function.Injective (X t)) (hsY : ∀ t, Function.Injective (Y t)) :
    let R (t : ℝ) := shortRangeMaskedComparisonRate J N
      (extendDysonWindowPath hT X t) (extendDysonWindowPath hT Y t)
    let W (t : ℝ) := extendDysonWindowPath hT P t-extendDysonWindowPath hT Q t
    ShortRangeForcedSolutionOn R (fun t => shortRangeGenerator (R t) (W t))
      (fun t => extendDysonWindowPath hT X t-extendDysonWindowPath hT Y t-W t) (Icc 0 T) := by
  intro R W
  let f := shortRangeMaskedDysonRepulsion J N
  let x := extendDysonWindowPath hT X
  let y := extendDysonWindowPath hT Y
  let H (v : ℝ) := f (x v)-f (y v)
  have hAlong (U : DysonWindowPath n T) (hSimple : ∀ t, Function.Injective (U t)) :
      Continuous (fun v => f (extendDysonWindowPath hT U v)) := by
    have hEq : (fun v => f (extendDysonWindowPath hT U v)) =
        extendDysonWindowPath hT (shortRangeMaskedRepulsionPath J N U) := by
      funext v
      exact (shortRangeMaskedRepulsionPath_eval_of_simple J N hSimple (projIcc 0 T hT v)).symm
    rw [hEq]
    exact continuous_extendDysonWindowPath hT _
  have hx : Continuous (fun v => f (x v)) := hAlong X hsX
  have hy : Continuous (fun v => f (y v)) := hAlong Y hsY
  have hH : Continuous H := hx.sub hy
  have hEq (v : ℝ) (hv : v ∈ Icc 0 T) :
      x v-y v-W v = (d-e)+∫ u in (0:ℝ)..v, H u := by
    let t : Icc (0:ℝ) T := ⟨v,hv⟩
    have h₁ := hX t
    have h₂ := hY t
    change X t = d + ((B t+P t)-(B ⟨0,left_mem_Icc.2 hT⟩+P ⟨0,left_mem_Icc.2 hT⟩)) +
      ∫ u in (0:ℝ)..v, f (x u) at h₁
    change Y t = e + ((B t+Q t)-(B ⟨0,left_mem_Icc.2 hT⟩+Q ⟨0,left_mem_Icc.2 hT⟩)) +
      ∫ u in (0:ℝ)..v, f (y u) at h₂
    rw [hP,add_zero] at h₁
    rw [hQ,add_zero] at h₂
    unfold x y W H
    rw [extendDysonWindowPath_of_mem hT X hv,extendDysonWindowPath_of_mem hT Y hv,
      extendDysonWindowPath_of_mem hT P hv,extendDysonWindowPath_of_mem hT Q hv,h₁,h₂,
      intervalIntegral.integral_sub (hx.intervalIntegrable 0 v) (hy.intervalIntegrable 0 v)]
    abel
  intro v hv
  have hD := (intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable 0 v)
    hH.aestronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt).const_add (d-e)
  have hDeriv := hD.hasDerivWithinAt.congr_of_mem hEq hv
  have hDrift : H v = shortRangeGenerator (R v) (x v-y v) :=
    shortRangeMaskedDysonRepulsion_sub J N (hsX (projIcc 0 T hT v)) (hsY (projIcc 0 T hT v))
  have hGen : shortRangeGenerator (R v) (x v-y v-W v)+shortRangeGenerator (R v) (W v) = H v := by
    rw [hDrift,shortRangeGenerator_sub,sub_add_cancel]
  change HasDerivWithinAt (fun t => x t-y t-W t)
    (shortRangeGenerator (R v) (x v-y v-W v)+shortRangeGenerator (R v) (W v)) (Icc 0 T) v
  rwa [hGen]

end LevyProbe
