module

public import Gaussian.ShortRangeLaterObservation
public import Gaussian.ShortRangeLaterRecentered

/-! The actual restarted, recentered shortened equation and its filtration. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal Interval

namespace LevyProbe

/-- A strictly ordered shortened solution in the original augmented history gives
an everywhere collision-free representative on each later deterministic window.
Its adapted observations, force, and Brownian increments are all in the same shifted history. -/
theorem exists_shortRangeLater_recentered_SDE
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m)
    {n : ℕ} {q U T : ℝ≥0} (hqU : q+U ≤ T) (J : Fin n → Finset (Fin n)) (N : ℝ)
    (X W F : Ω → DysonWindowPath n T) (hX : Measurable X)
    (z : Ω → Fin n → ℝ) (center : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ)) (hCenter : Measurable center)
    (θ : ℝ → Ω → ℝ) (hθ : ∀ w, Continuous (fun t => θ t w))
    (hCenterFTC : ∀ᵐ w ∂P, ∀ a b : Icc (0:ℝ) (T:ℝ), center w b-center w a = ∫ t in a.val..b.val, θ t w)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (σ : ℝ)
    (hW : ∀ᵐ w ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), ∀ i, W w t i = σ*B i t.val.toNNReal w)
    (hBC : ∀ᵐ w ∂P, ∀ i, Continuous (fun t : ℝ≥0 => B i t w))
    (hActual : ∀ᵐ w ∂P, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeMaskedDysonRepulsion J N)
      (z w) (W w+dysonWindowSignalPrimitive (NNReal.coe_nonneg T) (F w)) (X w) ∧
      ∀ t, Function.Injective (X w t)) :
    let ℱ : Filtration ℝ≥0 mΩ := dysonAugmentedFiltration P m hm
    let ℱq := ℱ.comp (monotone_id.const_add q)
    let Bq (i : Fin n) (t : ℝ≥0) (w : Ω) := B i (q+t) w-B i q w
    let Fq (t : ℝ) (w : Ω) := extendDysonWindowPath (NNReal.coe_nonneg T) (F w) (t+(q:ℝ))
    let θq (t : ℝ) (w : Ω) := θ (t+(q:ℝ)) w
    (∀ i, IsFilteredPreBrownianReal ℱ (B i) P) →
    (∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hr) (X w))) →
    (∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hr) (dysonWindowCommonRate n (center w)))) →
    (∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hr) (F w))) →
    (∀ r : ℝ≥0, Measurable[ℱ r] (θ r)) →
    (∀ i, IsFilteredPreBrownianReal ℱq (Bq i) P) ∧
      (∀ᵐ w ∂P, ∀ i, Continuous (fun t : ℝ≥0 => Bq i t w)) ∧
      (∀ r : ℝ≥0, Measurable[ℱq r] (Fq r)) ∧ (∀ r : ℝ≥0, Measurable[ℱq r] (θq r)) ∧
      (∀ w, Continuous (fun t => Fq t w)) ∧ (∀ w, Continuous (fun t => θq t w)) ∧
      ∃ Y : Ω → DysonWindowPath n U,
        Measurable Y ∧ (∀ w, Y w ∈ shortRangeDistinctParticlePaths n 0 U) ∧
        (∀ᵐ w ∂P, Y w = dysonWindowLater hqU (X w-dysonWindowCommonRate n (center w))) ∧
        (∀ (r : ℝ≥0) (hr : r ≤ U), Measurable[ℱq r] (fun w =>
          restrictDysonWindowPath (NNReal.coe_le_coe.mpr hr) (Y w))) ∧
        let x (t : ℝ) (w : Ω) := extendDysonWindowPath (NNReal.coe_nonneg U) (Y w) t
        ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) U, ∀ i,
          x t w i = x 0 w i+σ*(Bq i t.toNNReal w-Bq i 0 w)+
            ∫ u in (0:ℝ)..t, shortRangeAnchoredDrift J N (x u w) (Fq u w) (θq u w) i := by
  intro ℱ ℱq Bq Fq θq hB hXP hCP hFP hθA
  obtain ⟨Y,hY,hYD,hYEq,hYP⟩ := exists_dysonWindowLater_recentered_distinct P m hm hqU
    X hX center hCenter (hActual.mono fun _ h => h.2) hXP hCP
  refine ⟨fun i => (hB i).shift q,?_,?_,?_,?_,?_,Y,hY,hYD,hYEq,hYP,?_⟩
  · filter_upwards [hBC] with w hw i
    exact ((hw i).comp (continuous_const.add continuous_id)).sub continuous_const
  · intro r
    rw [Filtration.measurable_comp_iff]
    simpa only [Fq,NNReal.coe_add,add_comm (q:ℝ)] using
      measurable_extendDysonWindowPath_of_adapted_prefix F hFP (q+r)
  · intro r
    rw [Filtration.measurable_comp_iff]
    simpa only [θq,NNReal.coe_add,add_comm (q:ℝ)] using hθA (q+r)
  · intro w
    exact (continuous_extendDysonWindowPath _ (F w)).comp (continuous_id.add continuous_const)
  · intro w
    exact (hθ w).comp (continuous_id.add continuous_const)
  · intro x
    filter_upwards [hActual,hYEq,hW,hCenterFTC] with w hXw hEq hWw hFTC t ht i
    have h := (hXw.1.shortRange_later_recentered_equation hqU J N (hXw.2) (center w)
      (fun s => θ s w) (hθ w) hFTC (fun i s => B i s w) σ hWw).2 t ht i
    unfold x
    rw [hEq]
    simpa only [Bq,Fq,θq,add_zero,sub_self,sub_zero] using h

end LevyProbe
