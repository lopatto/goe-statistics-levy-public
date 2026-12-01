module

public import Gaussian.ShortRangeMaskedLipschitz

/-! Uniform dependence of an inhomogeneous finite flow on its rates and forcing. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace LevyProbe

abbrev ShortRangeWindowRates (n : ℕ) (T : ℝ) :=
  C(Icc (0:ℝ) T, Fin n → Fin n → ℝ)

/-- Evaluate a compact rate path at the clamped real time. -/
def extendShortRangeWindowRates {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (A : ShortRangeWindowRates n T)
    (t : ℝ) : Fin n → Fin n → ℝ :=
  A (projIcc 0 T hT t)

theorem continuous_extendShortRangeWindowRates {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : ShortRangeWindowRates n T) : Continuous (extendShortRangeWindowRates hT A) :=
  A.continuous.comp continuous_projIcc

theorem continuous_shortRangeGenerator {n : ℕ} :
    Continuous (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) =>
      shortRangeGenerator p.1 p.2) := by
  apply continuous_pi
  intro i
  unfold shortRangeGenerator
  refine continuous_finsetSum _ fun j _ => ?_
  have hR := (continuous_apply j).comp ((continuous_apply i).comp
    (continuous_fst : Continuous (Prod.fst : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → _)))
  have hX (j : Fin n) := (continuous_apply j).comp
    (continuous_snd : Continuous (Prod.snd : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → _))
  exact hR.mul ((hX j).sub (hX i))

/-- Apply the time-dependent generator to a continuous trial path. -/
def shortRangeGeneratorPath {n : ℕ} {T : ℝ} (A : ShortRangeWindowRates n T)
    (X : DysonWindowPath n T) : DysonWindowPath n T :=
  ⟨fun t => shortRangeGenerator (A t) (X t),
    continuous_shortRangeGenerator.comp (A.continuous.prodMk X.continuous)⟩

theorem continuous_shortRangeGeneratorPath {n : ℕ} {T : ℝ} :
    Continuous (fun p : ShortRangeWindowRates n T × DysonWindowPath n T =>
      shortRangeGeneratorPath p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let P := (ShortRangeWindowRates n T × DysonWindowPath n T) × Icc (0:ℝ) T
  have ha : Continuous (fun p : P => p.1.1 p.2) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hx : Continuous (fun p : P => p.1.2 p.2) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact continuous_shortRangeGenerator.comp (ha.prodMk hx)

/-- The pointwise forced-flow perturbation estimate controls the entire window. -/
theorem ShortRangeForcedSolutionOn.norm_window_sub_le_of_inputs {n : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {A B : ShortRangeWindowRates n T} {F G X Y : DysonWindowPath n T}
    (hX : ShortRangeForcedSolutionOn (extendShortRangeWindowRates hT A)
      (extendDysonWindowPath hT F) (extendDysonWindowPath hT X) (Icc 0 T))
    (hY : ShortRangeForcedSolutionOn (extendShortRangeWindowRates hT B)
      (extendDysonWindowPath hT G) (extendDysonWindowPath hT Y) (Icc 0 T))
    (hInit : extendDysonWindowPath hT X 0 = extendDysonWindowPath hT Y 0)
    (hSym : ∀ t : Icc (0:ℝ) T, ∀ i j, A t i j = A t j i)
    (hPos : ∀ t : Icc (0:ℝ) T, ∀ i j, 0 ≤ A t i j) :
    ‖X-Y‖ ≤ T*((2*(n:ℝ))*‖A-B‖*‖Y‖+‖F-G‖) := by
  let a := extendShortRangeWindowRates hT A
  let b := extendShortRangeWindowRates hT B
  let f := extendDysonWindowPath hT F
  let g := extendDysonWindowPath hT G
  let y := extendDysonWindowPath hT Y
  let K := (2*(n:ℝ))*‖A-B‖*‖Y‖+‖F-G‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hCont (R : ShortRangeWindowRates n T) (i j : Fin n) :
      ContinuousOn (fun t => extendShortRangeWindowRates hT R t i j) (Icc 0 T) :=
    ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_extendShortRangeWindowRates hT R))).continuousOn
  have hBnd (t : ℝ) (_ : t ∈ Icc 0 T) :
      ‖shortRangeGenerator (fun i j => a t i j-b t i j) (y t)+(f t-g t)‖ ≤ K := by
    let u := projIcc 0 T hT t
    have hRate (i j : Fin n) : ‖a t i j-b t i j‖ ≤ ‖A-B‖ :=
      ((norm_le_pi_norm ((A-B) u i) j).trans (norm_le_pi_norm ((A-B) u) i)).trans
        (ContinuousMap.norm_coe_le_norm (A-B) u)
    have hGen := norm_shortRangeGenerator_le_of_rate_bound (norm_nonneg (A-B)) hRate (y t)
    rw [Fintype.card_fin] at hGen
    have hv : ‖y t‖ ≤ ‖Y‖ := ContinuousMap.norm_coe_le_norm Y u
    exact (norm_add_le ..).trans (add_le_add
      (hGen.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
      (ContinuousMap.norm_coe_le_norm (F-G) u))
  apply (ContinuousMap.norm_le _ (mul_nonneg hT hK)).2
  intro t
  have h := hX.norm_sub_le_of_perturbation hT hY hInit (hCont A) (hCont B)
    (fun u _ => hSym (projIcc 0 T hT u)) (fun u _ => hPos (projIcc 0 T hT u))
    (continuous_extendDysonWindowPath hT F).continuousOn
    (continuous_extendDysonWindowPath hT G).continuousOn hK hBnd t.property
  rw [extendDysonWindowPath_of_mem hT X t.property,extendDysonWindowPath_of_mem hT Y t.property,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right t.property.2 hK)

/-- Uniform limits of compact rates and forces pass to the corresponding trajectories with
the same initial value. The forward rates may depend on the limiting parameter. -/
theorem tendsto_shortRangeForcedWindow_of_inputs {ι : Type*} {l : Filter ι}
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : ι → ShortRangeWindowRates n T} {B : ShortRangeWindowRates n T}
    {F X : ι → DysonWindowPath n T} {G Y : DysonWindowPath n T}
    (hA : Tendsto A l (𝓝 B)) (hF : Tendsto F l (𝓝 G))
    (hY : ShortRangeForcedSolutionOn (extendShortRangeWindowRates hT B)
      (extendDysonWindowPath hT G) (extendDysonWindowPath hT Y) (Icc 0 T))
    (hX : ∀ᶠ b in l, ShortRangeForcedSolutionOn (extendShortRangeWindowRates hT (A b))
      (extendDysonWindowPath hT (F b)) (extendDysonWindowPath hT (X b)) (Icc 0 T) ∧
      extendDysonWindowPath hT (X b) 0 = extendDysonWindowPath hT Y 0 ∧
      (∀ t : Icc (0:ℝ) T, ∀ i j, A b t i j = A b t j i) ∧
      ∀ t : Icc (0:ℝ) T, ∀ i j, 0 ≤ A b t i j) :
    Tendsto X l (𝓝 Y) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let K := (2*(n:ℝ))*‖Y‖+1
  let δ := ε/(T*K+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hDen : 0 < T*K+1 := by positivity
  have hδ : 0 < δ := div_pos hε hDen
  have hSmall : T*(δ*K) < ε := by
    have hv := (eq_div_iff hDen.ne').1 (show δ = ε/(T*K+1) from rfl)
    nlinarith only [hv,hδ]
  filter_upwards [Metric.tendsto_nhds.1 hA δ hδ,Metric.tendsto_nhds.1 hF δ hδ,hX]
    with b hAb hFb ⟨hb,hStart,hSym,hPos⟩
  rw [dist_eq_norm] at hAb hFb ⊢
  refine (hb.norm_window_sub_le_of_inputs hT hY hStart hSym hPos).trans_lt ?_
  have h1 : (2*(n:ℝ))*‖A b-B‖*‖Y‖ ≤ (2*(n:ℝ))*δ*‖Y‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAb.le (by positivity)) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 hFb.le) hT).trans_lt ?_
  convert hSmall using 1
  dsimp [K]
  ring

end LevyProbe
