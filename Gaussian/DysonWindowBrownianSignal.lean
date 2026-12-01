module

public import Gaussian.DysonSolutionPathSpace
public import Gaussian.ContinuousPathMeasurable
public import Gaussian.ContinuousPathIncrementLaw
public import Gaussian.MatrixBrownianRankZeroDriver
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Joint Gaussian increments determine the compact-time Dyson driving-signal law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- A continuous vector process on nonnegative times admits a measurable compact-window version
of its deterministically rescaled signal. -/
theorem exists_measurable_dysonWindowSignal {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → Fin n → ℝ} (hWm : ∀ t, AEMeasurable (W t) P)
    (hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω)) (a : ℝ) (T : ℝ≥0) :
    ∃ G : Ω → DysonWindowPath n (T:ℝ), Measurable G ∧
      ∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), G ω t = a • W t.val.toNNReal ω := by
  let X (t : Icc (0:ℝ) (T:ℝ)) (ω : Ω) := a • W t.val.toNNReal ω
  have hX (t : Icc (0:ℝ) (T:ℝ)) : AEMeasurable (X t) P := (hWm t.val.toNNReal).const_smul a
  have hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := hWc.mono fun ω hω =>
    (hω.comp (continuous_real_toNNReal.comp continuous_subtype_val)).const_smul a
  exact exists_measurable_continuousPath_version hX hXC

/-- Any two measurable compact-time versions of standard Gaussian increment signals, rescaled
by the same coefficient and started at zero, have the same law. This includes the matrix
spectral-rank signal and independently built Brownian motions on other spaces. -/
theorem identDistrib_dysonWindowSignal_of_gaussian_increments {n : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ω → Fin n → ℝ} {W' : ℝ≥0 → Ω' → Fin n → ℝ}
    (hW₀ : ∀ᵐ ω ∂P, W 0 ω = 0) (hW'₀ : ∀ᵐ ω ∂Q, W' 0 ω = 0)
    (hW : ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ m,
      HasLaw (fun ω (j : Fin m) i => W (t (j.val+1)) ω i-W (t j.val) ω i)
        (Measure.pi fun j : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 (t (j.val+1)-t j.val)) P)
    (hW' : ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ m,
      HasLaw (fun ω (j : Fin m) i => W' (t (j.val+1)) ω i-W' (t j.val) ω i)
        (Measure.pi fun j : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 (t (j.val+1)-t j.val)) Q)
    {a : ℝ} {T : ℝ≥0} {F : Ω → DysonWindowPath n (T:ℝ)} {G : Ω' → DysonWindowPath n (T:ℝ)}
    (hF : Measurable F) (hG : Measurable G)
    (hFW : ∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), F ω t = a • W t.val.toNNReal ω)
    (hGW : ∀ᵐ ω ∂Q, ∀ t : Icc (0:ℝ) (T:ℝ), G ω t = a • W' t.val.toNNReal ω) :
    IdentDistrib F G P Q := by
  let J := Icc (0:ℝ) (T:ℝ)
  let z₀ : J := ⟨0,le_rfl,NNReal.coe_nonneg _⟩
  have hF₀ : ∀ᵐ ω ∂P, F ω z₀ = 0 := by
    filter_upwards [hFW,hW₀] with ω hω h₀
    rw [hω z₀]
    change a • W (Real.toNNReal 0) ω = _
    rw [Real.toNNReal_zero,h₀,smul_zero]
  have hG₀ : ∀ᵐ ω ∂Q, G ω z₀ = 0 := by
    filter_upwards [hGW,hW'₀] with ω hω h₀
    rw [hω z₀]
    change a • W' (Real.toNNReal 0) ω = _
    rw [Real.toNNReal_zero,h₀,smul_zero]
  refine identDistrib_continuousPath_of_increment_laws hF hG z₀ (fun t => t.property.1) hF₀ hG₀ ?_
  intro t ht m
  let u (j : ℕ) := (t j).val.toNNReal
  have hu : Monotone u := fun _ _ hj => Real.toNNReal_mono (ht hj)
  let U (ω : Ω) (j : Fin m) (i : Fin n) := W (u (j.val+1)) ω i-W (u j.val) ω i
  let V (ω : Ω') (j : Fin m) (i : Fin n) := W' (u (j.val+1)) ω i-W' (u j.val) ω i
  have hU := hW u hu m
  have hV := hW' u hu m
  have hId : IdentDistrib U V P Q :=
    ⟨hU.aemeasurable,hV.aemeasurable,hU.map_eq.trans hV.map_eq.symm⟩
  let A (z : Fin m → Fin n → ℝ) (j : Fin m) : Fin n → ℝ := a • z j
  have hA : Measurable A := Measurable.of_eval fun j => by
    have hEval : Measurable (fun z : Fin m → Fin n → ℝ => z j) := measurable_pi_apply j
    exact hEval.const_smul a
  have hScale := hId.comp hA
  have hEF : A ∘ U =ᵐ[P] (fun ω (j : Fin m) => F ω (t (j.val+1))-F ω (t j.val)) := by
    filter_upwards [hFW] with ω hω
    funext j
    rw [hω,hω]
    change a • (W (u (j.val+1)) ω - W (u j.val) ω) = _
    rw [smul_sub]
  have hEG : A ∘ V =ᵐ[Q] (fun ω (j : Fin m) => G ω (t (j.val+1))-G ω (t j.val)) := by
    filter_upwards [hGW] with ω hω
    funext j
    rw [hω,hω]
    change a • (W' (u (j.val+1)) ω - W' (u j.val) ω) = _
    rw [smul_sub]
  exact (IdentDistrib.of_ae_eq hScale.aemeasurable_fst hEF).symm.trans
    (hScale.trans (IdentDistrib.of_ae_eq hScale.aemeasurable_snd hEG))

end LevyProbe
