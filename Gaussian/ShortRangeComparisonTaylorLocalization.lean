module

public import Gaussian.ShortRangeComparisonTaylorLimit
public import Gaussian.ShortRangeContinuousPathBounds
public import Gaussian.ShortRangeGoodErrorLimit
import Mathlib.Tactic.Positivity

/-! Localizing the comparison mesh on continuous, possibly unbounded, drift paths. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace LevyProbe

theorem ShortRangeComparisonProfileTaylorOn.mono {Ω : Type*} {p : ShortRangeComparisonProfile Ω}
    {a b M M' : ℝ} {ω : Ω} (h : ShortRangeComparisonProfileTaylorOn p a b M ω) (hle : M ≤ M') :
    ShortRangeComparisonProfileTaylorOn p a b M' ω := by
  refine ⟨fun t ht x => (h.gradBound t ht x).trans hle,fun t ht x => (h.hessBound t ht x).trans hle,?_,?_,?_⟩
  · intro t ht T hT x y
    exact (h.lipschitz t ht T hT x y).trans (mul_le_mul_of_nonneg_right hle
      (add_nonneg (sub_nonneg.mpr hT.1) (abs_nonneg _)))
  · intro t ht T hT x y
    exact (h.linear t ht T hT x y).trans (mul_le_mul_of_nonneg_right hle
      (add_nonneg (sub_nonneg.mpr hT.1) (sq_nonneg _)))
  · intro t ht T hT x y
    exact (h.quadratic t ht T hT x y).trans (mul_le_mul_of_nonneg_right hle
      (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hT.1) (abs_nonneg _)))
        (pow_nonneg (abs_nonneg _) _)))

/-- The comparison Taylor errors converge in probability on continuous drift
paths. No deterministic bound on either original drift is required. -/
theorem tendsto_measure_good_shortRangeComparisonTaylorError_gt_zero
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ShortRangeComparisonPaths Ω ι)
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsPreBrownianReal (B i) P) (σ : ℝ)
    {a b : ℝ≥0} (hab : a ≤ b) (nodes : ℕ → ℕ → ℝ≥0) (steps : ℕ → ℕ)
    (hNodes : ∀ m, Monotone (nodes m)) (hLeft : ∀ m, nodes m 0 = a) (hRight : ∀ m, nodes m (steps m) = b)
    (mesh : ℕ → ℝ) (hMeshZero : Tendsto mesh atTop (𝓝 0))
    (hMesh : ∀ m j, j < steps m → (nodes m (j+1):ℝ)-nodes m j ≤ mesh m)
    (good : Set Ω) (hGood : MeasurableSet good) {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε)
    (hEq : ∀ ω ∈ good, p.IntegratedOn B σ a b ω)
    (hProfile : ∀ ω ∈ good, ShortRangeComparisonProfileTaylorOn p.profile a b M ω)
    (hDiff : ∀ ω ∈ good, ∀ t ∈ Icc (a:ℝ) b, ∀ i, |p.diff t ω i| ≤ M)
    (hAmplitudeCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => p.amplitudeDrift t ω i) (Icc (a:ℝ) b))
    (hParticleCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => p.particleDrift t ω i) (Icc (a:ℝ) b))
    (hAmplitudeMeas : ∀ i, Measurable (fun q : ℝ × Ω => p.amplitudeDrift q.1 q.2 i))
    (hParticleMeas : ∀ i, Measurable (fun q : ℝ × Ω => p.particleDrift q.1 q.2 i)) :
    Tendsto (fun m => P (good ∩ {ω | ε < ∑ j ∈ Finset.range (steps m), ∑ i,
      p.cellError σ (nodes m j) (nodes m (j+1)) (B i (nodes m (j+1)) ω-B i (nodes m j) ω) ω i}))
      atTop (𝓝 0) := by
  let field (t : ℝ) (ω : Ω) := Sum.elim (p.amplitudeDrift t ω) (p.particleDrift t ω)
  let caps (k : ℕ) := shortRangeContinuousPathBounds good (a:ℝ) (b:ℝ) field ((k:ℝ)+1)
  have hFieldMeas (t : ℝ) (i : ι ⊕ ι) : Measurable (fun ω => field t ω i) := by
    cases i with
    | inl i => exact (hAmplitudeMeas i).comp (measurable_const.prodMk measurable_id)
    | inr i => exact (hParticleMeas i).comp (measurable_const.prodMk measurable_id)
  have hFieldCont (ω : Ω) (hω : ω ∈ good) (i : ι ⊕ ι) :
      ContinuousOn (fun t => field t ω i) (Icc (a:ℝ) b) := by
    cases i with
    | inl i => exact hAmplitudeCont ω hω i
    | inr i => exact hParticleCont ω hω i
  have hCapMeas (k : ℕ) : MeasurableSet (caps k) :=
    measurableSet_shortRangeContinuousPathBounds (by exact_mod_cast hab) good hGood field hFieldMeas hFieldCont
  have hMono : Monotone caps := by
    intro k l hkl ω hω
    refine ⟨hω.1,fun t ht i => (hω.2 t ht i).trans ?_⟩
    exact add_le_add (by exact_mod_cast hkl) le_rfl
  refine tendsto_measure_good_inter_of_exhaustion good hGood caps hCapMeas hMono
    (iUnion_shortRangeContinuousPathBounds good field hFieldCont) _ fun k => ?_
  let M' := max M ((k:ℝ)+1)
  have hMM' : M ≤ M' := le_max_left _ _
  have hkM' : (k:ℝ)+1 ≤ M' := le_max_right _ _
  exact tendsto_measure_good_shortRangeComparisonTaylorError_gt_zero_of_bounded p B hB σ hab nodes steps
    hNodes hLeft hRight mesh hMeshZero hMesh (caps k) (hCapMeas k) (hM.trans hMM') hε
    (fun ω hω => hEq ω hω.1) (fun ω hω => (hProfile ω hω.1).mono hMM')
    (fun ω hω t ht i => (hDiff ω hω.1 t ht i).trans hMM')
    (fun ω hω t ht i => (hω.2 t ht (Sum.inl i)).trans hkM')
    (fun ω hω t ht i => (hω.2 t ht (Sum.inr i)).trans hkM')
    (fun ω hω => hAmplitudeCont ω hω.1) (fun ω hω => hParticleCont ω hω.1) hAmplitudeMeas hParticleMeas

end LevyProbe
