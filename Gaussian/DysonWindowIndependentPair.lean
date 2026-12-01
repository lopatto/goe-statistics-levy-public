module

public import Gaussian.DysonWindowIndependentStart
public import Gaussian.DysonWindowDenseInterpolation

/-! Common additive Dyson interpolation for arbitrary independent initial pairs. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators NNReal

namespace LevyProbe

/-- A pair of ordered random starts independent of a continuous Dyson signal
admits the same measurable selection at every interpolation label on one event.
At each fixed label its retained-start marginal is the original Gaussian
deformation of the diagonal initial array. -/
theorem exists_dysonWindowInterpolation_of_independent_pair {n : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : Fin (n+1) × Fin (n+1) → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) Q) (hInd : iIndepFun (fun ij ω t => B ij t ω) Q)
    {W : ℝ≥0 → Ω → Fin (n+1) → ℝ} (hW₀ : ∀ᵐ ω ∂P, W 0 ω = 0)
    (hW : ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ m,
      HasLaw (fun ω (j : Fin m) i => W (t (j.val+1)) ω i-W (t j.val) ω i)
        (Measure.pi fun j : Fin m => Measure.pi fun _ : Fin (n+1) =>
          gaussianReal 0 (t (j.val+1)-t j.val)) P)
    {T : ℝ≥0} {C : Ω → DysonWindowPath (n+1) T} (hC : Measurable C)
    (hCW : ∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ),
      C ω t = Real.sqrt (2/((n+1:ℕ):ℝ)) • W t.val.toNNReal ω)
    {x y : Ω → Fin (n+1) → ℝ} (hx : AEMeasurable x P) (hy : AEMeasurable y P)
    (hxStrict : ∀ᵐ ω ∂P, StrictMono (x ω)) (hyStrict : ∀ᵐ ω ∂P, StrictMono (y ω))
    (hIC : IndepFun (fun ω => (x ω,y ω)) C P) :
    let J := Icc (0:ℝ) 1
    let d (α : J) (ω : Ω) := dysonInterpolateInitial α.val (x ω) (y ω)
    ∃ S : (Fin (n+1) → ℝ) × DysonWindowPath (n+1) T → DysonWindowPath (n+1) T,
      Measurable S ∧
      (∀ (α : J) (t : Icc (0:ℝ) (T:ℝ)), HasLaw (fun ω => (d α ω,S (d α ω,C ω) t))
        (((P.map (d α)).prod (goe (n+1))).map (fun p : (Fin (n+1) → ℝ) × UpperEntries (n+1) =>
          (p.1,ascendingGOEEigenvalue (diagonalEntries p.1 + Real.sqrt t.val • p.2)))) P) ∧
      ∀ᵐ ω ∂P,
        LipschitzWith ⟨Real.sqrt (∑ i, (x ω i-y ω i)^2),Real.sqrt_nonneg _⟩
          (fun α : J => S (d α ω,C ω)) ∧
        (∀ α : J, ((d α ω,C ω),S (d α ω,C ω)) ∈
          dysonWindowSolutionGraph (n+1) (NNReal.coe_nonneg T)) ∧
        ∃ γ > 0, ∀ (α : J) (t : Icc (0:ℝ) (T:ℝ)) (i : Fin n),
          γ ≤ dysonAdjacentGap (S (d α ω,C ω) t) i := by
  intro J d
  let hT := NNReal.coe_nonneg T
  obtain ⟨S,hS,hSelect⟩ := exists_measurable_dysonWindowSolutionMap (n+1) hT
  have hRandom (α : J) : AEMeasurable (d α) P :=
    (continuous_dysonInterpolateInitial α.val).measurable.comp_aemeasurable (hx.prodMk hy)
  have hStrict (α : J) : ∀ᵐ ω ∂P, StrictMono (d α ω) := by
    filter_upwards [hxStrict,hyStrict] with ω h₁ h₂
    exact strictMono_dysonInterpolateInitial α.property h₁ h₂
  have hIndep (α : J) : IndepFun (d α) C P :=
    hIC.comp (continuous_dysonInterpolateInitial α.val).measurable measurable_id
  have hLaw (α : J) (t : Icc (0:ℝ) (T:ℝ)) :=
    hasLaw_dysonWindowSolutionEval_of_independent_start hB hInd hW₀ hW hC hCW
      (hRandom α) (hStrict α) (hIndep α) hS hSelect t
  refine ⟨S,hS,hLaw,?_⟩
  let R (ω : Ω) := dysonLowerGapStart (x ω) (y ω)
  have hR : AEMeasurable R P :=
    (continuous_dysonLowerGapStart n).measurable.comp_aemeasurable (hx.prodMk hy)
  have hRMono : ∀ᵐ ω ∂P, StrictMono (R ω) := by
    filter_upwards [hxStrict,hyStrict] with ω h₁ h₂
    exact strictMono_dysonLowerGapStart h₁ h₂
  have hRInd : IndepFun R C P := hIC.comp (continuous_dysonLowerGapStart n).measurable measurable_id
  have hRef : ∀ᵐ ω ∂P, ((R ω,C ω),S (R ω,C ω)) ∈ dysonWindowSolutionGraph (n+1) hT :=
    (ae_dysonWindowSolvable_of_independent_start hB hInd hW₀ hW hC hCW hR hRMono hRInd).mono
      (fun ω hω => hSelect (R ω,C ω) hω)
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense J
  let _ : Countable D := hDc
  have hDense : ∀ᵐ ω ∂P, ∀ α : D,
      ((d α.val ω,C ω),S (d α.val ω,C ω)) ∈ dysonWindowSolutionGraph (n+1) hT := ae_all_iff.2 fun α =>
    (ae_dysonWindowSolvable_of_independent_start hB hInd hW₀ hW hC hCW
      (hRandom α.val) (hStrict α.val) (hIndep α.val)).mono (fun ω hω => hSelect (d α.val ω,C ω) hω)
  filter_upwards [hRef,hDense] with ω hω hD
  obtain ⟨γ,hγ,F,hFLip,hFGraph,hFGap⟩ :=
    exists_dysonWindowInterpolation_of_dense_solutions hT hDd hω hD
  have hF : F = fun α => S (d α ω,C ω) := by
    funext α
    have hG : ((d α ω,C ω),F α) ∈ dysonWindowSolutionGraph (n+1) hT := hFGraph α
    have hSel := hSelect (d α ω,C ω) ⟨((d α ω,C ω),F α),hG,rfl⟩
    exact congrArg Prod.snd (injOn_fst_dysonWindowSolutionGraph (n+1) hT hG hSel rfl)
  rw [hF] at hFLip hFGraph hFGap
  exact ⟨hFLip,hFGraph,γ,hγ,hFGap⟩

end LevyProbe
