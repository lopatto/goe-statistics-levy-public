module

public import Gaussian.DysonWindowIndependentStart
public import Gaussian.BrownianDysonWindowSignal
public import Gaussian.BrownianDyadicLaw

/-! An actual continuous Dyson solution with its exact Gaussian deformation law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- The simultaneous path equation and the exact retained-start endpoint
law of a native additive Dyson evolution. -/
structure DysonGaussianWindowSelection {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) (d : Ω → Fin n → ℝ) (C X : Ω → DysonWindowPath n T) : Prop where
  aemeasurable : AEMeasurable X P
  graph : ∀ᵐ ω ∂P, ((d ω,C ω),X ω) ∈ dysonWindowSolutionGraph n (NNReal.coe_nonneg T)
  endpoint : ∀ t : Icc (0:ℝ) (T:ℝ), HasLaw (fun ω => (d ω,X ω t))
    (((P.map d).prod (goe n)).map (fun p : (Fin n → ℝ) × UpperEntries n =>
      (p.1,ascendingGOEEigenvalue (diagonalEntries p.1 + Real.sqrt t.val • p.2)))) P

/-- An ordered initial array independent of a finite Brownian signal
has a measurable collision-free selection with the matrix-deformation
law. All auxiliary Brownian carriers used to identify that law exist
by the projective-limit construction. -/
theorem exists_dysonGaussianWindowSelection_of_brownian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hInd : iIndepFun (fun i ω t => B i t ω) P)
    {T : ℝ≥0} {C : Ω → DysonWindowPath n T} (hC : Measurable C)
    (hEq : ∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ),
      C ω t = Real.sqrt (2/(n:ℝ)) • (fun i => B i t.val.toNNReal ω))
    {d : Ω → Fin n → ℝ} (hd : AEMeasurable d P) (hStrict : ∀ᵐ ω ∂P, StrictMono (d ω))
    (hIC : IndepFun d C P) :
    ∃ X, DysonGaussianWindowSelection P T d C X := by
  obtain ⟨Q,W,hQ,hW,hWInd⟩ := exists_independent_isBrownianReal (ι:=Fin n × Fin n)
  let _ := hQ
  let hT := NNReal.coe_nonneg T
  obtain ⟨S,hS,hSel⟩ := exists_measurable_dysonWindowSolutionMap n hT
  let X (ω : Ω) := S (d ω,C ω)
  let V (t : ℝ≥0) (ω : Ω) (i : Fin n) := B i t ω
  have hB₀ := ae_independentBrownian_vector_zero hB
  have hGrid := hasLaw_independentBrownian_vector_increments hB hInd
  have hGraph := ae_dysonWindowSolvable_of_independent_start hW hWInd (W:=V) hB₀ hGrid hC hEq hd hStrict hIC
  refine ⟨X,⟨hS.comp_aemeasurable (hd.prodMk hC.aemeasurable),hGraph.mono (fun ω hω => hSel _ hω),?_⟩⟩
  intro t
  exact hasLaw_dysonWindowSolutionEval_of_independent_start hW hWInd (W:=V) hB₀ hGrid hC hEq
    hd hStrict hIC hS hSel t

end LevyProbe
