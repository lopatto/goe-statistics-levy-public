module

public import Gaussian.DysonBrownianCellMaximum

/-! Uniform common-signal bounds on deterministic time cells. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators NNReal

namespace LevyProbe

/-- A single common Brownian event controls all interpolating paths on all
cells, with only the number of time cells entering the union bound. -/
theorem measureReal_dyson_brownian_cells_bad_le {n M : ℕ} (hn : 0 < n)
    {Ω A : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P)
    {x : A → Ω → ℝ → Fin n → ℝ} {R σ : ℝ} (hσ : 0 ≤ σ)
    (hGraph : ∀ᵐ ω ∂P, ∀ α,
      DysonPathOn R (fun u i => σ*W i u.toNNReal ω) (x α ω))
    (hCont : ∀ᵐ ω ∂P, ContinuousOn (fun (u : ℝ) (i : Fin n) => σ*W i u.toNNReal ω) (Icc (0 : ℝ) R))
    (s : Fin M → ℝ≥0) {T : ℝ≥0} (hT : 0 < T) (hWindow : ∀ j, (s j : ℝ)+(T : ℝ) ≤ R)
    {b : ℝ} (hb : 0 < b) :
    P.real {ω | ∃ (j : Fin M) (α : A) (t : ℝ), t ∈ Icc (s j : ℝ) ((s j : ℝ)+(T : ℝ)) ∧
      ∃ i : Fin n, Real.sqrt (4*(n : ℝ)^3*(σ*b)^2+(n : ℝ)*(T : ℝ))+
        (2*(n : ℝ)+1)*(σ*b) < |x α ω t i-x α ω (s j) i|} ≤
      (M : ℝ)*(n : ℝ)*(2*Real.exp (-(b^2/(2*(T : ℝ))))) := by
  let _ : IsProbabilityMeasure P := (hW ⟨0,hn⟩).isGaussianProcess.isProbabilityMeasure
  let badAt (j : Fin M) := {ω | ∃ (α : A) (t : ℝ), t ∈ Icc (s j : ℝ) ((s j : ℝ)+(T : ℝ)) ∧
    ∃ i : Fin n, Real.sqrt (4*(n : ℝ)^3*(σ*b)^2+(n : ℝ)*(T : ℝ))+
      (2*(n : ℝ)+1)*(σ*b) < |x α ω t i-x α ω (s j) i|}
  have hEq : {ω | ∃ j, ω ∈ badAt j} = ⋃ j, badAt j := by ext ω; simp only [mem_ofPred_eq,mem_iUnion]
  change P.real {ω | ∃ j, ω ∈ badAt j} ≤ _
  rw [hEq]
  refine (measureReal_iUnion_fintype_le badAt).trans ?_
  calc
    _ ≤ ∑ _j : Fin M, (n : ℝ)*(2*Real.exp (-(b^2/(2*(T : ℝ))))) := by
      apply Finset.sum_le_sum
      intro j _
      exact measureReal_dyson_brownian_cell_bad_le hn hW hσ hGraph hCont (s j) hT (hWindow j) hb
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end LevyProbe
