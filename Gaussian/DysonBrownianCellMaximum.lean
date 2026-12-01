module

public import Gaussian.DysonPathCellModulus
public import Gaussian.BrownianCellMaximum

/-! A common scalar Brownian driver gives the same time modulus for every interpolating Dyson path. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal BigOperators

namespace LevyProbe

/-- The Brownian cell event controls every path sharing that additive
signal. Its proof needs only the coordinate Brownian laws and the ordered
integral equation, with no assumption on microscopic gaps. -/
theorem measureReal_dyson_brownian_cell_bad_le {n : ℕ} (hn : 0 < n)
    {Ω A : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P)
    {x : A → Ω → ℝ → Fin n → ℝ} {R σ : ℝ} (hσ : 0 ≤ σ)
    (hGraph : ∀ᵐ ω ∂P, ∀ α,
      DysonPathOn R (fun u i => σ*W i u.toNNReal ω) (x α ω))
    (hCont : ∀ᵐ ω ∂P, ContinuousOn (fun (u : ℝ) (i : Fin n) => σ*W i u.toNNReal ω) (Icc (0 : ℝ) R))
    (a : ℝ≥0) {T : ℝ≥0} (hT : 0 < T) (hWindow : (a : ℝ)+(T : ℝ) ≤ R)
    {b : ℝ} (hb : 0 < b) :
    P.real {ω | ∃ (α : A) (t : ℝ), t ∈ Icc (a : ℝ) ((a : ℝ)+(T : ℝ)) ∧
      ∃ i : Fin n, Real.sqrt (4*(n : ℝ)^3*(σ*b)^2+(n : ℝ)*(T : ℝ))+
        (2*(n : ℝ)+1)*(σ*b) < |x α ω t i-x α ω a i|} ≤
      (n : ℝ)*(2*Real.exp (-(b^2/(2*(T : ℝ))))) := by
  let _ : IsProbabilityMeasure P := (hW ⟨0,hn⟩).isGaussianProcess.isProbabilityMeasure
  let C := Real.sqrt (4*(n : ℝ)^3*(σ*b)^2+(n : ℝ)*(T : ℝ))+(2*(n : ℝ)+1)*(σ*b)
  let Bad := {ω | ∃ (α : A) (t : ℝ), t ∈ Icc (a : ℝ) ((a : ℝ)+(T : ℝ)) ∧
    ∃ i : Fin n, C < |x α ω t i-x α ω a i|}
  let S (i : Fin n) := {ω | ∃ u ≤ T, b < |W i (a+u) ω-W i a ω|}
  let Good := {ω | (∀ α, DysonPathOn R (fun u i => σ*W i u.toNNReal ω) (x α ω)) ∧
    ContinuousOn (fun (u : ℝ) (i : Fin n) => σ*W i u.toNNReal ω) (Icc (0 : ℝ) R)}
  have hEq : Bad =ᵐ[P] Bad∩Good := by
    filter_upwards [hGraph,hCont] with ω hG hC
    exact ⟨fun h => ⟨h,hG,hC⟩,fun h => h.1⟩
  have hS : Bad∩Good ⊆ ⋃ i, S i := by
    rintro ω ⟨⟨α,t,ht,i,hBad⟩,hG,hC⟩
    by_contra hGood
    have hCoord (u : ℝ) (hu : u ∈ Icc (a : ℝ) t) (j : Fin n) :
        |σ*W j u.toNNReal ω-σ*W j ((a : ℝ).toNNReal) ω| ≤ σ*b := by
      let r : ℝ≥0 := ⟨u-(a : ℝ),sub_nonneg.mpr hu.1⟩
      have hr : r ≤ T := by
        apply NNReal.coe_le_coe.mp
        change u-(a : ℝ) ≤ (T : ℝ)
        linarith only [hu.2,ht.2]
      have hu₀ : 0 ≤ u := (NNReal.coe_nonneg a).trans hu.1
      have he : u.toNNReal = a+r := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ hu₀,NNReal.coe_add]
        change u = (a : ℝ)+(u-(a : ℝ))
        ring
      have ha : ((a : ℝ).toNNReal) = a := by simp
      have hWj : |W j (a+r) ω-W j a ω| ≤ b := le_of_not_gt fun h =>
        hGood (mem_iUnion.mpr ⟨j,r,hr,h⟩)
      rw [he,ha,← mul_sub,abs_mul,abs_of_nonneg hσ]
      exact mul_le_mul_of_nonneg_left hWj hσ
    have hMod := (hG α).abs_coordinate_sub_le_of_cellSignal hn hC (NNReal.coe_nonneg a)
      ht.1 (ht.2.trans hWindow) (mul_nonneg hσ hb.le) hCoord i
    have hLen : t-(a : ℝ) ≤ (T : ℝ) := by linarith only [ht.2]
    apply (not_lt_of_ge (hMod.trans ?_)) hBad
    exact add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hLen (Nat.cast_nonneg n)))) le_rfl
  change P.real Bad ≤ _
  rw [show P.real Bad = P.real (Bad∩Good) from measureReal_congr hEq]
  refine ((measureReal_mono hS).trans (measureReal_iUnion_fintype_le S)).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, 2*Real.exp (-(b^2/(2*(T : ℝ)))) :=
      Finset.sum_le_sum fun j _ => measureReal_brownian_cell_abs_increment_gt_le (hW j) a hT hb
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end LevyProbe
