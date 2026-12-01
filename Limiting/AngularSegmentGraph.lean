module

public import Limiting.AngularWeightedCompletion

/-! Construct a weighted graph profile using derivatives on the open segment. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- A continuous segment function and its weighted derivative, specified on the segment. -/
def angularC1PairOnSegment {r : ℝ} (hr : 0 < r) {f d : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 1)) (hd : ContinuousOn d (Icc 0 1)) : AngularProfilePair :=
  (⟨fun x => f x,continuousOn_iff_continuous_domRestrict.mp hf⟩,
    ⟨fun x => ((angularCenterWeight (x : ℝ)^r : ℝ) : ℂ)*d x,
      ((Complex.continuous_ofReal.comp (continuous_angularCenterWeight_rpow hr)).comp continuous_subtype_val).mul
        (continuousOn_iff_continuous_domRestrict.mp hd)⟩)

/-- Continuity up to the endpoints and differentiability in the interior suffice
for the graph compatibility relation and vanishing weighted center derivative. -/
theorem angularC1PairOnSegment_mem_graph {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {f d : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hd : ContinuousOn d (Icc 0 1))
    (hderiv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (d x) x) :
    angularC1PairOnSegment hr hf hd ∈ angularWeightedGraphSpace hr₁ := by
  let F := angularC1PairOnSegment hr hf hd
  refine (mem_angularWeightedGraphSpace_iff hr₁ F).2 ⟨?_,?_⟩
  · intro x
    let t := (x : ℝ)
    have h₀ : (0:ℝ) ≤ t := x.property.1
    have h₁ : t ≤ 1 := x.property.2
    have hS : Icc (0:ℝ) t ⊆ Icc (0:ℝ) 1 := fun _ hy => ⟨hy.1,hy.2.trans h₁⟩
    have hEq : (∫ y in (0 : ℝ)..t, angularUnweight r F.2 y) = ∫ y in (0 : ℝ)..t, d y := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) (1/2)] with y hyMid hy
      rw [uIoc_of_le h₀] at hy
      let a : AngularSegment := ⟨y, hy.1.le, hy.2.trans h₁⟩
      have hQ : 0 < angularCenterWeight y := by
        apply abs_pos.mpr
        intro he
        exact hyMid (by linarith)
      change ((angularCenterWeight y^(-r) : ℝ) : ℂ)*F.2 (clampAngularSegment (a : ℝ)) = _
      rw [clampAngularSegment_coe]
      change ((angularCenterWeight y^(-r) : ℝ) : ℂ)*(((angularCenterWeight y^r : ℝ) : ℂ)*d y) = _
      rw [← mul_assoc,← Complex.ofReal_mul,← Real.rpow_add hQ,neg_add_cancel,Real.rpow_zero,Complex.ofReal_one,one_mul]
    change f t = f 0+∫ y in (0:ℝ)..t, angularUnweight r F.2 y
    rw [hEq,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h₀ (hf.mono hS)
      (fun y hy => hderiv y ⟨hy.1,hy.2.trans_le h₁⟩) ((hd.mono hS).intervalIntegrable_of_Icc h₀)]
    abel
  · change ((angularCenterWeight (1/2)^r : ℝ) : ℂ)*d (1/2) = 0
    simp [angularCenterWeight,Real.zero_rpow hr.ne']

/-- Uniform value and weighted derivative bounds control the graph norm of a difference. -/
theorem norm_angularC1PairOnSegment_sub_le {r A B : ℝ} (hr : 0 < r)
    {f d g e : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hd : ContinuousOn d (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (he : ContinuousOn e (Icc 0 1)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hValue : ∀ x ∈ Icc (0:ℝ) 1, ‖f x-g x‖ ≤ A)
    (hDerivative : ∀ x ∈ Icc (0:ℝ) 1, ‖((angularCenterWeight x^r : ℝ) : ℂ)*(d x-e x)‖ ≤ B) :
    ‖angularC1PairOnSegment hr hf hd-angularC1PairOnSegment hr hg he‖ ≤ max A B := by
  let F := angularC1PairOnSegment hr hf hd-angularC1PairOnSegment hr hg he
  change max ‖F.1‖ ‖F.2‖ ≤ max A B
  have hV : ‖F.1‖ ≤ A := (ContinuousMap.norm_le _ hA).2 fun x => hValue x x.property
  have hD : ‖F.2‖ ≤ B := (ContinuousMap.norm_le _ hB).2 fun x => by
    change ‖((angularCenterWeight (x:ℝ)^r : ℝ) : ℂ)*d x-((angularCenterWeight (x:ℝ)^r : ℝ) : ℂ)*e x‖ ≤ B
    rw [← mul_sub]
    exact hDerivative x x.property
  exact max_le_max hV hD

end LevyProbe
