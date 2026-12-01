module

public import Gaussian.DysonWindowCenteredMasked

/-! Identifying the centered path with the physical moving-rank subtraction. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- The physical time velocity `−Re m` identifies the additive center primitive.
Only the interior positive-time derivative is needed and the initial rank location
is retained explicitly. -/
theorem dysonWindowCenteredByRate_eq_sub_quantile_displacement
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (Z : DysonWindowPath n T)
    (m : C(Icc (0:ℝ) T,ℝ)) {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc 0 T))
    (hDeriv : ∀ (u : ℝ) (hu : u ∈ Ioo (0:ℝ) T), HasDerivAt γ
      (-m ⟨u,Ioo_subset_Icc_self hu⟩) u)
    (t : Icc (0:ℝ) T) (i : Fin n) :
    dysonWindowCenteredByRate hT Z m t i = Z t i-(γ t.val-γ 0) := by
  let f (u : ℝ) := m (projIcc 0 T hT u)
  have hf : Continuous f := m.continuous.comp continuous_projIcc
  have hC : ContinuousOn γ (Icc 0 t.val) := hγ.mono (Icc_subset_Icc_right t.property.2)
  have hD (u : ℝ) (hu : u ∈ Ioo 0 t.val) : HasDerivAt γ (-f u) u := by
    have ht : u ∈ Ioo 0 T := ⟨hu.1,hu.2.trans_le t.property.2⟩
    unfold f
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
    exact hDeriv u ht
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1 hC hD
    (hf.neg.intervalIntegrable 0 t.val)
  rw [intervalIntegral.integral_neg] at hI
  let g := extendDysonWindowPath hT (dysonWindowCommonRate n m)
  have hg : IntervalIntegrable g volume 0 t.val :=
    (continuous_extendDysonWindowPath hT (dysonWindowCommonRate n m)).intervalIntegrable 0 t.val
  have hComp : (∫ u in (0:ℝ)..t.val, g u) i = ∫ u in (0:ℝ)..t.val, f u :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm hg).symm
  change Z t i+(∫ u in (0:ℝ)..t.val, g u) i = Z t i-(γ t.val-γ 0)
  rw [hComp,← hI,sub_neg_eq_add]

end LevyProbe
