module

public import Gaussian.AdditiveDriftWindowMap

/-! Continuous external drifts can be integrated into an additive signal without anticipating. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval NNReal

namespace LevyProbe

/-- The time primitive of a continuous external forcing, anchored at zero. -/
def dysonWindowSignalPrimitive {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (B : DysonWindowPath n T) :
    DysonWindowPath n T :=
  ⟨fun t => ∫ v in (0:ℝ)..t.val, extendDysonWindowPath hT B v,
    (intervalIntegral.continuous_primitive
      (fun a b => (continuous_extendDysonWindowPath hT B).intervalIntegrable a b) 0).comp
        continuous_subtype_val⟩

theorem dysonWindowSignalPrimitive_zero {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (B : DysonWindowPath n T) :
    dysonWindowSignalPrimitive hT B ⟨0,left_mem_Icc.2 hT⟩ = 0 := intervalIntegral.integral_same

/-- Taking a time primitive is Lipschitz in the sup norm with constant equal to the horizon. -/
theorem lipschitzWith_dysonWindowSignalPrimitive {n : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    LipschitzWith ⟨T,hT⟩ (dysonWindowSignalPrimitive (n:=n) hT) := by
  refine LipschitzWith.of_dist_le_mul fun C D => ?_
  simp only [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg _))).2
  intro t
  change ‖(∫ v in (0:ℝ)..t.val, extendDysonWindowPath hT C v) -
    (∫ v in (0:ℝ)..t.val, extendDysonWindowPath hT D v)‖ ≤ T*‖C-D‖
  rw [← intervalIntegral.integral_sub
    ((continuous_extendDysonWindowPath hT C).intervalIntegrable _ _)
    ((continuous_extendDysonWindowPath hT D).intervalIntegrable _ _)]
  have hBound : ‖∫ v in (0:ℝ)..t.val, extendDysonWindowPath hT C v-extendDysonWindowPath hT D v‖ ≤
      ‖C-D‖*|t.val-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v _
    exact ContinuousMap.norm_coe_le_norm (C-D) (projIcc 0 T hT v)
  rw [sub_zero,abs_of_nonneg t.property.1] at hBound
  exact hBound.trans ((mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- The time primitive on a prefix depends only on the force restricted to that prefix. -/
theorem restrict_dysonWindowSignalPrimitive {n : ℕ} {U T : ℝ} (hU : 0 ≤ U) (hUT : U ≤ T)
    (B : DysonWindowPath n T) :
    restrictDysonWindowPath hUT (dysonWindowSignalPrimitive (hU.trans hUT) B) =
      dysonWindowSignalPrimitive hU (restrictDysonWindowPath hUT B) := by
  apply ContinuousMap.ext
  intro t
  change (∫ v in (0:ℝ)..t.val, extendDysonWindowPath (hU.trans hUT) B v) =
    ∫ v in (0:ℝ)..t.val, extendDysonWindowPath hU (restrictDysonWindowPath hUT B) v
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le t.property.1] at hv
  have h₁ : v ∈ Icc 0 U := ⟨hv.1,hv.2.trans t.property.2⟩
  have h₂ : v ∈ Icc 0 T := Icc_subset_Icc_right hUT h₁
  rw [extendDysonWindowPath_of_mem _ _ h₂,extendDysonWindowPath_of_mem _ _ h₁]
  rfl

/-- With a continuous external drift and an additive driving signal, the capped solution
prefix depends measurably on the starting data and on the two prefixes. -/
theorem exists_measurable_additiveDriftWindowSolution_forced_prefix
    {n : ℕ} {U : ℝ} (hU : 0 ≤ U) {R : (Fin n → ℝ) → Fin n → ℝ} {K L : ℝ≥0}
    (hR : LipschitzWith K R) (hL : ∀ x, ‖R x‖ ≤ L) :
    ∃ G : (Fin n → ℝ) × (DysonWindowPath n U × DysonWindowPath n U) → DysonWindowPath n U,
      Measurable G ∧
      ∀ {T : ℝ} (hUT : U ≤ T) {z : Fin n → ℝ} {C B X : DysonWindowPath n T},
        AdditiveDriftWindowSolves (hU.trans hUT) R z
          (C+dysonWindowSignalPrimitive (hU.trans hUT) B) X →
        restrictDysonWindowPath hUT X =
          G (z,restrictDysonWindowPath hUT C,restrictDysonWindowPath hUT B) := by
  obtain ⟨F,hF,hSol⟩ := exists_measurable_additiveDriftWindowSolution_of_prefix hU hR hL
  let G (p : (Fin n → ℝ) × (DysonWindowPath n U × DysonWindowPath n U)) :=
    F (p.1,p.2.1+dysonWindowSignalPrimitive hU p.2.2)
  have hPrim := (lipschitzWith_dysonWindowSignalPrimitive (n:=n) hU).continuous.measurable
  have hG : Measurable G := hF.comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).add (hPrim.comp (measurable_snd.comp measurable_snd))))
  refine ⟨G,hG,?_⟩
  intro T hUT z C B X hX
  have hEq : restrictDysonWindowPath hUT (C+dysonWindowSignalPrimitive (hU.trans hUT) B) =
      restrictDysonWindowPath hUT C + restrictDysonWindowPath hUT (dysonWindowSignalPrimitive (hU.trans hUT) B) := by
    apply ContinuousMap.ext
    intro t
    rfl
  rw [hSol hUT hX,hEq,restrict_dysonWindowSignalPrimitive hU hUT]

end LevyProbe
