module

public import Gaussian.AdditiveDriftWindowForcing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A compact-path derivative of an integrated external signal from its almost-everywhere
pointwise label derivative. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace LevyProbe

/-- An integrable forcing has a continuous primitive on the compact window. -/
def dysonWindowIntegrableSignalPrimitive {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {d : ℝ → Fin n → ℝ} (hd : IntervalIntegrable d volume 0 T) : DysonWindowPath n T := by
  refine ⟨fun t => ∫ v in (0:ℝ)..t.val, d v,?_⟩
  have h := intervalIntegral.continuousOn_primitive_interval' hd
    (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 T)
  rw [uIcc_of_le hT] at h
  exact continuousOn_iff_continuous_domRestrict.1 h

theorem dysonWindowSignalPrimitive_slope {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (F : ℝ → DysonWindowPath n T) (a b : ℝ) :
    slope (fun x => dysonWindowSignalPrimitive hT (F x)) a b =
      dysonWindowSignalPrimitive hT (slope F a b) := by
  apply ContinuousMap.ext
  intro t
  rw [slope_def_module,slope_def_module]
  let u := extendDysonWindowPath hT (F b)
  let v := extendDysonWindowPath hT (F a)
  change (b-a)⁻¹ • ((∫ s in (0:ℝ)..t.val, u s)-(∫ s in (0:ℝ)..t.val, v s)) =
    ∫ s in (0:ℝ)..t.val, (b-a)⁻¹ • (u s-v s)
  rw [← intervalIntegral.integral_sub
    ((continuous_extendDysonWindowPath hT (F b)).intervalIntegrable _ _)
    ((continuous_extendDysonWindowPath hT (F a)).intervalIntegrable _ _),
    intervalIntegral.integral_smul]

/-- Dominated convergence differentiates the complete integrated forcing in the sup
norm. The force only needs its pointwise derivative at strictly positive times. -/
theorem hasDerivWithinAt_dysonWindowSignalPrimitive_of_dominated
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {a b α M : ℝ}
    {F : ℝ → DysonWindowPath n T} {d : ℝ → Fin n → ℝ}
    (hd : IntervalIntegrable d volume 0 T)
    (hDeriv : ∀ t : Icc (0:ℝ) T, 0 < t.val →
      HasDerivWithinAt (fun β : ℝ => F β t) (d t.val) (Icc a b) α)
    (hSlope : ∀ β ∈ Icc a b \ {α}, ∀ t : Icc (0:ℝ) T, 0 < t.val →
      ‖slope (fun x : ℝ => F x t) α β‖ ≤ M) :
    HasDerivWithinAt (fun β : ℝ => dysonWindowSignalPrimitive hT (F β))
      (dysonWindowIntegrableSignalPrimitive hT hd) (Icc a b) α := by
  let L := 𝓝[Icc a b \ {α}] α
  let μ := volume.restrict (Ioc (0:ℝ) T)
  let e (β : ℝ) := extendDysonWindowPath hT (slope F α β)
  let D := dysonWindowIntegrableSignalPrimitive hT hd
  have hEval (β s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
      e β s = slope (fun x : ℝ => F x ⟨s,hs⟩) α β := by
    unfold e
    rw [extendDysonWindowPath_of_mem hT _ hs]
    rfl
  have hInt : Integrable d μ := hd.1
  have hE (β : ℝ) : IntegrableOn (e β) (Ioc (0:ℝ) T) volume :=
    (continuous_extendDysonWindowPath hT (slope F α β)).integrableOn_Ioc
  have hDom : Integrable (fun s => M+‖d s‖) μ := (integrable_const M).add hInt.norm
  have hBnd : ∀ᶠ β : ℝ in L, ∀ᵐ s ∂μ, ‖‖e β s-d s‖‖ ≤ M+‖d s‖ := by
    filter_upwards [self_mem_nhdsWithin (s:=Icc a b \ {α}) (a:=α)] with β hβ
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hI := Ioc_subset_Icc_self hs
    exact (norm_sub_le _ _).trans (add_le_add_left (by
      rw [hEval β s hI]
      exact hSlope β hβ ⟨s,hI⟩ hs.1) _)
  have hConv : ∀ᵐ s ∂μ, Tendsto (fun β : ℝ => ‖e β s-d s‖) L (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with s hs
    have hI := Ioc_subset_Icc_self hs
    have hT' : Tendsto (fun β : ℝ => e β s) L (𝓝 (d s)) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.1 (hDeriv ⟨s,hI⟩ hs.1)
      exact h.congr' (Eventually.of_forall fun β => (hEval β s hI).symm)
    exact tendsto_iff_norm_sub_tendsto_zero.1 hT'
  have hDct : Tendsto (fun β : ℝ => ∫ s, ‖e β s-d s‖ ∂μ) L (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ:=μ)
      (f:=fun _ => (0:ℝ)) (fun s => M+‖d s‖)
      (Eventually.of_forall fun β => ((hE β).sub hInt).norm.aestronglyMeasurable)
      hBnd hDom hConv
    simpa only [integral_zero,Pi.sub_apply] using h
  have hDiff (β : ℝ) :
      ‖slope (fun γ : ℝ => dysonWindowSignalPrimitive hT (F γ)) α β-D‖ ≤
        ∫ s, ‖e β s-d s‖ ∂μ := by
    rw [dysonWindowSignalPrimitive_slope]
    have hPos : 0 ≤ ∫ s, ‖e β s-d s‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    apply (ContinuousMap.norm_le _ hPos).2
    intro t
    have hd' : IntervalIntegrable d volume 0 t.val := hd.mono_set (by
      rw [uIcc_of_le t.property.1,uIcc_of_le hT]
      exact Icc_subset_Icc_right t.property.2)
    rw [ContinuousMap.sub_apply]
    change ‖(∫ s in (0:ℝ)..t.val, e β s)-(∫ s in (0:ℝ)..t.val, d s)‖ ≤ _
    rw [← intervalIntegral.integral_sub
      ((continuous_extendDysonWindowPath hT (slope F α β)).intervalIntegrable _ _) hd']
    refine (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans ?_
    rw [intervalIntegral.integral_of_le t.property.1]
    exact setIntegral_mono_set ((hE β).sub hInt).norm
      (ae_of_all _ fun _ => norm_nonneg _)
      ((Ioc_subset_Ioc_right t.property.2).eventuallySubset)
  apply hasDerivWithinAt_iff_tendsto_slope.2
  apply tendsto_iff_norm_sub_tendsto_zero.2
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall hDiff) hDct

/-- A uniform bound on the pointwise derivative on the label interval supplies
the domination of every difference quotient needed to differentiate the primitive. -/
theorem hasDerivWithinAt_dysonWindowSignalPrimitive_of_bounded_derivatives
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {a b M : ℝ} {F : ℝ → DysonWindowPath n T}
    {d : ℝ → ℝ → Fin n → ℝ} {α : ℝ} (hα : α ∈ Icc a b)
    (hInt : IntervalIntegrable (d α) volume 0 T)
    (hDeriv : ∀ β ∈ Icc a b, ∀ t : Icc (0:ℝ) T, 0 < t.val →
      HasDerivWithinAt (fun γ : ℝ => F γ t) (d β t.val) (Icc a b) β)
    (hBound : ∀ β ∈ Icc a b, ∀ t : Icc (0:ℝ) T, 0 < t.val → ‖d β t.val‖ ≤ M) :
    HasDerivWithinAt (fun β => dysonWindowSignalPrimitive hT (F β))
      (dysonWindowIntegrableSignalPrimitive hT hInt) (Icc a b) α := by
  apply hasDerivWithinAt_dysonWindowSignalPrimitive_of_dominated hT hInt (hDeriv α hα)
  intro β hβ t ht
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun γ hγ => hDeriv γ hγ t ht) (fun γ hγ => hBound γ hγ t ht)
    (convex_Icc a b) hα hβ.1
  have hNe : ‖β-α‖ ≠ 0 := norm_ne_zero_iff.2
    (sub_ne_zero.2 fun h => hβ.2 (mem_singleton_iff.2 h))
  rw [slope_def_module,norm_smul,norm_inv]
  calc
    _ ≤ ‖β-α‖⁻¹*(M*‖β-α‖) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = M := by field_simp

end LevyProbe
