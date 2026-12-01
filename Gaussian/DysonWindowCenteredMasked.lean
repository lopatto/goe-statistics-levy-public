module

public import Gaussian.ShortRangeExteriorForceDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The centered full Dyson path satisfies the masked equation with the entire omitted force. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace LevyProbe

/-- View a scalar centering rate as the same rate in every coordinate. -/
def dysonWindowCommonRate {T : ℝ} (n : ℕ) (m : C(Icc (0:ℝ) T,ℝ)) : DysonWindowPath n T :=
  dysonWindowPack n T fun _ => m

/-- The full path centered by a scalar characteristic whose velocity is minus this rate. -/
def dysonWindowCenteredByRate {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (Z : DysonWindowPath n T) (m : C(Icc (0:ℝ) T,ℝ)) : DysonWindowPath n T :=
  Z+dysonWindowSignalPrimitive hT (dysonWindowCommonRate n m)

private theorem dysonWindowSignalPrimitive_add {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (F G : DysonWindowPath n T) :
    dysonWindowSignalPrimitive hT (F+G) = dysonWindowSignalPrimitive hT F + dysonWindowSignalPrimitive hT G := by
  apply ContinuousMap.ext
  intro t
  change (∫ v in (0:ℝ)..t.val, (extendDysonWindowPath hT F+extendDysonWindowPath hT G) v) =
    (∫ v in (0:ℝ)..t.val, extendDysonWindowPath hT F v) + ∫ v in (0:ℝ)..t.val, extendDysonWindowPath hT G v
  exact intervalIntegral.integral_add ((continuous_extendDysonWindowPath hT F).intervalIntegrable _ _)
    ((continuous_extendDysonWindowPath hT G).intervalIntegrable _ _)

private theorem dysonWindowCommonRate_primitive_eval {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (m : C(Icc (0:ℝ) T,ℝ)) (t : Icc (0:ℝ) T) (i : Fin n) :
    dysonWindowSignalPrimitive hT (dysonWindowCommonRate n m) t i =
      ∫ v in (0:ℝ)..t.val, m (projIcc 0 T hT v) := by
  let f := extendDysonWindowPath hT (dysonWindowCommonRate n m)
  have hF : IntervalIntegrable f volume 0 t.val :=
    (continuous_extendDysonWindowPath hT (dysonWindowCommonRate n m)).intervalIntegrable 0 t.val
  exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm hF).symm

/-- Splitting the full reciprocal force into a mask and its complement gives the exact full
drift. The diagonal contribution in the finite complement vanishes. -/
theorem dysonRepulsion_eq_shortRangeMasked_add_compl {n : ℕ}
    (J : Fin n → Finset (Fin n)) (x : Fin n → ℝ) :
    dysonRepulsion x = shortRangeMaskedDysonRepulsion J (n:ℝ) x +
      shortRangeMaskedDysonRepulsion (fun i => Finset.univ \ J i) (n:ℝ) x := by
  classical
  funext i
  unfold dysonRepulsion shortRangeMaskedDysonRepulsion
  rw [Pi.add_apply,← mul_add]
  congr 1
  have hK := Finset.sum_sdiff (f:=fun j : Fin n => (x i-x j)⁻¹) (Finset.subset_univ (J i))
  rw [add_comm, hK,← Finset.sum_erase_add _ _ (Finset.mem_univ i),sub_self,inv_zero,add_zero]

/-- LSY (3.40). The centered full trajectory is a masked solution whose external force is the
entire omitted drift plus the centering rate. Thus comparison with (3.45)–(3.46) removes the
force only on the interior ranks. -/
theorem dysonWindowCenteredByRate_solves_masked {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin n → Finset (Fin n)) {z : Fin n → ℝ} {B Z : DysonWindowPath n T}
    (hZ : ((z,B),Z) ∈ dysonWindowSolutionGraph n hT) (m : C(Icc (0:ℝ) T,ℝ)) :
    AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J (n:ℝ)) z
      (B+dysonWindowSignalPrimitive hT (shortRangeExteriorForcePath J Finset.univ (n:ℝ) Z m))
      (dysonWindowCenteredByRate hT Z m) := by
  let u₀ : Icc (0:ℝ) T := ⟨0,left_mem_Icc.2 hT⟩
  let K (i : Fin n) := Finset.univ \ J i
  let L := shortRangeMaskedRepulsionPath K (n:ℝ) Z
  let M := dysonWindowCommonRate n m
  let X := dysonWindowCenteredByRate hT Z m
  let Y := extendDysonWindowPath hT Z
  let A := shortRangeMaskedDysonRepulsion J (n:ℝ)
  let B' := extendDysonWindowPath hT B
  have hPath : Y 0 = z ∧ DysonPathOn T B' Y := hZ
  have hSimple (t : Icc (0:ℝ) T) : Function.Injective (Z t) := by
    have h := hPath.2.strictMono t.val t.property
    change StrictMono (extendDysonWindowPath hT Z t.val) at h
    rw [extendDysonWindowPath_of_mem hT Z t.property] at h
    exact h.injective
  have hFor : shortRangeExteriorForcePath J Finset.univ (n:ℝ) Z m = L+M := by
    apply ContinuousMap.ext
    intro t
    funext i
    rw [shortRangeExteriorForcePath_eval_of_simple J _ _ hSimple,ite_eq_left (Finset.mem_univ i)]
    change _ = L t i + m t
    have h := congrFun (shortRangeMaskedRepulsionPath_eval_of_simple K (n:ℝ) hSimple t) i
    rw [h]
    rfl
  have hB₀ : B u₀ = 0 := by
    have h := hPath.2.vector_integral_eq u₀.property
    change Y 0 = Y 0+extendDysonWindowPath hT B 0+∫ v in (0:ℝ)..0,dysonRepulsion (Y v) at h
    rw [intervalIntegral.integral_same,add_zero,extendDysonWindowPath_of_mem hT B u₀.property] at h
    exact add_left_cancel (by simpa only [add_zero] using h.symm)
  have hADrift (v : ℝ) : A (extendDysonWindowPath hT X v) = A (Y v) := by
    let t := projIcc 0 T hT v
    have h : (dysonWindowSignalPrimitive hT M) t =
        fun _ => ∫ u in (0:ℝ)..t.val, m (projIcc 0 T hT u) := by
      funext i
      exact dysonWindowCommonRate_primitive_eval hT m t i
    change A (Z t+dysonWindowSignalPrimitive hT M t) = A (Z t)
    rw [h]
    exact shortRangeMaskedDysonRepulsion_add_common J (n:ℝ) (Z t) _
  have hDec (v : ℝ) :
      dysonRepulsion (Y v) = A (Y v)+extendDysonWindowPath hT L v := by
    rw [dysonRepulsion_eq_shortRangeMasked_add_compl J]
    congr 1
    exact (shortRangeMaskedRepulsionPath_eval_of_simple K (n:ℝ) hSimple (projIcc 0 T hT v)).symm
  have hAC : ContinuousOn (fun v => A (Y v)) (Icc 0 T) := by
    let V := shortRangeMaskedRepulsionPath J (n:ℝ) Z
    have hEq : extendDysonWindowPath hT V = fun v => A (Y v) := by
      funext v
      exact shortRangeMaskedRepulsionPath_eval_of_simple J (n:ℝ) hSimple (projIcc 0 T hT v)
    rw [← hEq]
    exact (continuous_extendDysonWindowPath hT V).continuousOn
  intro t
  have hI : (∫ v in (0:ℝ)..t.val,dysonRepulsion (Y v)) =
      (∫ v in (0:ℝ)..t.val,A (extendDysonWindowPath hT X v)) + dysonWindowSignalPrimitive hT L t := by
    have hInt₁ := (hAC.mono (Icc_subset_Icc_right t.property.2)).intervalIntegrable_of_Icc
      (μ:=volume) t.property.1
    have hInt₂ : IntervalIntegrable (extendDysonWindowPath hT L) volume 0 t.val :=
      (continuous_extendDysonWindowPath hT L).intervalIntegrable 0 t.val
    calc
      _ = ∫ v in (0:ℝ)..t.val,A (Y v)+extendDysonWindowPath hT L v := by
        apply intervalIntegral.integral_congr
        exact fun v _ => hDec v
      _ = (∫ v in (0:ℝ)..t.val,A (Y v)) + ∫ v in (0:ℝ)..t.val,extendDysonWindowPath hT L v :=
        intervalIntegral.integral_add hInt₁ hInt₂
      _ = _ := by
        congr 1
        exact intervalIntegral.integral_congr fun v _ => (hADrift v).symm
  have hS := hPath.2.vector_integral_eq t.property
  change extendDysonWindowPath hT Z t.val = Y 0+extendDysonWindowPath hT B t.val +
    ∫ v in (0:ℝ)..t.val,dysonRepulsion (Y v) at hS
  rw [extendDysonWindowPath_of_mem hT Z t.property,extendDysonWindowPath_of_mem hT B t.property,
    hPath.1,hI] at hS
  change Z t+dysonWindowSignalPrimitive hT M t = z+
    ((B t+dysonWindowSignalPrimitive hT (shortRangeExteriorForcePath J Finset.univ (n:ℝ) Z m) t)-
      (B u₀+dysonWindowSignalPrimitive hT (shortRangeExteriorForcePath J Finset.univ (n:ℝ) Z m) u₀))+
    ∫ v in (0:ℝ)..t.val,A (extendDysonWindowPath hT X v)
  rw [hB₀,dysonWindowSignalPrimitive_zero,zero_add,sub_zero,hFor,dysonWindowSignalPrimitive_add,
    ContinuousMap.add_apply,hS]
  abel

/-- Centering by a common characteristic preserves the strict ordering of every snapshot. -/
theorem dysonWindowCenteredByRate_strictMono {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {Z : DysonWindowPath n T} (m : C(Icc (0:ℝ) T,ℝ)) (t : Icc (0:ℝ) T)
    (hZ : StrictMono (Z t)) : StrictMono (dysonWindowCenteredByRate hT Z m t) := by
  intro i j hij
  change Z t i + dysonWindowSignalPrimitive hT (dysonWindowCommonRate n m) t i <
    Z t j + dysonWindowSignalPrimitive hT (dysonWindowCommonRate n m) t j
  rw [dysonWindowCommonRate_primitive_eval,dysonWindowCommonRate_primitive_eval]
  exact add_lt_add_of_lt_of_le (hZ hij) le_rfl

end LevyProbe
