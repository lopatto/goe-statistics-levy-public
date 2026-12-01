module

public import Gaussian.DysonPaddedBlockDrift
public import Gaussian.ShortRangeRankTimeProjection

/-! Exact transfer of a padded solution graph through the native time change. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- Multiplication by a nonnegative speed is a continuous time map between
the two compact observation windows. -/
def dysonWindowClockMap {T : ℝ} (c : ℝ) (hc : 0 ≤ c) :
    C(Icc (0:ℝ) T,Icc (0:ℝ) (c*T)) :=
  ⟨fun t => ⟨c*t.val,mul_nonneg hc t.property.1,mul_le_mul_of_nonneg_left t.property.2 hc⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk fun t =>
      ⟨mul_nonneg hc t.property.1,mul_le_mul_of_nonneg_left t.property.2 hc⟩⟩

@[simp] theorem dysonWindowClockMap_val {T : ℝ} (c : ℝ) (hc : 0 ≤ c) (t : Icc (0:ℝ) T) :
    (dysonWindowClockMap c hc t).val = c*t.val := rfl

/-- A padded solution of the usual `m`-normalized equation becomes an
ordered `N`-normalized solution on the original physical time window. -/
theorem dysonWindowClockMap_solves_native {m : ℕ} (hm : 0 < m) {T N : ℝ}
    (hT : 0 ≤ T) (hN : 0 < N) (d : Fin m → ℝ) :
    let c := (m:ℝ)/N
    let hc := div_nonneg (Nat.cast_nonneg m) hN.le
    ∀ (B X : DysonWindowPath m (c*T)),
      ((d,B),X) ∈ dysonWindowSolutionGraph m (mul_nonneg hc hT) →
      let observe := shortRangeRankTimeProjection (dysonWindowClockMap (T:=T) c hc) (id : Fin m → Fin m)
      AdditiveDriftWindowSolves hT (dysonNativeNormalizedRepulsion N) d (observe B) (observe X) ∧
        ∀ t, StrictMono (observe X t) := by
  intro c hc B X hGraph observe
  let U := c*T
  let hU := mul_nonneg hc hT
  let B' := observe B
  let X' := observe X
  let x := extendDysonWindowPath hU X
  let b := extendDysonWindowPath hU B
  have hSol : x 0 = d ∧ DysonPathOn U b x := hGraph
  have hBzero : b 0 = 0 := by
    funext i
    have h := hSol.2.integral_eq 0 (left_mem_Icc.2 hU) i
    rw [intervalIntegral.integral_same,add_zero] at h
    have he : b 0 i = 0 := by linarith only [h]
    exact he
  have hEqX (t : Icc (0:ℝ) T) : x (c*t.val) = X' t := by
    have ht : c*t.val ∈ Icc 0 U := (dysonWindowClockMap c hc t).property
    change extendDysonWindowPath hU X (c*t.val) = X' t
    rw [extendDysonWindowPath_of_mem hU X ht]
    rfl
  have hEqB (t : Icc (0:ℝ) T) : b (c*t.val) = B' t := by
    have ht : c*t.val ∈ Icc 0 U := (dysonWindowClockMap c hc t).property
    change extendDysonWindowPath hU B (c*t.val) = B' t
    rw [extendDysonWindowPath_of_mem hU B ht]
    rfl
  have hStrict (t : Icc (0:ℝ) T) : StrictMono (X' t) := by
    rw [← hEqX t]
    exact hSol.2.strictMono _ (dysonWindowClockMap c hc t).property
  have hB₀ : B' ⟨0,left_mem_Icc.2 hT⟩ = 0 := by
    rw [← hEqB]
    change b (c*0) = 0
    rwa [mul_zero]
  refine ⟨?_,hStrict⟩
  intro t
  let J (_ : Fin m) : Finset (Fin m) := Finset.univ
  let P := shortRangeMaskedRepulsionPath J N X'
  have hForce (u : ℝ) : dysonNativeNormalizedRepulsion N (extendDysonWindowPath hT X' u) =
      extendDysonWindowPath hT P u :=
    (shortRangeMaskedDysonRepulsion_full_eq_native N _).symm.trans
      ((shortRangeMaskedRepulsionPath_eval_of_simple J N (fun t => (hStrict t).injective)
        (projIcc 0 T hT u)).symm)
  have hInt : IntervalIntegrable
      (fun u => dysonNativeNormalizedRepulsion N (extendDysonWindowPath hT X' u)) volume 0 t.val := by
    simp_rw [hForce]
    exact (continuous_extendDysonWindowPath hT P).intervalIntegrable _ _
  funext i
  have hProj : (∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion N (extendDysonWindowPath hT X' v)) i =
      ∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion N (extendDysonWindowPath hT X' v) i :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin m => ℝ) i).intervalIntegral_comp_comm hInt).symm
  have hSub : (∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion N (x (c*v)) i) =
      ∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion N (extendDysonWindowPath hT X' v) i := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le t.property.1] at hv
    let ht : v ∈ Icc (0:ℝ) T := ⟨hv.1,hv.2.trans t.property.2⟩
    change dysonNativeNormalizedRepulsion N (x (c*v)) i =
      dysonNativeNormalizedRepulsion N (extendDysonWindowPath hT X' v) i
    rw [hEqX ⟨v,ht⟩,extendDysonWindowPath_of_mem hT X' ht]
  have h := DysonPathOn.integral_eq_native_normalization hm hN hSol.2 t.val t.property i
  change x (c*t.val) i = x 0 i+b (c*t.val) i+_ at h
  rw [hEqX t,hEqB t,hSol.1,hSub] at h
  change X' t i = (d + (B' t-B' ⟨0,left_mem_Icc.2 hT⟩)+
    ∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion N (extendDysonWindowPath hT X' v)) i
  rw [hB₀,sub_zero,Pi.add_apply,Pi.add_apply,hProj]
  exact h

end LevyProbe
