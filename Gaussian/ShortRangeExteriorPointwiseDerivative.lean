module

public import Gaussian.ShortRangeExteriorForceDerivative
public import Gaussian.ShortRangeExteriorDerivativeBounds
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The exterior force differentiates at each positive time using the scalar rate slope. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The exterior derivative can be taken pointwise when the rate has only a scalar
derivative at the observation time. It is the same omitted generator as for compact rates. -/
theorem hasDerivWithinAt_shortRangeExteriorForcePath_eval
    {n : ℕ} {T : ℝ} (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n)) (N : ℝ)
    {Z : ℝ → DysonWindowPath n T} {D : DysonWindowPath n T}
    {m : ℝ → C(Icc (0:ℝ) T,ℝ)} {L : Set ℝ} {α r : ℝ} (hα : α ∈ L)
    (hZ : HasDerivWithinAt Z D L α) (hSimple : ∀ b ∈ L, ∀ t, Function.Injective (Z b t))
    (t : Icc (0:ℝ) T) (hm : HasDerivWithinAt (fun b => m b t) r L α) :
    HasDerivWithinAt (fun b => shortRangeExteriorForcePath J ext N (Z b) (m b) t)
      (fun i => if i ∈ ext then shortRangeGenerator
        (shortRangeMaskedComparisonRate (fun i => Finset.univ \ J i) N (Z α t) (Z α t))
        (D t) i+r else 0) L α := by
  let K (i : Fin n) := Finset.univ \ J i
  let P (i : Fin n) : DysonWindowPath n T →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousMap.evalCLM ℝ t)
  have hP (i : Fin n) : HasDerivWithinAt (fun b => Z b t i) (D t i) L α :=
    (P i).hasFDerivAt.comp_hasDerivWithinAt α hZ
  apply hasDerivWithinAt_pi.2
  intro i
  by_cases hi : i ∈ ext
  · rw [ite_eq_left hi]
    let u (j : Fin n) := ((Z α t i-Z α t j)*(Z α t i-Z α t j))⁻¹*(D t j-D t i)
    have hOne (j : Fin n) :
        HasDerivWithinAt (fun b => (Z b t i-Z b t j)⁻¹) (u j) L α := by
      by_cases hj : i = j
      · subst j
        simpa only [sub_self,inv_zero,mul_zero,u] using
          (hasDerivWithinAt_const α L (0:ℝ))
      · have hNe : Z α t i-Z α t j ≠ 0 := sub_ne_zero.2 fun h => hj (hSimple α hα t h)
        have h := ((hP i).sub (hP j)).inv hNe
        convert h using 1
        simp only [u,Pi.sub_apply,pow_two,div_eq_mul_inv]
        ring
    have hSum : HasDerivWithinAt (fun b => ∑ j ∈ K i, (Z b t i-Z b t j)⁻¹)
        (∑ j ∈ K i, u j) L α := HasDerivWithinAt.fun_sum fun j _ => hOne j
    have hScaled := (hSum.const_mul N⁻¹).add hm
    have hRate : shortRangeGenerator (shortRangeMaskedComparisonRate K N (Z α t) (Z α t)) (D t) i =
        N⁻¹*(∑ j ∈ K i, u j) := by
      unfold shortRangeGenerator
      simp only [shortRangeMaskedComparisonRate,ite_mul,zero_mul]
      rw [← Finset.sum_filter,Finset.mul_sum]
      have hFilter : Finset.univ.filter (fun j => j ∈ K i) = K i := by ext j; simp
      rw [hFilter]
      exact Finset.sum_congr rfl fun j _ => by unfold u; ring
    rw [hRate]
    apply hScaled.congr_of_mem _ hα
    intro b hb
    have h := shortRangeExteriorForcePath_eval_of_simple J ext N (hSimple b hb) (m b) t i
    rwa [ite_eq_left hi] at h
  · rw [ite_eq_right hi]
    apply (hasDerivWithinAt_const α L (0:ℝ)).congr_of_mem _ hα
    intro b hb
    have h := shortRangeExteriorForcePath_eval_of_simple J ext N (hSimple b hb) (m b) t i
    rwa [ite_eq_right hi] at h

/-- The same omitted-gap bound holds at a single observation time. In particular it does
not require the time derivative of the centering rate to extend continuously to zero. -/
theorem norm_shortRangeExteriorPointwiseDerivative_le_of_omitted_gaps
    {n : ℕ} (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n))
    {N δ : ℝ} (hN : 0 ≤ N) (hδ : 0 < δ)
    (x v : Fin n → ℝ) (m : ℝ)
    (hGap : ∀ i ∈ ext, ∀ j ∈ Finset.univ \ J i, j ≠ i → δ ≤ |x i-x j|) :
    ‖(fun i => if i ∈ ext then shortRangeGenerator
      (shortRangeMaskedComparisonRate (fun i => Finset.univ \ J i) N x x) v i + m else 0 :
      Fin n → ℝ)‖ ≤ (2*N⁻¹*(n:ℝ)*(δ*δ)⁻¹)*‖v‖+‖m‖ := by
  let Q := Icc (0:ℝ) 0
  let W (i : Fin n) := if i ∈ ext then shortRangeGenerator
    (shortRangeMaskedComparisonRate (fun i => Finset.univ \ J i) N x x) v i+m else 0
  let X : DysonWindowPath n 0 := ContinuousMap.const Q x
  let V : DysonWindowPath n 0 := ContinuousMap.const Q v
  let F : DysonWindowPath n 0 := ContinuousMap.const Q W
  let M : C(Q,ℝ) := ContinuousMap.const Q m
  have h := norm_shortRangeExteriorDerivative_le_of_omitted_gaps J ext hN hδ (Z:=X) (D:=V) (F:=F)
    M (fun _ => hGap) (fun _ _ => rfl)
  have hv : ‖V‖ ≤ ‖v‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl
  have hm : ‖M‖ ≤ ‖m‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl
  have h0 : (0:ℝ) ∈ Q := ⟨le_rfl,le_rfl⟩
  exact (ContinuousMap.norm_coe_le_norm F ⟨0,h0⟩).trans
    (h.trans (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) hm))

end LevyProbe
