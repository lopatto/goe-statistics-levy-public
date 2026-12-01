module

public import Limiting.WeightedBetaCoordinate
public import Limiting.AngularBetaDerivativeBound
public import Limiting.AngularBetaMarkovInverse
public import Limiting.WeightedOperatorInverse
import Mathlib.Analysis.Normed.Operator.Extend

/-! The reflected beta derivative operator and its inverse on weighted coordinates. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

private theorem norm_weightedBetaMarkovOnDense_le {β r q : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1)
    (hq : 0 ≤ q) (hStep : r - q < 2 * β) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : AngularContinuousFunctions,
      ‖weightedBetaCoordinate hq (angularBetaMarkovCLM hβ hβ₁ f)‖ ≤
        C * ‖weightedBetaCoordinate hr.le f‖ := by
  obtain ⟨C, hC, hGain⟩ := exists_norm_weighted_angularBetaTransition_gain
    (k := r - q) (q := q) hβ hβ₁ hr hr₁ (sub_le_self _ hq) hStep (by linarith)
  refine ⟨C, hC, fun f => ?_⟩
  let D := weightedBetaCoordinate hr.le f
  let g := angularBetaMarkovCLM hβ hβ₁ f
  change ‖(weightedBetaCoordinate hq g : AngularContinuousFunctions)‖ ≤ C * ‖D‖
  refine (ContinuousMap.norm_le _ (mul_nonneg hC.le (norm_nonneg D))).2 fun x => ?_
  have hIn (y : ℝ) (hy : y ∈ Icc 0 1) :
      ‖(angularCenterWeight y ^ r : ℝ) • angularContinuousExtend f y‖ ≤ ‖D‖ := by
    let Y : AngularSegment := ⟨y, hy⟩
    have he := (D : AngularContinuousFunctions).norm_coe_le_norm Y
    change ‖(D : AngularContinuousFunctions) Y‖ ≤ ‖D‖ at he
    rw [weightedBetaCoordinate_apply] at he
    rw [← Complex.real_smul] at he
    have hY : clampAngularSegment y = Y := clampAngularSegment_coe Y
    unfold angularContinuousExtend
    rw [hY]
    exact he
  have h := hGain (continuous_angularContinuousExtend f).measurable (norm_nonneg D)
    hIn x x.property
  rw [weightedBetaCoordinate_apply, ← Complex.real_smul]
  exact h

/-- The transition between two weighted derivative coordinate spaces. The extension
agrees with the original operator on continuous representatives when the gain bound applies. -/
def weightedBetaTransitionBetween {β r q : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 ≤ r) (hq : 0 ≤ q) : weightedBetaDerivativeSpace r →L[ℂ] weightedBetaDerivativeSpace q :=
  let L : AngularContinuousFunctions →ₗ[ℂ] weightedBetaDerivativeSpace q :=
    (weightedBetaCoordinate hq).toLinearMap.comp (angularBetaMarkovCLM hβ hβ₁).toLinearMap
  LinearMap.extendOfNorm (𝕜 := ℂ) (𝕜₂ := ℂ) (E := AngularContinuousFunctions)
    (Eₗ := weightedBetaDerivativeSpace r) (F := weightedBetaDerivativeSpace q)
    L (weightedBetaCoordinate hr).toLinearMap

theorem weightedBetaTransitionBetween_coordinate {β r q : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1)
    (hq : 0 ≤ q) (hStep : r - q < 2 * β) (f : AngularContinuousFunctions) :
    weightedBetaTransitionBetween hβ hβ₁ hr.le hq (weightedBetaCoordinate hr.le f) =
      weightedBetaCoordinate hq (angularBetaMarkovCLM hβ hβ₁ f) := by
  obtain ⟨C, _, hC⟩ := norm_weightedBetaMarkovOnDense_le hβ hβ₁ hr hr₁ hq hStep
  unfold weightedBetaTransitionBetween
  apply LinearMap.extendOfNorm_eq (denseRange_weightedBetaCoordinate hr.le hr₁)
  exact ⟨C, hC⟩

/-- The reflected Markov transition acting within a fixed positive derivative weight. -/
def weightedBetaMarkovCLM {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 ≤ r) :
    weightedBetaDerivativeSpace r →L[ℂ] weightedBetaDerivativeSpace r :=
  weightedBetaTransitionBetween hβ hβ₁ hr hr

theorem weightedBetaMarkovCLM_coordinate {β r : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1)
    (f : AngularContinuousFunctions) :
    weightedBetaMarkovCLM hβ hβ₁ hr.le (weightedBetaCoordinate hr.le f) =
      weightedBetaCoordinate hr.le (angularBetaMarkovCLM hβ hβ₁ f) :=
  weightedBetaTransitionBetween_coordinate hβ hβ₁ hr hr₁ hr.le (by linarith) f

theorem weightedBetaMarkovCLM_factor {β r q : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1)
    (hq : 0 ≤ q) (hqr : q ≤ r) (hStep : r - q < 2 * β) :
    weightedBetaMarkovCLM hβ hβ₁ hr.le =
      (weightedBetaEmbedding hqr).comp (weightedBetaTransitionBetween hβ hβ₁ hr.le hq) := by
  apply DFunLike.ext'
  apply (denseRange_weightedBetaCoordinate hr.le hr₁).equalizer
    (weightedBetaMarkovCLM hβ hβ₁ hr.le).continuous
    ((weightedBetaEmbedding hqr).comp (weightedBetaTransitionBetween hβ hβ₁ hr.le hq)).continuous
  funext f
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    weightedBetaMarkovCLM_coordinate hβ hβ₁ hr hr₁,
    weightedBetaTransitionBetween_coordinate hβ hβ₁ hr hr₁ hq hStep,
    weightedBetaEmbedding_coordinate hq hqr]

theorem weightedBetaMarkovCLM_intertwines {β r q : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hq : 0 < q) (hqr : q ≤ r) (hr₁ : r < 1) :
    (weightedBetaMarkovCLM hβ hβ₁ (hq.le.trans hqr)).comp (weightedBetaEmbedding hqr) =
      (weightedBetaEmbedding hqr).comp (weightedBetaMarkovCLM hβ hβ₁ hq.le) := by
  have hr := hq.trans_le hqr
  have hq₁ := hqr.trans_lt hr₁
  apply DFunLike.ext'
  apply (denseRange_weightedBetaCoordinate hq.le hq₁).equalizer
    ((weightedBetaMarkovCLM hβ hβ₁ hr.le).comp (weightedBetaEmbedding hqr)).continuous
    ((weightedBetaEmbedding hqr).comp (weightedBetaMarkovCLM hβ hβ₁ hq.le)).continuous
  funext f
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    weightedBetaEmbedding_coordinate hq.le hqr,
    weightedBetaMarkovCLM_coordinate hβ hβ₁ hr hr₁,
    weightedBetaMarkovCLM_coordinate hβ hβ₁ hq hq₁]

theorem injective_weightedBetaEmbedding {q r : ℝ} (hqr : q ≤ r) :
    Function.Injective (weightedBetaEmbedding hqr) := by
  intro D E h
  apply Subtype.ext
  apply injective_weightedBetaCoordinate (sub_nonneg.mpr hqr)
  apply Subtype.ext
  ext x
  have he := congrArg (fun F : weightedBetaDerivativeSpace r => (F : AngularContinuousFunctions) x) h
  simpa only [weightedBetaEmbedding_apply, weightedBetaCoordinate_apply] using he

private theorem isUnit_one_add_weightedBetaMarkovCLM_small {β r : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) (hStep : r < 2 * β) :
    IsUnit ((1 : weightedBetaDerivativeSpace r →L[ℂ] weightedBetaDerivativeSpace r) + weightedBetaMarkovCLM hβ hβ₁ hr.le) := by
  let T := weightedBetaMarkovCLM hβ hβ₁ hr.le
  let S := angularBetaMarkovCLM hβ hβ₁
  let J := weightedBetaCoordinate hr.le
  let U := weightedBetaTransitionBetween hβ hβ₁ hr.le (q := 0) le_rfl
  have hOut : T = (weightedBetaEmbedding hr.le).comp U :=
    weightedBetaMarkovCLM_factor hβ hβ₁ hr hr₁ le_rfl hr.le (by simpa using hStep)
  change IsUnit (1 + T)
  apply isUnit_one_add_of_iterate_lands (E := weightedBetaDerivativeSpace r)
    (F := AngularContinuousFunctions) T S J 1 (injective_weightedBetaCoordinate hr.le)
    (weightedBetaMarkovCLM_coordinate hβ hβ₁ hr hr₁) _
    (isUnit_one_add_angularBetaMarkovCLM hβ hβ₁)
  intro x
  let y := U x
  have hJ₀ : weightedBetaCoordinate (r := 0) le_rfl (y : AngularContinuousFunctions) = y :=
    Subtype.ext (weightedBetaCoordinate_zero _)
  refine ⟨-(y : AngularContinuousFunctions), ?_⟩
  rw [pow_one, neg_apply, map_neg, hOut, ContinuousLinearMap.comp_apply]
  change -(weightedBetaEmbedding hr.le y) = -J (y : AngularContinuousFunctions)
  rw [← hJ₀, weightedBetaEmbedding_coordinate le_rfl hr.le]
  simp [J]

private theorem isUnit_one_add_weightedBetaMarkovCLM_step {β r q : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hq : 0 < q) (hqr : q ≤ r) (hr₁ : r < 1)
    (hStep : r - q < 2 * β) (hInv : IsUnit ((1 : weightedBetaDerivativeSpace q →L[ℂ] weightedBetaDerivativeSpace q) + weightedBetaMarkovCLM hβ hβ₁ hq.le)) :
    IsUnit ((1 : weightedBetaDerivativeSpace r →L[ℂ] weightedBetaDerivativeSpace r) + weightedBetaMarkovCLM hβ hβ₁ (hq.le.trans hqr)) := by
  have hr := hq.trans_le hqr
  let T := weightedBetaMarkovCLM hβ hβ₁ hr.le
  let S := weightedBetaMarkovCLM hβ hβ₁ hq.le
  let J := weightedBetaEmbedding hqr
  let U := weightedBetaTransitionBetween hβ hβ₁ hr.le hq.le
  have hOut : T = J.comp U := weightedBetaMarkovCLM_factor hβ hβ₁ hr hr₁ hq.le hqr hStep
  have hComm (y : weightedBetaDerivativeSpace q) : T (J y) = J (S y) :=
    DFunLike.congr_fun (weightedBetaMarkovCLM_intertwines hβ hβ₁ hq hqr hr₁) y
  change IsUnit (1 + T)
  apply isUnit_one_add_of_iterate_lands (E := weightedBetaDerivativeSpace r)
    (F := weightedBetaDerivativeSpace q) T S J 1 (injective_weightedBetaEmbedding hqr) hComm _ hInv
  intro x
  refine ⟨-(U x), ?_⟩
  rw [pow_one, neg_apply, map_neg, hOut, ContinuousLinearMap.comp_apply]

/-- The shifted reflected beta transition is invertible in the original weighted
derivative space. The finite smoothing route successively lowers the exponent by β. -/
theorem isUnit_one_add_weightedBetaMarkovCLM {β r : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) :
    IsUnit ((1 : weightedBetaDerivativeSpace r →L[ℂ] weightedBetaDerivativeSpace r) + weightedBetaMarkovCLM hβ hβ₁ hr.le) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (r / β)
  have hBudget : r ≤ (n : ℝ) * β := ((div_lt_iff₀ hβ).mp hn).le
  have hN : ∀ (n : ℕ) (w : ℝ) (hw : 0 < w), w < 1 → w ≤ (n : ℝ) * β →
      IsUnit ((1 : weightedBetaDerivativeSpace w →L[ℂ] weightedBetaDerivativeSpace w) + weightedBetaMarkovCLM hβ hβ₁ hw.le) := by
    intro m
    induction m with
    | zero =>
      intro w hw _ hB
      simp at hB
      exact False.elim (hw.not_ge hB)
    | succ m ih =>
      intro w hw hw₁ hB
      by_cases hSmall : w ≤ β
      · exact isUnit_one_add_weightedBetaMarkovCLM_small hβ hβ₁ hw hw₁ (by linarith)
      · have hq : 0 < w - β := by linarith
        have hqw : w - β ≤ w := sub_le_self _ hβ.le
        have hB' : w - β ≤ (m : ℝ) * β := by
          rw [Nat.cast_succ, add_mul, one_mul] at hB
          linarith
        exact isUnit_one_add_weightedBetaMarkovCLM_step hβ hβ₁ hq hqw hw₁ (by linarith)
          (ih (w - β) hq (hqw.trans_lt hw₁) hB')
  exact hN n r hr hr₁ hBudget

end LevyProbe
