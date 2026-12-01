module

public import Gaussian.DysonClusterGridStep
import Mathlib.Tactic.Ring

/-! The bounded predictable radial test has centered integrable grid noise. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff NNReal

namespace LevyProbe

/-- A bounded past-measurable weight and position give a mean-zero integrable
noise term for a fresh Gaussian vector with the matched component variance. -/
theorem integrable_integral_predictable_dysonClusterTestNoise_eq_zero
    {Ω S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {B : Ω → ι → ℝ} {v : ℝ≥0} {Z : Ω → S}
    (hB : HasLaw B (Measure.pi fun _ : ι => gaussianReal 0 v) P)
    (hZ : AEMeasurable Z P) (hInd : IndepFun Z B P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M K W : ℝ} (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hW : 0 ≤ W)
    (h₁ : ∀ t, |deriv f t| ≤ M) (h₂ : ∀ t, |deriv (deriv f) t| ≤ M)
    (x : S → ι → ℝ) (w : S → ℝ) (hx : Measurable x) (hw : Measurable w)
    (hXB : ∀ᵐ a ∂P, ‖x (Z a)‖ ≤ K) (hWB : ∀ᵐ a ∂P, |w (Z a)| ≤ W) :
    let J := fun a => w (Z a)*dysonClusterTestNoise f (v:ℝ) (x (Z a)) (B a)
    Integrable J P ∧ (∫ a, J a ∂P) = 0 := by
  classical
  intro J
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let A (s : S) (i : ι) := 2*(x s i-dysonClusterCenter (x s))
  let F (s : S) := dysonClusterRadiusSq (x s)
  let U (s : S) := w s*deriv f (F s)
  let V (s : S) := w s*(deriv (deriv f) (F s)/2)
  have hF : Measurable F := continuous_dysonClusterRadiusSq.measurable.comp hx
  have hf₁ : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hf₂ : Continuous (deriv (deriv f)) :=
    (ContDiff.deriv' (show ContDiff ℝ (2+1) f from hf)).continuous_deriv (by norm_num)
  have hU : Measurable U := hw.mul (hf₁.measurable.comp hF)
  have hV : Measurable V := hw.mul ((hf₂.measurable.comp hF).div_const 2)
  have hA (i : ι) : Measurable (fun s => A s i) := measurable_const.mul
    (((measurable_pi_apply i).comp hx).sub (continuous_dysonClusterCenter.measurable.comp hx))
  have hAB : ∀ᵐ a ∂P, ∀ i, |A (Z a) i| ≤ 4*K := by
    filter_upwards [hXB] with a ha i
    rw [show A (Z a) i = 2*(x (Z a) i-dysonClusterCenter (x (Z a))) by rfl,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2*(2*‖x (Z a)‖) := mul_le_mul_of_nonneg_left
        (abs_dysonClusterCenteredCoordinate_le _ _) (by norm_num)
      _ ≤ 4*K := by linarith only [ha]
  have hUB : ∀ᵐ a ∂P, |U (Z a)| ≤ W*M := by
    filter_upwards [hWB] with a ha
    unfold U
    rw [abs_mul]
    exact mul_le_mul ha (h₁ _) (abs_nonneg _) hW
  have hVB : ∀ᵐ a ∂P, |V (Z a)| ≤ W*(M/2) := by
    filter_upwards [hWB] with a ha
    unfold V
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul ha (div_le_div_of_nonneg_right (h₂ _) (by norm_num)) (by positivity) hW
  have hUInt : Integrable (U ∘ Z) P := Integrable.of_bound
    (hU.comp_aemeasurable hZ).aestronglyMeasurable (W*M)
    (hUB.mono fun a ha => by simpa only [Real.norm_eq_abs,Function.comp_apply] using ha)
  have hLA (i : ι) : Integrable (fun a => U (Z a)*A (Z a) i) P := by
    apply Integrable.of_bound ((hU.mul (hA i)).comp_aemeasurable hZ).aestronglyMeasurable (W*M*(4*K))
    filter_upwards [hUB,hAB] with a hu ha
    change ‖U (Z a)*A (Z a) i‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hu (ha i) (abs_nonneg _) (mul_nonneg hW hM)
  have hQA (i j : ι) : Integrable (fun a => V (Z a)*(A (Z a) i*A (Z a) j)) P := by
    apply Integrable.of_bound ((hV.mul ((hA i).mul (hA j))).comp_aemeasurable hZ).aestronglyMeasurable
      (W*(M/2)*(4*K*(4*K)))
    filter_upwards [hVB,hAB] with a hv ha
    change ‖V (Z a)*(A (Z a) i*A (Z a) j)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul (V (Z a)) _,abs_mul (A (Z a) i) (A (Z a) j)]
    exact mul_le_mul hv (mul_le_mul (ha i) (ha j) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
  have h := integrable_integral_predictable_dysonCluster_noise hB hInd A U V hU hA hV hUInt hLA hQA
  let L (a : Ω) := ∑ i, A (Z a) i*B a i
  let J' (a : Ω) := U (Z a)*L a+
    U (Z a)*(dysonClusterRadiusSq (B a)-(Fintype.card ι-1:ℝ)*(v:ℝ))+
    V (Z a)*(L a^2-(v:ℝ)*(∑ i, (A (Z a) i)^2))
  have hEq : J = J' := by
    funext a
    unfold J J' L U V F dysonClusterTestNoise
    simp only [A,dysonCluster_test_linear_eq,dysonCluster_test_sum_linear_sq_eq]
    ring
  rw [hEq]
  exact h

end LevyProbe
