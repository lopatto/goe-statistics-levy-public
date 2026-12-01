module

public import Gaussian.DysonClusterGaussianMoments
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Positivity

/-! Finite Gaussian vector moments on the Brownian time scale. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace LevyProbe

theorem integral_abs_pow_gaussianReal_eq_scaled_standard (v : ℝ≥0) (p : ℕ) :
    (∫ x : ℝ, |x|^p ∂gaussianReal 0 v) =
      (Real.sqrt (v:ℝ))^p * (∫ x : ℝ, |x|^p ∂gaussianReal 0 1) := by
  let c := Real.sqrt (v:ℝ)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc₂ : (⟨c^2,sq_nonneg c⟩:ℝ≥0) = v := NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have hLaw : HasLaw (fun x : ℝ => c*x) (gaussianReal 0 v) (gaussianReal 0 1) := by
    refine ⟨(continuous_const.mul continuous_id).aemeasurable,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    exact congrArg (gaussianReal 0) hc₂
  have hF : AEStronglyMeasurable (fun x : ℝ => |x|^p) (gaussianReal 0 v) :=
    (continuous_abs.pow p).aestronglyMeasurable
  rw [← hLaw.integral_comp hF]
  simp only [Function.comp_apply,abs_mul,abs_of_nonneg hc,mul_pow,integral_const_mul]
  rfl

theorem integrable_norm_pow_centeredGaussianVec {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : Ω → ι → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal 0 v) P) (p : ℕ) :
    Integrable (fun w => ‖X w‖^p) P ∧
      (∫ w, ‖X w‖^p ∂P) ≤
        (Fintype.card ι:ℝ)*(Real.sqrt (v:ℝ))^p*(∫ x : ℝ, |x|^p ∂gaussianReal 0 1) := by
  classical
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hM : AEStronglyMeasurable (fun w => ‖X w‖^p) P :=
    hX.aemeasurable.aestronglyMeasurable.norm.pow p
  have hDom (w : Ω) : ‖X w‖^p ≤ ∑ i, |X w i|^p := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |X w j|) Finset.univ_nonempty
    have hMax : ‖X w‖ ≤ |X w i| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => by
      simpa only [Real.norm_eq_abs] using hi j (Finset.mem_univ j)
    exact (pow_le_pow_left₀ (norm_nonneg _) hMax p).trans
      (Finset.single_le_sum (f := fun j => |X w j|^p) (fun j _ => by positivity) (Finset.mem_univ i))
  have hInt (i : ι) : Integrable (fun w => |X w i|^p) P := by
    have h := (hasLaw_centeredGaussianVec_eval hX i).memLp (memLp_id_gaussianReal (p:ℝ≥0))
    simpa only [Real.norm_eq_abs] using h.integrable_norm_pow'
  have hSumInt : Integrable (fun w => ∑ i, |X w i|^p) P :=
    integrable_finsetSum _ fun i _ => hInt i
  have hXI : Integrable (fun w => ‖X w‖^p) P := hSumInt.mono' hM (ae_of_all P fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hDom w)
  refine ⟨hXI,(integral_mono hXI hSumInt hDom).trans_eq ?_⟩
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  have he (i : ι) : (∫ w, |X w i|^p ∂P) = (Real.sqrt (v:ℝ))^p*
      (∫ x : ℝ, |x|^p ∂gaussianReal 0 1) :=
    ((hasLaw_centeredGaussianVec_eval hX i).integral_comp
      (continuous_abs.pow p).aestronglyMeasurable).trans
      (integral_abs_pow_gaussianReal_eq_scaled_standard v p)
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

end LevyProbe
