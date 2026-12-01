module

public import Gaussian.GOERayleighTail
import Gaussian.GOEStart
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Complex.Exponential

/-! Exponentially small GOE operator-norm tails above the constant three. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Metric Set
open scoped BigOperators ENNReal

namespace LevyProbe

private theorem five_le_exp_five_thirds : (5 : ℝ) ≤ Real.exp (5/3) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (5/3 : ℝ)) 5)
  norm_num [Finset.sum_range_succ,Nat.factorial]

/-- Uniform GOE operator norm tail, including the constant three in LSY
(2.32). The volume argument uses only the fixed-vector Gaussian law. -/
theorem measureReal_goe_operatorNorm_ge_le {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 3 ≤ R) :
    (goe n).real {x | R ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricFill x)‖} ≤
      2*Real.exp (-(7/2700)*R^2*(n : ℝ)) := by
  let H := EuclideanSpace ℝ (Fin n)
  let μ := goe n
  let ν : Measure H := volume
  let U : Set H := ball 0 1
  let C : Set (UpperEntries n) := {x | R ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricFill x)‖}
  let r := (13/15 : ℝ)*R
  let t := 2*Real.exp (-(r^2/4)*(n : ℝ))
  let S : Set (UpperEntries n × H) := {p | p.2 ∈ U ∧ p.2 ≠ 0 ∧ r*‖p.2‖^2 < |goeQuadratic p.1 p.2|}
  have hRpos : 0 < R := (by norm_num : 0 < (3 : ℝ)).trans_le hR
  have hr : 0 ≤ r := mul_nonneg (by norm_num) hRpos.le
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hU : MeasurableSet U := isOpen_ball.measurableSet
  have hC : MeasurableSet C := measurableSet_le measurable_const (continuous_symmetricFill_opNorm n).measurable
  have hS : MeasurableSet S := by
    have hEq : S = Prod.snd ⁻¹' U ∩
        (Prod.snd ⁻¹' ({0} : Set H)ᶜ ∩
          {p : UpperEntries n × H | r*‖p.2‖^2 < |goeQuadratic p.1 p.2|}) := by
      ext p
      rfl
    rw [hEq]
    exact (hU.preimage measurable_snd).inter
      (((measurableSet_singleton (0 : H)).compl.preimage measurable_snd).inter
        (measurableSet_lt ((measurable_snd.norm.pow_const 2).const_mul r)
          measurable_goeQuadratic.abs))
  let γ : ℝ := (1/5)^n
  have hγ : 0 < γ := pow_pos (by norm_num) _
  have hV : ν U ≠ ⊤ := measure_ball_lt_top.ne
  have hV₀ : ν U ≠ 0 := (measure_ball_pos ν (0 : H) zero_lt_one).ne'
  have hLower : μ C*(ENNReal.ofReal γ*ν U) ≤ (μ.prod ν) S := by
    rw [Measure.prod_apply hS]
    calc
      _ = ∫⁻ x, C.indicator (fun _ => ENNReal.ofReal γ*ν U) x ∂μ := by
        rw [lintegral_indicator hC,lintegral_const,Measure.restrict_apply_univ,mul_comm]
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ C
        · obtain ⟨y,_,hY⟩ := exists_ball_goeQuadratic_ge_mul_operatorNorm hn x
          have hSize : ν (ball ((4/5 : ℝ) • y) (1/5)) = ENNReal.ofReal γ*ν U := by
            have hDim : Module.finrank ℝ H = n := finrank_euclideanSpace_fin
            rw [Measure.addHaar_ball_of_pos ν ((4/5 : ℝ) • y)
              (show 0 < (1/5 : ℝ) by norm_num),hDim]
          have hSub : ball ((4/5 : ℝ) • y) (1/5) ⊆ Prod.mk x ⁻¹' S := by
            intro w hw
            obtain ⟨hwu,hwn,hwo⟩ := hY w hw
            have hCoeff : r < (7/8 : ℝ)*‖Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricFill x)‖ := by
              change R ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricFill x)‖ at hx
              unfold r
              linarith only [hx,hRpos]
            exact ⟨hwu,hwn,(mul_lt_mul_of_pos_right hCoeff (sq_pos_of_ne_zero
                (norm_ne_zero_iff.2 hwn))).trans_le hwo⟩
          rw [Set.indicator_of_mem hx,← hSize]
          exact measure_mono hSub
        · rw [Set.indicator_of_notMem hx]
          exact zero_le
  have hUpper : (μ.prod ν) S ≤ ν U*ENNReal.ofReal t := by
    rw [Measure.prod_apply_symm hS]
    calc
      _ ≤ ∫⁻ y, U.indicator (fun _ => ENNReal.ofReal t) y ∂ν := by
        apply lintegral_mono
        intro y
        change μ ((fun x : UpperEntries n => (x,y)) ⁻¹' S) ≤
          U.indicator (fun _ => ENNReal.ofReal t) y
        by_cases hy : y ∈ U
        · rw [Set.indicator_of_mem hy]
          by_cases h0 : y = 0
          · have hEmpty : (fun x : UpperEntries n => (x,y)) ⁻¹' S = ∅ := by
              ext x
              simp [S,h0]
            rw [hEmpty,measure_empty]
            exact zero_le
          · have hSub : (fun x : UpperEntries n => (x,y)) ⁻¹' S ⊆
                {x | r*‖y‖^2 < |goeQuadratic x y|} := fun _ hx => hx.2.2
            have hM := measureReal_goe_abs_goeQuadratic_gt_le hn y h0 hr
            have hFinite : μ {x | r*‖y‖^2 < |goeQuadratic x y|} ≠ ⊤ := measure_ne_top _ _
            exact (measure_mono hSub).trans
              ((ENNReal.ofReal_toReal hFinite).symm.le.trans (ENNReal.ofReal_le_ofReal hM))
        · have hEmpty : (fun x : UpperEntries n => (x,y)) ⁻¹' S = ∅ := by
            ext x
            simp [S,hy]
          rw [Set.indicator_of_notMem hy,hEmpty,measure_empty]
      _ = _ := by
        rw [lintegral_indicator hU,lintegral_const,Measure.restrict_apply_univ,mul_comm]
  have hBound : μ C*ENNReal.ofReal γ ≤ ENNReal.ofReal t := by
    apply (ENNReal.mul_le_mul_iff_left hV₀ hV).1
    simpa only [mul_left_comm,mul_comm,mul_assoc] using hLower.trans hUpper
  have hReal : μ.real C*γ ≤ t := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hγ.le,ENNReal.toReal_ofReal ht,
      Measure.real] using h
  have hTail : μ.real C ≤ (5 : ℝ)^n*t := by
    calc
      _ ≤ t/γ := (le_div_iff₀ hγ).2 hReal
      _ = _ := by
        unfold γ
        rw [div_eq_mul_inv,← inv_pow]
        norm_num
        ring
  have hFive : (5 : ℝ)^n ≤ Real.exp ((n : ℝ)*(5/3)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) five_le_exp_five_thirds _
  have hRsize : (9 : ℝ) ≤ R^2 := by
    nlinarith only [mul_le_mul hR hR (by norm_num : (0 : ℝ) ≤ 3) hRpos.le]
  refine hTail.trans ((mul_le_mul_of_nonneg_right hFive ht).trans ?_)
  unfold t r
  rw [mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hN := mul_le_mul_of_nonneg_right hRsize (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  nlinarith only [hN]

end LevyProbe
