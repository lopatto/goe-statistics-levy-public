module

public import Gaussian.MatrixBrownianRankGrid
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Gaussian aggregation of the finite-grid rank observations. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- Summing independent rows of centered Gaussian observations accumulates their
variances and preserves independence across the column coordinates. -/
theorem map_sum_pi_centeredNormalRows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → ℝ≥0) :
    ((Measure.pi fun j : ι => Measure.pi fun _ : κ => gaussianReal 0 (v j)).map
      (fun p i => ∑ j, p j i)) =
      (Measure.pi fun _ : κ => gaussianReal 0 (∑ j, v j)) := by
  let μ (j : ι) := Measure.pi fun _ : κ => gaussianReal 0 (v j)
  let ν := Measure.pi μ
  let Y (p : ι → κ → ℝ) (i : κ) := ∑ j, p j i
  let X (j : ι) (p : ι → κ → ℝ) : EuclideanSpace ℝ κ := WithLp.toLp 2 (p j)
  have hY : Measurable Y :=
    Measurable.of_eval fun i => Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply i).comp (measurable_pi_apply j)
  have hM (j : ι) : Measurable (X j) :=
    (MeasurableEquiv.toLp 2 (κ → ℝ)).measurable.comp (measurable_pi_apply j)
  have hInd : iIndepFun X ν := by
    exact (iIndepFun_pi (X := fun _ : ι => id) (fun _ => aemeasurable_id)).comp
      (fun _ => WithLp.toLp 2) (fun _ => (MeasurableEquiv.toLp 2 (κ → ℝ)).measurable)
  have hTo : Measurable (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) :=
    (MeasurableEquiv.toLp 2 (κ → ℝ)).measurable
  have hX (j : ι) : ν.map (X j) = (μ j).map (WithLp.toLp 2) := by
    have hEval : Measurable (fun p : ι → κ → ℝ => p j) := measurable_pi_apply j
    calc
      _ = (ν.map (fun p : ι → κ → ℝ => p j)).map (WithLp.toLp 2) :=
        (Measure.map_map hTo hEval).symm
      _ = _ := by rw [(measurePreserving_eval μ j).map_eq]
  have hEq : (WithLp.toLp 2) ∘ Y = fun p => ∑ j, X j p := by
    funext p
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_toLp, WithLp.ofLp_sum]
    funext i
    simp [Y, X, Finset.sum_apply]
  change ν.map Y = Measure.pi (fun _ : κ => gaussianReal 0 (∑ j, v j))
  apply charFun_eq_pi_iff.1
  intro u
  rw [Measure.map_map hTo hY, hEq,
    hInd.charFun_map_fun_sum_eq_prod (fun j => (hM j).aemeasurable)]
  simp_rw [hX, μ, Finset.prod_apply, charFun_pi]
  rw [Finset.prod_comm]
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]

/-- `universalityperturbation2`: the sum of the rank observations over a finite
deterministic grid has independent centered Gaussian coordinates, with variance given
by the sum of the grid-step variances. -/
theorem hasLaw_matrixBrownianRankSum_grid_prefix {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) :
    let v (j : Fin m) : ℝ≥0 :=
      ⟨2 * ↑(t (j.val + 1) - t j.val : ℝ≥0) / (n : ℝ), by positivity⟩
    HasLaw (fun ω (i : Fin n) => ∑ j : Fin m,
      matrixBrownianRankIncrement B H₀ (t j.val) (t (j.val+1)) ω i)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (∑ j, v j)) P := by
  intro v
  let μ (j : Fin m) := Measure.pi fun _ : Fin n => gaussianReal 0 (v j)
  let F (p : Fin m → Fin n → ℝ) (i : Fin n) := ∑ j, p j i
  have hm : Measurable F := Measurable.of_eval fun i =>
    Finset.measurable_sum _ fun j _ => (measurable_pi_apply i).comp (measurable_pi_apply j)
  have hF : HasLaw F (Measure.pi fun _ : Fin n => gaussianReal 0 (∑ j, v j)) (Measure.pi μ) :=
    ⟨hm.aemeasurable, map_sum_pi_centeredNormalRows v⟩
  exact hF.comp (hasLaw_matrixBrownianRankIncrement_grid_prefix hB hInd H₀ t ht m)

end LevyProbe
