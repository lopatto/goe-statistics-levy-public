module

public import Gaussian.ShortRangePredictableQuadratic
public import Gaussian.MatrixBrownianGridIsometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The centered quadratic mesh errors for predictable comparison weights. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

theorem integral_sq_shortRangeQuadraticGrid_eq {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ (‹MeasurableSpace Ω›)) (variance : ℕ → ℝ≥0)
    (coeff noise : ℕ → Ω → ι → ℝ) (m : ℕ)
    (hCoeff : ∀ j, Measurable[ℱ j] (coeff j)) (hNoise : ∀ j, Measurable[ℱ (j+1)] (noise j))
    (hLaw : ∀ j, HasLaw (noise j) (Measure.pi fun _ : ι => gaussianReal 0 (variance j)) P)
    (hFresh : ∀ j, Indep (ℱ j) (MeasurableSpace.comap (noise j) inferInstance) P) :
    let Y (j : ℕ) (ω : Ω) := weightedCenteredSquare (fun _ => variance j) (coeff j ω) (noise j ω)
    let V (j : ℕ) (ω : Ω) := ∑ i, 2*(coeff j ω i)^2*(variance j:ℝ)^2
    (∀ j < m, Integrable (V j) P) →
    MemLp (fun ω => ∑ j ∈ Finset.range m, Y j ω) 2 P ∧
      (∫ ω, (∑ j ∈ Finset.range m, Y j ω)^2 ∂P) =
        ∑ j ∈ Finset.range m, ∫ ω, V j ω ∂P := by
  intro Y V hV
  have hInd {j : ℕ} {A : Ω → ι → ℝ} (hA : Measurable[ℱ j] A) : IndepFun A (noise j) P := by
    change Indep (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap (noise j) inferInstance) P
    exact indep_of_indep_of_le_left (hFresh j) (measurable_iff_comap_le.mp hA)
  have hStep (j : ℕ) (hj : j < m) : MemLp (Y j) 2 P ∧
      (∫ ω, (Y j ω)^2 ∂P) = ∫ ω, V j ω ∂P :=
    memLp_integral_sq_weightedCenteredSquare_of_indepFun
      ((hCoeff j).mono (ℱ.le j) le_rfl).aemeasurable (hLaw j) (hInd (hCoeff j)) (hV j hj)
  have hCross (j k : ℕ) (hjk : j < k) (_hk : k < m) : (∫ ω, Y j ω*Y k ω ∂P) = 0 := by
    have hY : Measurable[ℱ k] (Y j) := by
      let _ : MeasurableSpace Ω := ℱ k
      exact measurable_weightedCenteredSquare _ ((hCoeff j).mono (ℱ.mono hjk.le) le_rfl)
        ((hNoise j).mono (ℱ.mono hjk) le_rfl)
    let A (ω : Ω) := Y j ω • coeff k ω
    have hA : Measurable[ℱ k] A := hY.smul (hCoeff k)
    have hMean := (weightedCenteredSquare_of_indepFun_moments
      (hA.mono (ℱ.le k) le_rfl).aemeasurable (hLaw k) (hInd hA)).2.1
    simpa only [A,weightedCenteredSquare_smul,Y] using hMean
  refine ⟨?_,?_⟩
  · have h := memLp_finsetSum (Finset.range m) fun j hj => (hStep j (Finset.mem_range.mp hj)).1
    simpa only [Finset.sum_apply] using h
  · rw [integral_sq_finsetSum_of_uncorrelated (fun j hj => (hStep j (Finset.mem_range.mp hj)).1) hCross]
    exact Finset.sum_congr rfl fun j hj => (hStep j (Finset.mem_range.mp hj)).2

/-- Bounded weights give a centered quadratic grid error with mean-square
size at most mesh times elapsed time, even for jointly adapted paths. -/
theorem integral_sq_shortRangeQuadraticGrid_le {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ (‹MeasurableSpace Ω›)) (variance : ℕ → ℝ≥0)
    (coeff noise : ℕ → Ω → ι → ℝ) (m : ℕ) (time : ℕ → ℝ) {C mesh : ℝ}
    (hC : 0 ≤ C) (hStep : ∀ j, (variance j:ℝ) = time (j+1)-time j)
    (hMesh : ∀ j < m, (variance j:ℝ) ≤ mesh)
    (hCoeff : ∀ j, Measurable[ℱ j] (coeff j)) (hNoise : ∀ j, Measurable[ℱ (j+1)] (noise j))
    (hLaw : ∀ j, HasLaw (noise j) (Measure.pi fun _ : ι => gaussianReal 0 (variance j)) P)
    (hFresh : ∀ j, Indep (ℱ j) (MeasurableSpace.comap (noise j) inferInstance) P)
    (hBound : ∀ j < m, ∀ ω i, |coeff j ω i| ≤ C) :
    let Y (j : ℕ) (ω : Ω) := weightedCenteredSquare (fun _ => variance j) (coeff j ω) (noise j ω)
    let S (ω : Ω) := ∑ j ∈ Finset.range m, Y j ω
    MemLp S 2 P ∧ (∫ ω, (S ω)^2 ∂P) ≤ (2*(Fintype.card ι:ℝ)*C^2)*mesh*(time m-time 0) := by
  intro Y S
  let V (j : ℕ) (ω : Ω) := ∑ i, 2*(coeff j ω i)^2*(variance j:ℝ)^2
  let K := 2*(Fintype.card ι:ℝ)*C^2
  have hK : 0 ≤ K := by unfold K; positivity
  have hVnn (j : ℕ) (ω : Ω) : 0 ≤ V j ω := Finset.sum_nonneg fun _ _ => by positivity
  have hVle (j : ℕ) (hj : j < m) (ω : Ω) : V j ω ≤ K*(variance j:ℝ)^2 := by
    unfold V K
    calc
      _ ≤ ∑ _i : ι, 2*C^2*(variance j:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hSq := (sq_le_sq₀ (abs_nonneg (coeff j ω i)) hC).2 (hBound j hj ω i)
        rw [sq_abs] at hSq
        gcongr
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hVI (j : ℕ) (hj : j < m) : Integrable (V j) P := by
    have hGlobal : Measurable (coeff j) := (hCoeff j).mono (ℱ.le j) le_rfl
    have hMeas : Measurable (V j) := Finset.measurable_sum _ fun i _ =>
      ((((measurable_pi_apply i).comp hGlobal).pow_const 2).const_mul 2).mul_const _
    exact (integrable_const (K*(variance j:ℝ)^2)).mono_nonneg hMeas.aestronglyMeasurable
      (ae_of_all _ (hVnn j)) (ae_of_all _ (hVle j hj))
  obtain ⟨hLp,hEq⟩ := integral_sq_shortRangeQuadraticGrid_eq ℱ variance coeff noise m hCoeff hNoise hLaw hFresh hVI
  refine ⟨hLp,?_⟩
  change (∫ ω, (S ω)^2 ∂P) = _ at hEq
  rw [hEq]
  calc
    _ ≤ ∑ j ∈ Finset.range m, K*(variance j:ℝ)^2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      simpa only [integral_const,probReal_univ,one_smul] using
        integral_mono (hVI j (Finset.mem_range.mp hj)) (integrable_const (K*(variance j:ℝ)^2))
          (hVle j (Finset.mem_range.mp hj))
    _ ≤ ∑ j ∈ Finset.range m, K*mesh*(variance j:ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      calc
        _ = K*((variance j:ℝ)*(variance j:ℝ)) := by ring
        _ ≤ K*(mesh*(variance j:ℝ)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hMesh j (Finset.mem_range.mp hj)) (variance j).2) hK
        _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum]; simp only [hStep,Finset.sum_range_sub,K]

end LevyProbe
