module

public import Gaussian.ShortRangeStoppedBrownianGrid
public import Gaussian.ShortRangeWeightedGridError
public import Gaussian.ShortRangeWeightedGridMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Expected weighted energy at the sampled first exit of a bounded-drift process. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ContDiff NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the exponential-weight method on a deterministic grid.
The amplitude and position values are adapted, their increments admit the stated bounded
variation and Brownian decompositions, and the drift inequality is required only on the
safe prefix. This leaves just the expected residual sums for the mesh limit. -/
theorem shortRange_weightedStoppedGrid_expectation_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) (G : ℕ → Set Ω)
    (hG : ∀ j, MeasurableSet[ℱ (t j)] (G j))
    (x f u v A : ℕ → ι → Ω → ℝ)
    (hx : ∀ j i, Measurable[ℱ (t j)] (x j i)) (hf : ∀ j i, Measurable[ℱ (t j)] (f j i))
    (hu : ∀ j < m, ∀ i, Integrable (u j i) P) (hv : ∀ j < m, ∀ i, Integrable (v j i) P)
    (hA : ∀ j < m, ∀ i, AEMeasurable (A j i) P)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (hg₀ : ∀ z, 0 ≤ g z)
    {M K σ : ℝ} (hM : 1 ≤ M) (hK : 0 ≤ K)
    (hgB : ∀ z, |g z| ≤ M) (hg₁ : ∀ z, |deriv g z| ≤ M)
    (hg₂ : ∀ z, |deriv (deriv g) z| ≤ M) (hg₃ : ∀ z, |iteratedDeriv 3 g z| ≤ M)
    (hfB : ∀ j i ω₀, |f j i ω₀| ≤ M) :
    let δ (j : ℕ) := (t (j+1) : ℝ) - t j
    let Δ (j : ℕ) (i : ι) (ω₀ : Ω) := B i (t (j+1)) ω₀ - B i (t j) ω₀
    let E (j : ℕ) (ω₀ : Ω) := ∑ i, g (x j i ω₀) * (f j i ω₀)^2
    let drift (j : ℕ) (ω₀ : Ω) := ∑ i, (2*g (x j i ω₀)*f j i ω₀*u j i ω₀ +
      (f j i ω₀)^2*(deriv g (x j i ω₀)*v j i ω₀ + deriv (deriv g) (x j i ω₀)*σ^2/2))
    let R (j : ℕ) (ω₀ : Ω) := ∑ i, 2*M^3*shortRangeWeightedStepResidual (δ j)
      (f (j+1) i ω₀-f j i ω₀) (u j i ω₀) (σ*Δ j i ω₀) (A j i ω₀) (v j i ω₀)
    (∀ j < m, ∀ i, ∀ᵐ ω₀ ∂P, |f (j+1) i ω₀ - f j i ω₀| ≤ M*δ j) →
    (∀ j < m, ∀ i, ∀ᵐ ω₀ ∂P, |A j i ω₀| ≤ M*δ j) →
    (∀ j < m, ∀ i, ∀ᵐ ω₀ ∂P, x (j+1) i ω₀ - x j i ω₀ = σ*Δ j i ω₀ + A j i ω₀) →
    (∀ j < m, ∀ᵐ ω₀ ∂P, (∀ k ≤ j, ω₀ ∈ G k) → drift j ω₀ ≤ K * E j ω₀) →
    (∫ ω₀, E (dysonGridStopIndex (fun j => ω₀ ∈ G j) m) ω₀ ∂P) ≤
      Real.exp (K*((t m : ℝ)-t 0)) * ((∫ ω₀, E 0 ω₀ ∂P) + ∑ j ∈ Finset.range m, ∫ ω₀, R j ω₀ ∂P) := by
  classical
  intro δ Δ E drift R hFInc hAB hXInc hDrift
  let L (j : ℕ) (i : ι) (ω₀ : Ω) := (f j i ω₀)^2 * deriv g (x j i ω₀) * σ
  let Q (j : ℕ) (i : ι) (ω₀ : Ω) := (f j i ω₀)^2 * deriv (deriv g) (x j i ω₀) * σ^2 / 2
  let X (j : ℕ) (ω₀ : Ω) := ∑ i, (L j i ω₀ * Δ j i ω₀ + Q j i ω₀ * ((Δ j i ω₀)^2 - δ j))
  let C₀ : ℝ := (Fintype.card ι : ℝ)*M^3
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hδ (j : ℕ) : 0 ≤ δ j := sub_nonneg.mpr (by exact_mod_cast ht (Nat.le_succ j))
  have hGc : Continuous g := hg.continuous
  have hG₁ : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hG₂ : Continuous (deriv (deriv g)) :=
    (ContDiff.deriv' (show ContDiff ℝ (2+1) g from hg)).continuous_deriv (by norm_num)
  have hFm (j : ℕ) (i : ι) : Measurable (f j i) := (hf j i).mono (ℱ.le (t j)) le_rfl
  have hEm (j : ℕ) : Measurable (E j) := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact (hGc.measurable.comp ((hx j i).mono (ℱ.le (t j)) le_rfl)).mul ((hFm j i).pow_const 2)
  have hE₀ (j : ℕ) (ω₀ : Ω) : 0 ≤ E j ω₀ := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hg₀ _) (sq_nonneg _)
  have hSq (j : ℕ) (i : ι) (ω₀ : Ω) : (f j i ω₀)^2 ≤ M^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hfB j i ω₀) 2
  have hEB (j : ℕ) (_ : j ≤ m) (ω₀ : Ω) : ‖E j ω₀‖ ≤ C₀ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hE₀ j ω₀)]
    unfold E C₀
    calc
      _ ≤ ∑ _ : ι, M^3 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (mul_le_mul ((le_abs_self _).trans (hgB _)) (hSq j i ω₀) (sq_nonneg _) hM₀).trans_eq (by ring)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
  have hL (j : ℕ) (_ : j < m) (i : ι) : Measurable[ℱ (t j)] (L j i) :=
    (((hf j i).pow_const 2).mul (hG₁.measurable.comp (hx j i))).mul measurable_const
  have hQ (j : ℕ) (_ : j < m) (i : ι) : Measurable[ℱ (t j)] (Q j i) :=
    ((((hf j i).pow_const 2).mul (hG₂.measurable.comp (hx j i))).mul measurable_const).div_const _
  have hLmem (j : ℕ) (hj : j < m) (i : ι) : MemLp (L j i) 2 P := by
    refine MemLp.of_bound ((hL j hj i).mono (ℱ.le (t j)) le_rfl).aestronglyMeasurable
      (M^3* |σ|) (ae_of_all _ fun ω₀ => ?_)
    simp only [L,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (f j i ω₀))]
    have h := mul_le_mul (hSq j i ω₀) (hg₁ (x j i ω₀)) (abs_nonneg _) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by ring)
  have hQmem (j : ℕ) (hj : j < m) (i : ι) : MemLp (Q j i) 2 P := by
    refine MemLp.of_bound ((hQ j hj i).mono (ℱ.le (t j)) le_rfl).aestronglyMeasurable
      (M^3*σ^2/2) (ae_of_all _ fun ω₀ => ?_)
    simp only [Q,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (f j i ω₀)),
      abs_of_nonneg (sq_nonneg σ),abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    have h := mul_le_mul (hSq j i ω₀) (hg₂ (x j i ω₀)) (abs_nonneg _) (sq_nonneg _)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (by norm_num)).trans_eq (by ring)
  have hR (j : ℕ) (hj : j < m) : Integrable (R j) P := by
    refine integrable_finsetSum _ fun i _ => ?_
    have hFi (k : ℕ) : Integrable (f k i) P := Integrable.of_bound (hFm k i).aestronglyMeasurable M
      (ae_of_all _ fun ω₀ => by simpa only [Real.norm_eq_abs] using hfB k i ω₀)
    exact (integrable_shortRangeWeightedStepResidual (hB i).toIsPreBrownianReal (ht (Nat.le_succ j))
      σ (δ j) (fun ω₀ => f (j+1) i ω₀-f j i ω₀) (u j i) (A j i) (v j i)
      ((hFi (j+1)).sub (hFi j)) (hu j hj i) (hv j hj i) (hA j hj i) (hAB j hj i)).const_mul (2*M^3)
  have hR₀ (j : ℕ) (_ : j < m) : 0 ≤ᵐ[P] R j := ae_of_all _ fun ω₀ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (shortRangeWeightedStepResidual_nonneg (hδ j) ..)
  have hStep (j : ℕ) (hj : j < m) : ∀ᵐ ω₀ ∂P, (∀ k ≤ j, ω₀ ∈ G k) →
      E (j+1) ω₀ ≤ (1+K*δ j)*E j ω₀ + X j ω₀ + R j ω₀ := by
    have hFi := ae_all_iff.2 (hFInc j hj)
    have hXi := ae_all_iff.2 (hXInc j hj)
    filter_upwards [hFi,hXi,hDrift j hj] with ω₀ hFi' hXi' hd safe
    have hOne (i : ι) : g (x (j+1) i ω₀)*(f (j+1) i ω₀)^2 ≤ g (x j i ω₀)*(f j i ω₀)^2 +
        (2*g (x j i ω₀)*f j i ω₀*u j i ω₀ + (f j i ω₀)^2*(deriv g (x j i ω₀)*v j i ω₀ +
          deriv (deriv g) (x j i ω₀)*σ^2/2))*δ j +
        (L j i ω₀*Δ j i ω₀ + Q j i ω₀*((Δ j i ω₀)^2-δ j)) +
        2*M^3*shortRangeWeightedStepResidual (δ j) (f (j+1) i ω₀-f j i ω₀) (u j i ω₀) (σ*Δ j i ω₀) (A j i ω₀) (v j i ω₀) := by
      have h := abs_shortRange_weightedItoGridStep_le_uniform hg hM hgB hg₁ hg₂ hg₃
        (f j i ω₀) (f (j+1) i ω₀) (x j i ω₀) (x (j+1) i ω₀) (u j i ω₀) (v j i ω₀)
        (Δ j i ω₀) σ (δ j) (hδ j) (hfB j i ω₀) (hfB (j+1) i ω₀) (hFi' i)
      have hₐ := (le_abs_self _).trans h
      simp only [hXi' i, add_sub_cancel_left] at hₐ
      unfold L Q shortRangeWeightedStepResidual
      linarith only [hₐ]
    have hSum : E (j+1) ω₀ ≤ E j ω₀ + drift j ω₀ * δ j + X j ω₀ + R j ω₀ := by
      simpa only [E,drift,X,R,Finset.sum_add_distrib,← Finset.sum_mul] using
        Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hOne i)
    calc
      _ ≤ E j ω₀ + drift j ω₀ * δ j + X j ω₀ + R j ω₀ := hSum
      _ ≤ E j ω₀ + (K*E j ω₀)*δ j + X j ω₀ + R j ω₀ :=
        add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hd safe) (hδ j))) le_rfl) le_rfl
      _ = _ := by ring
  exact shortRange_stoppedBrownianGrid_expectation_le hB t ht m G hG E hEm hE₀ hEB hK
    L Q hL hQ hLmem hQmem R hR hR₀ hStep

end LevyProbe
