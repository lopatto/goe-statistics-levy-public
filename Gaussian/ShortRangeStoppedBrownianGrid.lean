module

public import Gaussian.ShortRangeStoppedGridTransition
public import Gaussian.ShortRangeStoppedGridPredictable
public import Gaussian.ShortRangeStoppedGridEnergy
public import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.BrownianMotion.WeightedQuadraticVariation

/-! Expected first-exit energies with predictable Brownian Taylor coefficients. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: a bounded nonnegative grid energy with predictable Brownian
Taylor terms and the finite-speed drift bound on the safe prefix satisfies the full expected
first-exit estimate. The linear and centered square terms contribute zero after stopping. -/
theorem shortRange_stoppedBrownianGrid_expectation_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) (G : ℕ → Set Ω)
    (hG : ∀ j, MeasurableSet[ℱ (t j)] (G j))
    (F : ℕ → Ω → ℝ) (hF : ∀ j, Measurable (F j)) (hF₀ : ∀ j ω, 0 ≤ F j ω)
    {M K : ℝ} (hCap : ∀ j ≤ m, ∀ ω, ‖F j ω‖ ≤ M) (hK : 0 ≤ K)
    (A H : ℕ → ι → Ω → ℝ)
    (hA : ∀ j < m, ∀ i, Measurable[ℱ (t j)] (A j i))
    (hH : ∀ j < m, ∀ i, Measurable[ℱ (t j)] (H j i))
    (hA₂ : ∀ j < m, ∀ i, MemLp (A j i) 2 P) (hH₂ : ∀ j < m, ∀ i, MemLp (H j i) 2 P)
    (R : ℕ → Ω → ℝ) (hR : ∀ j < m, Integrable (R j) P) (hR₀ : ∀ j < m, 0 ≤ᵐ[P] R j) :
    let δ (j : ℕ) := (t (j+1) : ℝ) - t j
    let Δ (j : ℕ) (i : ι) (ω : Ω) := B i (t (j+1)) ω - B i (t j) ω
    let noise (j : ℕ) (ω : Ω) := ∑ i, (A j i ω * Δ j i ω + H j i ω * ((Δ j i ω)^2 - δ j))
    (∀ j < m, ∀ᵐ ω ∂P, (∀ k ≤ j, ω ∈ G k) →
      F (j+1) ω ≤ (1 + K * δ j) * F j ω + noise j ω + R j ω) →
    (∫ ω, F (dysonGridStopIndex (fun j => ω ∈ G j) m) ω ∂P) ≤
      Real.exp (K * ((t m : ℝ) - t 0)) * ((∫ ω, F 0 ω ∂P) + ∑ j ∈ Finset.range m, ∫ ω, R j ω ∂P) := by
  classical
  intro δ Δ noise hStep
  let τ (ω : Ω) := dysonGridStopIndex (fun j => ω ∈ G j) m
  let Fstop (j : ℕ) (ω : Ω) := F (min j (τ ω)) ω
  let a (j : ℕ) (ω : Ω) := dysonGridActive (fun k => ω ∈ G k) j
  let L (j : ℕ) (i : ι) (ω : Ω) := (a j ω * A j i ω) * Δ j i ω
  let Q (j : ℕ) (i : ι) (ω : Ω) := (a j ω * H j i ω) * ((Δ j i ω)^2 - δ j)
  let X (j : ℕ) (ω : Ω) := ∑ i, (L j i ω + Q j i ω)
  have hτle (ω : Ω) : τ ω ≤ m := dysonGridStopIndex_le _ _
  have hFstop (j : ℕ) : Measurable (Fstop j) := measurable_dysonGridStoppedValue G
    (fun k => ℱ.le (t k) (G k) (hG k)) m j F hF
  have hFint (j : ℕ) (_ : j ≤ m) : Integrable (Fstop j) P := Integrable.of_bound
    (hFstop j).aestronglyMeasurable M (ae_of_all _ fun ω => hCap _ ((min_le_right ..).trans (hτle ω)) ω)
  have hLn (j : ℕ) (hj : j < m) (i : ι) : Integrable (L j i) P ∧ (∫ ω, L j i ω ∂P) = 0 := by
    obtain ⟨hM,hLp⟩ := measurable_memLp_dysonGridActive_mul ht G hG j (A j i) (hA j hj i) (hA₂ j hj i)
    exact ⟨((hB i).memLp_mul_sub (ht (Nat.le_succ j)) hM.stronglyMeasurable hLp).integrable (by norm_num),
      (hB i).integral_mul_sub_eq_zero (ht (Nat.le_succ j)) hM.stronglyMeasurable⟩
  have hQn (j : ℕ) (hj : j < m) (i : ι) : Integrable (Q j i) P ∧ (∫ ω, Q j i ω ∂P) = 0 := by
    obtain ⟨hM,hLp⟩ := measurable_memLp_dysonGridActive_mul ht G hG j (H j i) (hH j hj i) (hH₂ j hj i)
    exact ⟨((hB i).memLp_mul_sq_sub_sub (ht (Nat.le_succ j)) hM hLp).integrable (by norm_num),
      (hB i).integral_mul_sq_sub_sub_eq_zero (ht (Nat.le_succ j)) hM⟩
  have hXInt (j : ℕ) (hj : j < m) : Integrable (X j) P := by
    apply integrable_finsetSum
    intro i _
    exact (hLn j hj i).1.add (hQn j hj i).1
  have hXZero (j : ℕ) (hj : j < m) : (∫ ω, X j ω ∂P) = 0 := by
    unfold X
    have hi (i : ι) : Integrable (fun ω => L j i ω + Q j i ω) P :=
      (hLn j hj i).1.add (hQn j hj i).1
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_add (hLn j hj i).1 (hQn j hj i).1, (hLn j hj i).2, (hQn j hj i).2, add_zero]
  have hX (j : ℕ) (ω : Ω) : X j ω = a j ω * noise j ω := by
    rw [show noise j ω = ∑ i, (A j i ω * Δ j i ω + H j i ω * ((Δ j i ω)^2 - δ j)) by rfl,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [L,Q]
    ring
  have hStop (j : ℕ) (hj : j < m) : ∀ᵐ ω ∂P,
      Fstop (j+1) ω ≤ (1 + K * δ j) * Fstop j ω + X j ω + R j ω := by
    have hd : 0 ≤ δ j := sub_nonneg.mpr (by exact_mod_cast ht (Nat.le_succ j))
    simpa only [Fstop,τ,hX,a] using
      shortRange_stoppedGrid_step_le G m F (noise j) (R j) hj (mul_nonneg hK hd) hF₀ (hR₀ j hj) (hStep j hj)
  have hTime : Monotone (fun j => (t j : ℝ)) := by
    intro i j hij
    exact_mod_cast ht hij
  have he := shortRange_stoppedGrid_expectation_le hTime hK Fstop X R hFint
    (fun j _ => ae_of_all _ fun ω => hF₀ _ _) hXInt hXZero hR hR₀ hStop
  simpa only [Fstop, min_eq_right (hτle _), Nat.zero_min, τ] using he

end LevyProbe
