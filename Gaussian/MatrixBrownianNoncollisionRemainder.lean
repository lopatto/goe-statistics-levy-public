module

public import Gaussian.MatrixBrownianNoncollisionExpansion
public import Gaussian.MatrixBrownianNoncollisionLocalization
public import Gaussian.MatrixBrownianNoncollisionStop

/-! Expected small-increment error for the sampled stopped real Dyson log observable. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- The predicted log increment, formed from the linear term and both centered quadratics
in the frame of the left endpoint. -/
def matrixBrownianDysonLogPredictedIncrement {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t₀ s : ℝ≥0) (F : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ)
    (g : ℝ) (ω : Ω) : ℝ :=
  let x := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
  let inc := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
    TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
  let d := ascendingGOEEigenvalue x
  let W := symmetricFill ((orthogonalConjugation (F x)).symm inc)
  (∑ i, (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) *
      (W i i + matrixBrownianDysonQuadraticIncrement B H₀ t₀ s F g i ω)) -
    (4 : ℝ)⁻¹ * (∑ i, ∑ j ∈ Finset.univ.erase i,
      ((d i - d j)⁻¹)^2 * ((W i i - W j j)^2 - 4*(s : ℝ)/(n : ℝ)))

/-- With all sampled increments sufficiently small, the stopped log prediction has an
arbitrarily small L¹ error relative to the elapsed deterministic time. -/
theorem lintegral_abs_matrixBrownianDysonLogRemainder_stopped_good_le {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsPreBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    {R : ℝ} {F : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ}
    (hFrame : ∀ x, orthogonalConjugation (F x) (diagonalEntries (ascendingGOEEigenvalue x)) = x) :
    ∃ b ≥ 1, ∀ {a : ℝ}, 0 < a → ∃ g > 0, ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0,
      ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ m : ℕ,
      let x (j : ℕ) (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t j) ω)
      let inc (j : ℕ) (ω : Ω) := realUpperEntries
        (TauCeti.Probability.matrixBrownian 1 n H₀ B (t (j+1)) ω -
          TauCeti.Probability.matrixBrownian 1 n H₀ B (t j) ω)
      let Good (ω : Ω) (j : ℕ) := x j ω ∈ dysonLogSafeSet n R a
      let L (j : ℕ) (ω : Ω) := clippedDysonLogVandermonde (a/2) b (ascendingGOEEigenvalue (x j ω))
      let Y (j : ℕ) (ω : Ω) :=
        matrixBrownianDysonLogPredictedIncrement B H₀ (t j) (t (j+1) - t j) F g ω
      let A : Set Ω := {ω | ∀ j < m, ‖inc j ω‖ < δ}
      let Error (ω : Ω) := L (dysonGridStopIndex (Good ω) m) ω - L 0 ω -
        ∑ j ∈ Finset.range m, dysonGridActive (Good ω) j * Y j ω
      (∀ ω ∈ A, |Error ω| ≤ ε * ∑ j ∈ Finset.range m, ‖inc j ω‖^2) ∧
      (∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal |Error ω|) ω ∂P) ≤
        ENNReal.ofReal (ε * (((t m : ℝ) - (t 0 : ℝ)) *
          ∑ q : UpperIndex n, (upperGOEVariance 1 q : ℝ))) := by
  classical
  obtain ⟨b, hb, hClip⟩ := exists_dysonLog_clipping_smallIncrement (n := n) (R := R)
  refine ⟨b, hb, ?_⟩
  intro a ha
  let K := dysonLogSafeSet n R a
  have hK : IsCompact K := isCompact_dysonLogSafeSet _ _ _
  have hSimple (x : UpperEntries n) (hx : x ∈ K) := strictMono_ascendingGOEEigenvalue_of_mem_dysonLogSafeSet ha hx
  obtain ⟨g, hg, hGap⟩ := exists_pos_uniform_ascendingGOE_gap hK hSimple
  obtain ⟨δ₁, hδ₁, hClipping⟩ := hClip ha
  refine ⟨g, hg, ?_⟩
  intro ε hε
  obtain ⟨δ₂, hδ₂, hExpansion⟩ :=
    matrixBrownianDysonLogIncrement_localExpansion hK hSimple hFrame hGap hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro t ht m x inc Good L Y A Error
  have hTime (j : ℕ) : t j + (t (j+1) - t j) = t (j+1) :=
    add_tsub_cancel_of_le (ht (Nat.le_succ j))
  have hAdd (j : ℕ) (ω : Ω) : x j ω + inc j ω = x (j+1) ω := by
    funext q
    simp only [Pi.add_apply, x, inc, realUpperEntries, Matrix.sub_apply, Complex.sub_re]
    ring
  have hOne (j : ℕ) (ω : Ω) (hGood : Good ω j) (hi : ‖inc j ω‖ < min δ₁ δ₂) :
      |L (j+1) ω - L j ω - Y j ω| ≤ ε * ‖inc j ω‖^2 := by
    have hC := hClipping (x j ω) hGood (inc j ω) (hi.trans_le (min_le_left _ _))
    rw [hAdd] at hC
    have hExp := hExpansion B H₀ (t j) (t (j+1)-t j) ω hGood (by
      simpa only [hTime] using hi.trans_le (min_le_right _ _))
    have hExp' : |dysonLogVandermonde (ascendingGOEEigenvalue (x (j+1) ω)) -
        dysonLogVandermonde (ascendingGOEEigenvalue (x j ω)) - Y j ω| ≤
        ε * ‖inc j ω‖^2 := by
      simpa only [x, inc, Y, matrixBrownianDysonLogPredictedIncrement, hTime] using hExp
    simpa only [L, hC.1, hC.2] using hExp'
  let S (ω : Ω) := ∑ j ∈ Finset.range m, ‖inc j ω‖^2
  have hS : Integrable S P := integrable_finsetSum _ fun j _ =>
    (integrable_and_integral_sq_norm_matrixBrownian_sub_le hB hInd H₀ (ht (Nat.le_succ j))).1
  have hSnn (ω : Ω) : 0 ≤ S ω := Finset.sum_nonneg fun j _ => sq_nonneg ‖inc j ω‖
  have hPoint (ω : Ω) (hA : ω ∈ A) : |Error ω| ≤ ε * S ω := by
    unfold Error
    rw [← sum_dysonGridStopped_sub (Good ω) (fun j => L j ω) m, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold S
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hPrefix : ∀ k ≤ j, Good ω k
    · rw [dysonGridActive, ite_eq_left hPrefix, one_mul]
      exact hOne j ω (hPrefix j le_rfl) (hA _ (Finset.mem_range.1 hj))
    · rw [dysonGridActive, ite_eq_right hPrefix, zero_mul, abs_zero]
      exact mul_nonneg hε.le (sq_nonneg _)
  refine ⟨hPoint, ?_⟩
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (ε * S ω) ∂P := by
      apply lintegral_mono
      intro ω
      by_cases hA : ω ∈ A
      · rw [indicator_of_mem hA]
        exact ENNReal.ofReal_le_ofReal (hPoint ω hA)
      · rw [indicator_of_notMem hA]
        exact zero_le
    _ = ENNReal.ofReal (ε * ∫ ω, S ω ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hS.const_mul ε)
        (ae_of_all _ fun ω => mul_nonneg hε.le (hSnn ω)), integral_const_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (integral_sum_sq_norm_matrixBrownian_grid_le hB hInd H₀ t ht m) hε.le)

end LevyProbe
