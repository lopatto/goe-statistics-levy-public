module

public import Gaussian.MatrixBrownianDyadicIsometry
public import Gaussian.MatrixBrownianLinearL2Limit

/-! Mean-square limits of dyadic Brownian trace sums controlled by a coarse-grid test modulus. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Rigidity Set
open scoped BigOperators NNReal Topology

namespace LevyProbe

/-- A measurable predictable test with a bounded norm has an integrable squared norm at the
actual Brownian history through the same endpoint. -/
theorem integrable_sq_norm_matrixBrownianPastTest_of_bound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (s : ℝ≥0) {A : MatrixBrownianPast n s → Herm ℝ n} (hA : Measurable A)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ p, ‖A p‖ ≤ C) :
    let past (ω : Ω) (u : Iic s) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
    Integrable (fun ω => ‖A (past ω)‖^2) P := by
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  intro past
  have hp : AEMeasurable past P := measurable_fst.comp_aemeasurable
    (hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ s 0).aemeasurable
  refine (integrable_const (C^2)).mono_nonneg (((hA.norm.pow_const 2).comp_aemeasurable hp).aestronglyMeasurable)
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun ω => ?_)
  exact (sq_le_sq₀ (norm_nonneg _) hC).2 (hBound (past ω))

/-- If the mean squared discrepancy of the tests at every fine node is bounded by a vanishing
coarse-level modulus, the actual shifted dyadic trace sums converge in real `L²`. -/
theorem exists_matrixBrownianDyadicLinearSum_L2_limit_of_modulus {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
    (H₀ : Matrix (Fin n) (Fin n) ℂ) (s T : ℝ≥0)
    {A : ∀ k j, MatrixBrownianPast n (matrixBrownianShiftedDyadicTime s T k j) → Herm ℝ n}
    (hA : ∀ k j, Measurable (A k j)) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ k j p, ‖A k j p‖ ≤ C)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    let t := matrixBrownianShiftedDyadicTime s T
    let past (k j : ℕ) (ω : Ω) (u : Iic (t k j)) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
    let D (k d j : ℕ) (ω : Ω) :=
      matrixBrownianDyadicRefinedTest s T k d (A k) j (past (k+d) j ω) - A (k+d) j (past (k+d) j ω)
    (∀ k d j, j < (2:ℕ)^(k+d) → (∫ ω, ‖D k d j ω‖^2 ∂P) ≤ e k) →
    ∃ (hMem : ∀ k, MemLp (matrixBrownianDyadicLinearSum B H₀ s T k (A k)) 2 P) (Y : Lp ℝ 2 P),
      Tendsto (fun k => (hMem k).toLp (matrixBrownianDyadicLinearSum B H₀ s T k (A k))) atTop (𝓝 Y) := by
  intro t past D hMod
  have hMem (k : ℕ) : MemLp (matrixBrownianDyadicLinearSum B H₀ s T k (A k)) 2 P :=
    memLp_matrixBrownianDyadicLinearSum hB hInd H₀ s T k (hA k) fun j _ =>
      integrable_sq_norm_matrixBrownianPastTest_of_bound hB hInd H₀ (t k j) (hA k j) hC (hBound k j)
  have hInt (k d j : ℕ) : Integrable (fun ω => ‖D k d j ω‖^2) P := by
    let F (p : MatrixBrownianPast n (t (k+d) j)) :=
      matrixBrownianDyadicRefinedTest s T k d (A k) j p - A (k+d) j p
    have hF : Measurable F := (measurable_matrixBrownianDyadicRefinedTest s T k d (hA k) j).sub (hA (k+d) j)
    have hNorm (p : MatrixBrownianPast n (t (k+d) j)) : ‖F p‖ ≤ C+C := by
      have hR : ‖matrixBrownianDyadicRefinedTest s T k d (A k) j p‖ ≤ C := hBound k (j/2^d) _
      exact (norm_sub_le _ _).trans (add_le_add hR (hBound (k+d) j p))
    change Integrable (fun ω => ‖F (past (k+d) j ω)‖^2) P
    exact integrable_sq_norm_matrixBrownianPastTest_of_bound hB hInd H₀ (t (k+d) j)
      (A := F) hF (C := C+C) (add_nonneg hC hC) hNorm
  refine ⟨hMem, ?_⟩
  have he' : Tendsto (fun k => (2*(T : ℝ)/(n : ℝ))*e k) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul (2*(T : ℝ)/(n : ℝ))
  apply exists_tendsto_toLp_two_of_tail_sq_bound hMem he'
  intro k d
  have hIso := integral_sq_matrixBrownianDyadicLinearSum_difference hB hInd H₀ s T k d
    (hA k) (hA (k+d)) (fun j _ => hInt k d j)
  change (∫ ω, (matrixBrownianDyadicLinearSum B H₀ s T k (A k) ω -
      matrixBrownianDyadicLinearSum B H₀ s T (k+d) (A (k+d)) ω)^2 ∂P) =
      (2*((T : ℝ)/(2:ℝ)^(k+d))/(n : ℝ)) *
        ∑ j ∈ Finset.range ((2:ℕ)^(k+d)), ∫ ω, ‖D k d j ω‖^2 ∂P at hIso
  rw [hIso]
  calc
    _ ≤ (2*((T : ℝ)/(2:ℝ)^(k+d))/(n : ℝ)) * ∑ _j ∈ Finset.range ((2:ℕ)^(k+d)), e k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => hMod k d j (Finset.mem_range.1 hj)) (by positivity)
    _ = (2*(T : ℝ)/(n : ℝ))*e k := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      calc
        _ = (2 / (n : ℝ)) * (((T : ℝ) / (2:ℝ)^(k+d)) * (2:ℝ)^(k+d)) * e k := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (by positivity)]; ring

end LevyProbe
