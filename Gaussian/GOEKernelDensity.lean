module

public import Gaussian.GOECompact
public import Gaussian.GOEKernelScale
import TauCeti.Analysis.Matrix.DeterminantBound

/-! Reduce the compact GOE factorial bound to the exact finite even-size kernel identity. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff

namespace LevyProbe

/-- `universalityperturbation3`: the finite even-GOE factorial density in unfolded coordinates,
and the squared determinant formula for the matrix kernel of Tracy–Widom, Section II. -/
def EvenGOEHermiteKernelIdentity : Prop :=
  ∀ (n k : ℕ), 0 < k → k ≤ n → Even n → ∃ r : (Fin k → ℝ) → ℝ,
    Measurable r ∧
    (∀ᵐ a ∂(volume : Measure (Fin k → ℝ)), 0 ≤ r a ∧
      r a ^ 2 = Matrix.det (Matrix.of fun i j : Fin k × Fin 2 =>
        goeHermiteUnfoldedKernel n (a i.1) (a j.1) i.2 j.2)) ∧
    ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      factorialTest (goe n) 0 (semicircleDensity 0) F = ∫ a, F a * r a

/-- `universalityperturbation3`: compact factorial moments follow from the finite kernel identity
and elementary local Hermite estimates. -/
theorem evenGOECompactBound_of_hermiteKernelIdentity (h : EvenGOEHermiteKernelIdentity) :
    EvenGOECompactBound := by
  intro k hk F hF hsupp _
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin k → ℝ)).mp hsupp.isBounded
  let R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  let S := Metric.closedBall (0 : Fin k → ℝ) R
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hF.continuous
  have hM₀ : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_goeHermiteMicroscopicScale_small hR.le)
  let B := goeHermiteUnfoldedKernelBound R
  have hB : 0 ≤ B := by unfold B goeHermiteUnfoldedKernelBound; positivity
  let L := (Nat.factorial (2 * k) : ℝ) * B ^ (2 * k)
  have hL : 0 ≤ L := by unfold L; positivity
  let C := Real.sqrt L
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨(M * C) * volume.real S + (N₀ : ℝ) ^ k * M, ?_⟩
  intro n hn hen
  have hn₀ := hk.trans_le hn
  by_cases hnN : N₀ ≤ n
  · obtain ⟨r, _, hkernel, hr⟩ := h n k hk hn hen
    rw [hr F hF hsupp]
    have hzero (a : Fin k → ℝ) (ha : a ∉ S) : F a * r a = 0 := by
      have hz : F a = 0 := by
        by_contra hnz
        have ht : a ∈ tsupport F := subset_closure hnz
        have hm := hR₀ ht
        apply ha
        exact Metric.closedBall_subset_closedBall (le_max_left _ _) hm
      rw [hz, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    let _ : IsFiniteMeasure ((volume : Measure (Fin k → ℝ)).restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
    have hpoint : ∀ᵐ a ∂(volume : Measure (Fin k → ℝ)).restrict S, ‖F a * r a‖ ≤ M * C := by
      filter_upwards [ae_restrict_mem (μ := volume) hS.measurableSet, ae_restrict_of_ae hkernel] with a ha hdet
      have hnorm : ‖a‖ ≤ R := by simpa only [S, Metric.mem_closedBall, dist_zero_right] using ha
      let K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ :=
        Matrix.of fun i j => goeHermiteUnfoldedKernel n (a i.1) (a j.1) i.2 j.2
      have hrow (i j : Fin k × Fin 2) : ‖K i j‖ ≤ B := by
        apply norm_goeHermiteUnfoldedKernel_le hn₀ hR.le (hN₀ n hnN)
        · simpa only [Real.norm_eq_abs] using (norm_le_pi_norm a i.1).trans hnorm
        · simpa only [Real.norm_eq_abs] using (norm_le_pi_norm a j.1).trans hnorm
      have hbound : ‖K.det‖ ≤ L := by
        have hp := Matrix.norm_det_le_factorial_prod (b := fun _ => B) K hrow
        simpa only [L, Fintype.card_prod, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
          Nat.mul_comm k 2] using hp
      have hrnorm : ‖r a‖ ≤ C := by
        apply (Real.le_sqrt (norm_nonneg _) hL).2
        rw [Real.norm_eq_abs, sq_abs, hdet.2]
        exact (le_abs_self K.det).trans (by simpa only [Real.norm_eq_abs] using hbound)
      rw [norm_mul]
      exact mul_le_mul (hM a) hrnorm (norm_nonneg _) hM₀
    have hnint := norm_integral_le_of_norm_le_const hpoint
    rw [measureReal_restrict_apply_univ, Real.norm_eq_abs] at hnint
    exact ((le_abs_self _).trans hnint).trans (le_add_of_nonneg_right (by positivity))
  · have hnorm := norm_factorialTest_le (goe n) 0 (semicircleDensity 0) hF.continuous.measurable hM
    rw [Real.norm_eq_abs] at hnorm
    have hpow : (n : ℝ) ^ k ≤ (N₀ : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (le_of_lt (lt_of_not_ge hnN))) _
    calc
      _ ≤ (n : ℝ) ^ k * M := (le_abs_self _).trans hnorm
      _ ≤ (N₀ : ℝ) ^ k * M := mul_le_mul_of_nonneg_right hpow hM₀
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (mul_nonneg hM₀ hC) measureReal_nonneg)

/-- `universalityperturbation3`: the finite kernel identity suffices for the all-size compact bound. -/
theorem goeCompactBound_of_hermiteKernelIdentity (h : EvenGOEHermiteKernelIdentity) : GOECompactBound :=
  goeCompactBound_of_even (evenGOECompactBound_of_hermiteKernelIdentity h)

end LevyProbe
