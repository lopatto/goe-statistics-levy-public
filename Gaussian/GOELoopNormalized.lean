module

public import Gaussian.GOELoopTrace

/-! The finite-size GOE loop equation with the normalized Stieltjes transform. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix

namespace LevyProbe

/-- The normalized trace of the square of a resolvent. -/
def normalizedResolventSquareTrace {n : ℕ} (w : UpperEntries n) (E η : ℝ) : ℂ :=
  let G := resolventMatrix w E η
  Matrix.trace (G * G) / (n : ℂ)

/-- The term where the weighted GOE loop derivative acts on the test. -/
def goeResolventLoopResponse {n : ℕ} (D : UpperIndex n → UpperEntries n → ℂ)
    (w : UpperEntries n) (E η : ℝ) : ℂ :=
  ∑ i, ∑ j, (if i = j then 2 else 1) * resolventMatrix w E η j i * D (upperSiteOfPair i j) w

/-- The exact weighted GOE equation with the normalization of the empirical
Stieltjes transform and the matrix-derivative correction. -/
theorem integral_goe_resolvent_loop_normalized {n : ℕ} (hn : 0 < n) (E : ℝ) {η : ℝ} (hη : 0 < η)
    {W : UpperEntries n → ℂ} {D : UpperIndex n → UpperEntries n → ℂ}
    (hW : Measurable W) (hD : ∀ k, Measurable (D k))
    {M M' : ℝ} (hM : ∀ w, ‖W w‖ ≤ M) (hM' : ∀ k w, ‖D k w‖ ≤ M')
    (hDiff : ∀ k w t, HasDerivAt (fun s => W (Function.update w k s))
      (D k (Function.update w k t)) t) :
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    let m (w : UpperEntries n) := traceResolvent w E η
    (∫ w, (1 + z * m w + m w ^ 2 + (n : ℂ)⁻¹ * normalizedResolventSquareTrace w E η) * W w ∂goe n) =
      ((n : ℂ)^2)⁻¹ * ∫ w, goeResolventLoopResponse D w E η ∂goe n := by
  intro z m
  let G (w : UpperEntries n) := resolventMatrix w E η
  let T (w : UpperEntries n) := Matrix.trace (G w)
  let J (w : UpperEntries n) := Matrix.trace (G w * G w)
  let L (w : UpperEntries n) := ((n : ℂ) + z * T w) * W w
  let Q (w : UpperEntries n) := (T w ^ 2 + J w) * W w
  let S (w : UpperEntries n) := goeResolventLoopResponse D w E η
  let b := η⁻¹
  let N : ℝ := n
  have hN₀ : 0 ≤ N := Nat.cast_nonneg _
  have hB₀ : 0 ≤ b := inv_nonneg.mpr hη.le
  have hM'₀ : 0 ≤ M' :=
    (norm_nonneg _).trans (hM' (upperSiteOfPair ⟨0, hn⟩ ⟨0, hn⟩) 0)
  have hG (w : UpperEntries n) (i j : Fin n) : ‖G w i j‖ ≤ b :=
    norm_resolventEntry_le_inv_height w i j E hη
  have hGm (i j : Fin n) : Measurable (fun w => G w i j) :=
    (continuous_resolventEntry i j E η hη.ne').measurable
  have hTm : Measurable T :=
    Finset.measurable_sum _ (fun i _ => hGm i i)
  have hJm : Measurable J := by
    change Measurable (fun w => ∑ i, ∑ j, G w i j * G w j i)
    exact Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ fun j _ => (hGm i j).mul (hGm j i))
  have hT (w : UpperEntries n) : ‖T w‖ ≤ N * b := by
    change ‖∑ i, G w i i‖ ≤ _
    calc
      _ ≤ ∑ i, ‖G w i i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun i _ => hG w i i
      _ = _ := by simp [N]
  have hJ (w : UpperEntries n) : ‖J w‖ ≤ N * (N * (b * b)) := by
    change ‖∑ i, ∑ j, G w i j * G w j i‖ ≤ _
    calc
      _ ≤ ∑ i, ‖∑ j, G w i j * G w j i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, N * (b * b) := by
        refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
        have hp (j : Fin n) : ‖G w i j * G w j i‖ ≤ b * b := by
          rw [norm_mul]
          exact mul_le_mul (hG w i j) (hG w j i) (norm_nonneg _) hB₀
        exact (Finset.sum_le_sum (fun j _ => hp j)).trans_eq (by simp [N])
      _ = _ := by simp [N]
  have hLI : Integrable L (goe n) := by
    refine (integrable_const ((N + ‖z‖ * (N * b)) * M)).mono'
      (((measurable_const (a := (n : ℂ))).add (hTm.const_mul z)).mul hW).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    change ‖((n : ℂ) + z * T w) * W w‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul _ (hM w) (norm_nonneg _) (by positivity)
    exact (norm_add_le _ _).trans (by
      rw [Complex.norm_natCast, norm_mul]
      exact add_le_add (show (n : ℝ) ≤ N from le_rfl)
        (mul_le_mul_of_nonneg_left (hT w) (norm_nonneg _)))
  have hQI : Integrable Q (goe n) := by
    refine (integrable_const (((N * b)^2 + N * (N * (b * b))) * M)).mono'
      (((hTm.pow_const 2).add hJm).mul hW).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    change ‖(T w ^ 2 + J w) * W w‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul _ (hM w) (norm_nonneg _) (by positivity)
    exact (norm_add_le _ _).trans (by
      rw [norm_pow]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hT w) 2) (hJ w))
  have hSI : Integrable S (goe n) := by
    have hp (i j : Fin n) : Integrable (fun w : UpperEntries n =>
        (if i = j then (2 : ℂ) else 1) * G w j i * D (upperSiteOfPair i j) w) (goe n) := by
      let C : ℂ := if i = j then 2 else 1
      have hC : ‖C‖ ≤ 2 := by
        unfold C
        split <;> norm_num
      refine (integrable_const (2 * b * M')).mono'
        (((hGm j i).const_mul C).mul (hD (upperSiteOfPair i j))).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      change ‖C * G w j i * D (upperSiteOfPair i j) w‖ ≤ _
      simp only [norm_mul]
      exact mul_le_mul (mul_le_mul hC (hG w j i) (norm_nonneg _) (by norm_num))
        (hM' _ _) (norm_nonneg _) (by positivity)
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hp i j)
  have hLoop := goe_resolvent_loop_trace hn E hη hW hD hM hM' hDiff
  change (n : ℂ) * (∫ w, L w ∂goe n) =
    ∫ w, -(T w ^ 2 + J w) * W w + S w ∂goe n at hLoop
  have hNeg (w : UpperEntries n) : -(T w ^ 2 + J w) * W w = -(Q w) := by
    rw [neg_mul]
  simp_rw [hNeg] at hLoop
  have hNegQI : Integrable (fun w => -(Q w)) (goe n) := hQI.neg
  rw [integral_add hNegQI hSI, integral_neg] at hLoop
  have hN : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN2 : (n : ℂ)^2 ≠ 0 := pow_ne_zero 2 hN
  apply (eq_inv_mul_iff_mul_eq₀ hN2).2
  rw [← integral_const_mul]
  have hClear (w : UpperEntries n) :
      (n : ℂ)^2 * ((1 + z * m w + m w ^ 2 +
          (n : ℂ)⁻¹ * normalizedResolventSquareTrace w E η) * W w) =
        (n : ℂ) * L w + Q w := by
    change _ * ((1 + z * (T w / (n : ℂ)) + (T w / (n : ℂ))^2 +
      (n : ℂ)⁻¹ * (J w / (n : ℂ))) * W w) = _
    dsimp only [L, Q]
    field_simp [hN]
    ring
  simp_rw [hClear]
  rw [integral_add (hLI.const_mul _) hQI, integral_const_mul, hLoop]
  ring

end LevyProbe
