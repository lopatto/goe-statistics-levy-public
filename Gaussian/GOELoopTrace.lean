module

public import Gaussian.GOELoopEntry

/-! The weighted normalized GOE resolvent trace loop identity. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix

namespace LevyProbe

private theorem sum_fill_mul_resolvent {n : ℕ} (w : UpperEntries n) (E η : ℝ)
    (hη : η ≠ 0) :
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    let G := resolventMatrix w E η
    (∑ i, ∑ j, (symmetricFill w i j : ℂ) * G j i) =
      (n : ℂ) + z * Matrix.trace G := by
  intro z G
  let H := Complex.ofRealHom.mapMatrix (symmetricFill w)
  have hShift : H = shiftedMatrix w E η + z • 1 := by
    rw [Matrix.smul_one_eq_diagonal]
    change H = H - Matrix.diagonal (fun _ : Fin n => z) +
      Matrix.diagonal (fun _ : Fin n => z)
    abel
  calc
    _ = Matrix.trace (H * G) := rfl
    _ = _ := by
      have hG : shiftedMatrix w E η * G = 1 := shiftedMatrix_mul_resolvent w E η hη
      rw [hShift, add_mul, Matrix.smul_mul, Matrix.one_mul, hG, Matrix.trace_add, Matrix.trace_one,
        Fintype.card_fin, Matrix.trace_smul, smul_eq_mul]

private theorem sum_resolvent_loop_quadratic {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, ∑ j, (G i i * G j j + G i j * G j i)) =
      Matrix.trace G ^ 2 + Matrix.trace (G * G) := by
  change _ = (∑ i, G i i) ^ 2 + ∑ i, ∑ j, G i j * G j i
  rw [pow_two, Finset.sum_mul_sum]
  simp only [Finset.sum_add_distrib]

/-- The finite-size GOE loop equation for a bounded complex observable with
bounded upper-coordinate derivatives, before normalizing the trace. -/
theorem goe_resolvent_loop_trace {n : ℕ} (hn : 0 < n) (E : ℝ) {η : ℝ} (hη : 0 < η)
    {F : UpperEntries n → ℂ} {D : UpperIndex n → UpperEntries n → ℂ}
    (hF : Measurable F) (hD : ∀ k, Measurable (D k))
    {M M' : ℝ} (hM : ∀ w, ‖F w‖ ≤ M) (hM' : ∀ k w, ‖D k w‖ ≤ M')
    (hDiff : ∀ k w t, HasDerivAt (fun s => F (Function.update w k s))
      (D k (Function.update w k t)) t) :
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    let G (w : UpperEntries n) := resolventMatrix w E η
    (n : ℂ) * (∫ w, ((n : ℂ) + z * Matrix.trace (G w)) * F w ∂goe n) =
      ∫ w, -(Matrix.trace (G w)^2 + Matrix.trace (G w * G w)) * F w +
        ∑ i, ∑ j, (if i = j then 2 else 1) * G w j i * D (upperSiteOfPair i j) w ∂goe n := by
  intro z G
  let L (i j : Fin n) (w : UpperEntries n) := (symmetricFill w i j : ℂ) * G w j i * F w
  let Q (i j : Fin n) (w : UpperEntries n) := G w i i * G w j j + G w i j * G w j i
  let B (i j : Fin n) : ℂ := if i = j then 2 else 1
  let S (i j : Fin n) (w : UpperEntries n) := B i j * G w j i * D (upperSiteOfPair i j) w
  let R (i j : Fin n) (w : UpperEntries n) := -(Q i j w) * F w + S i j w
  let b := η⁻¹
  have hb₀ : 0 ≤ b := inv_nonneg.mpr hη.le
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM'₀ : 0 ≤ M' :=
    (norm_nonneg _).trans (hM' (upperSiteOfPair ⟨0, hn⟩ ⟨0, hn⟩) 0)
  have hg (w : UpperEntries n) (i j : Fin n) : ‖G w i j‖ ≤ b :=
    norm_resolventEntry_le_inv_height w i j E hη
  have hgm (i j : Fin n) : Measurable (fun w => G w i j) :=
    (continuous_resolventEntry i j E η hη.ne').measurable
  have hL (i j : Fin n) : Integrable (L i j) (goe n) := by
    let k := upperSiteOfPair i j
    have hm : Measurable (fun w : UpperEntries n => (w k : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_pi_apply k)
    refine ((integrable_goeCoordinate k).norm.mul_const (b * M)).mono'
      ((hm.mul (hgm j i)).mul hF).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    change ‖(w k : ℂ) * G w j i * F w‖ ≤ ‖w k‖ * (b * M)
    rw [mul_assoc, norm_mul, Complex.norm_real, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hg _ _ _) (hM _) (norm_nonneg _) hb₀)
      (norm_nonneg _)
  have hR (i j : Fin n) : Integrable (R i j) (goe n) := by
    have hQ : Measurable (Q i j) :=
      ((hgm i i).mul (hgm j j)).add ((hgm i j).mul (hgm j i))
    have hS : Measurable (S i j) :=
      ((measurable_const (a := B i j)).mul (hgm j i)).mul (hD _)
    have hB : ‖B i j‖ ≤ 2 := by
      unfold B
      split <;> norm_num
    refine (integrable_const (2 * b^2 * M + 2 * b * M')).mono'
      ((hQ.neg.mul hF).add hS).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    change ‖-(Q i j w) * F w + S i j w‖ ≤ _
    have hprod (a c d e : Fin n) : ‖G w a c * G w d e‖ ≤ b^2 := by
      rw [norm_mul, pow_two]
      exact mul_le_mul (hg _ _ _) (hg _ _ _) (norm_nonneg _) hb₀
    have hQB : ‖Q i j w‖ ≤ 2 * b^2 :=
      (norm_add_le _ _).trans (by linarith only [hprod i i j j, hprod i j j i])
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg]
      exact mul_le_mul hQB (hM w) (norm_nonneg _) (by positivity)
    · change ‖B i j * G w j i * D (upperSiteOfPair i j) w‖ ≤ _
      simp only [norm_mul]
      exact mul_le_mul (mul_le_mul hB (hg _ _ _) (norm_nonneg _) (by positivity))
        (hM' _ _) (norm_nonneg _) (by positivity)
  have hLsum (w : UpperEntries n) :
      (∑ i, ∑ j, L i j w) = ((n : ℂ) + z * Matrix.trace (G w)) * F w := by
    simp only [L, ← Finset.sum_mul]
    rw [sum_fill_mul_resolvent w E η hη.ne']
  have hRsum (w : UpperEntries n) :
      (∑ i, ∑ j, R i j w) = -(Matrix.trace (G w)^2 + Matrix.trace (G w * G w)) * F w +
        ∑ i, ∑ j, S i j w := by
    simp only [R, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [← sum_resolvent_loop_quadratic]
  have hLSums :
      (∫ w, ∑ i, ∑ j, L i j w ∂goe n) = ∑ i, ∑ j, ∫ w, L i j w ∂goe n := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hL i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hL i j)
  have hRSums :
      (∫ w, ∑ i, ∑ j, R i j w ∂goe n) = ∑ i, ∑ j, ∫ w, R i j w ∂goe n := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hR i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hR i j)
  change (n : ℂ) * (∫ w, ((n : ℂ) + z * Matrix.trace (G w)) * F w ∂goe n) =
    ∫ w, -(Matrix.trace (G w)^2 + Matrix.trace (G w * G w)) * F w +
      ∑ i, ∑ j, S i j w ∂goe n
  simp_rw [← hLsum, ← hRsum, hLSums, hRSums, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    goe_resolvent_loop_entry hn i j E hη hF hD hM hM' hDiff

end LevyProbe
