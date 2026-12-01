module

public import Gaussian.DysonLogTaylor

/-! Composition estimates for the logarithmic gaps and the matrix eigenvalue perturbation. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

private theorem abs_coordinate_sub_le {n : ℕ} (u : Fin n → ℝ) (i j : Fin n) :
    |u i - u j| ≤ 2 * ‖u‖ := by
  have hi := norm_le_pi_norm u i
  have hj := norm_le_pi_norm u j
  refine (abs_sub_le (u i) 0 (u j)).trans ?_
  rw [sub_zero, zero_sub, abs_neg]
  exact (add_le_add hi hj).trans_eq (by ring)

/-- The ordered sum of the squared relative gap differences is a quadratic form with this
uniform difference bound on a separated spectrum. -/
theorem abs_dysonGapSquare_sub_le {n : ℕ} {d : Fin n → ℝ} (u v : Fin n → ℝ)
    {g : ℝ} (hg : 0 < g) (hGap : ∀ i j, i ≠ j → g ≤ |d i - d j|) :
    |(∑ i, ∑ j, ((u i - u j) / (d i - d j))^2) -
      (∑ i, ∑ j, ((v i - v j) / (d i - d j))^2)| ≤
      (n : ℝ)^2 * ((2 * ‖u - v‖ / g) * (2 * (‖u‖ + ‖v‖) / g)) := by
  let A (w : Fin n → ℝ) (i j : Fin n) := (w i - w j) / (d i - d j)
  let C := (2 * ‖u - v‖ / g) * (2 * (‖u‖ + ‖v‖) / g)
  have hBound (w : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
      |A w i j| ≤ 2 * ‖w‖ / g := by
    unfold A
    rw [abs_div]
    exact (div_le_div_of_nonneg_right (abs_coordinate_sub_le w i j)
      (hg.le.trans (hGap i j hij))).trans
      (div_le_div_of_nonneg_left (by positivity) hg (hGap i j hij))
  have hTerm (i j : Fin n) : |A u i j ^ 2 - A v i j ^ 2| ≤ C := by
    by_cases hij : i = j
    · subst j
      simp [A]
      unfold C
      positivity
    have hDiff : A u i j - A v i j = A (u-v) i j := by
      unfold A
      rw [← sub_div]
      congr 1
      simp only [Pi.sub_apply]
      ring
    have hSum : |A u i j + A v i j| ≤ 2 * (‖u‖ + ‖v‖) / g := by
      refine (abs_add_le _ _).trans ((add_le_add (hBound u hij) (hBound v hij)).trans_eq ?_)
      ring
    rw [show A u i j ^ 2 - A v i j ^ 2 = (A u i j - A v i j) * (A u i j + A v i j) by ring,
      abs_mul, hDiff]
    exact mul_le_mul (hBound (u-v) hij) hSum (abs_nonneg _) (by positivity)
  change |(∑ i, ∑ j, A u i j ^ 2) - (∑ i, ∑ j, A v i j ^ 2)| ≤ (n : ℝ)^2 * C
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, |A u i j ^ 2 - A v i j ^ 2| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, C :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hTerm i j
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]

private theorem abs_dysonInverseGap_row_le {n : ℕ} {d : Fin n → ℝ} {g : ℝ}
    (hg : 0 < g) (hGap : ∀ i j, i ≠ j → g ≤ |d i - d j|) (i : Fin n) :
    |∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹| ≤ (n : ℝ) * g⁻¹ := by
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, |(d i - d j)⁻¹| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, g⁻¹ := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [abs_inv]
      exact inv_anti₀ hg (hGap i j (Finset.ne_of_mem_erase hj).symm)
    _ ≤ ∑ _j : Fin n, g⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun j _ _ => inv_nonneg.mpr hg.le
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The logarithmic remainder after inserting a first- and second-order eigenvalue expansion.
The quadratic logarithmic term uses the first-order eigenvalue increment only. -/
theorem abs_dysonLogVandermonde_composedRemainder_le {n : ℕ}
    {d : Fin n → ℝ} (h v a : Fin n → ℝ) {g e : ℝ}
    (hg : 0 < g) (hGap : ∀ i j, i ≠ j → g ≤ |d i - d j|)
    (hSmall : ‖h‖ ≤ g / 4) (hErr : ∀ i, |h i - (v i + a i)| ≤ e) :
    |dysonLogVandermonde (d+h) - dysonLogVandermonde d -
        (∑ i, (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) * (v i + a i)) +
        (4 : ℝ)⁻¹ * (∑ i, ∑ j, ((v i - v j) / (d i - d j))^2)| ≤
      (n : ℝ)^2 * (2 / g)^3 * ‖h‖^3 + (n : ℝ)^2 * g⁻¹ * e +
        (4 : ℝ)⁻¹ * ((n : ℝ)^2 * ((2 * ‖h - v‖ / g) * (2 * (‖h‖ + ‖v‖) / g))) := by
  let L (u : Fin n → ℝ) := ∑ i, (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) * u i
  let Q (u : Fin n → ℝ) := ∑ i, ∑ j, ((u i - u j) / (d i - d j))^2
  let E := dysonLogVandermonde (d+h) - dysonLogVandermonde d
  have hTaylor : |E - L h + (4 : ℝ)⁻¹ * Q h| ≤ (n : ℝ)^2 * (2/g)^3 * ‖h‖^3 := by
    simpa only [half_sum_dysonLog_gap_direction] using
      abs_dysonLogVandermonde_sub_second_order_le hg hGap hSmall
  have hLinear : |L h - L (v+a)| ≤ (n : ℝ)^2 * g⁻¹ * e := by
    unfold L
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |(∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) * h i -
          (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) * (v+a) i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ((n : ℝ) * g⁻¹) * e := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (abs_dysonInverseGap_row_le hg hGap i) (hErr i)
          (abs_nonneg _) (by positivity)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hQuad := abs_dysonGapSquare_sub_le v h hg hGap
  have hQuad' : |Q v - Q h| ≤ (n : ℝ)^2 * ((2 * ‖h-v‖ / g) * (2 * (‖h‖ + ‖v‖) / g)) := by
    simpa only [Q, norm_sub_rev v h, add_comm ‖v‖ ‖h‖] using hQuad
  change |E - L (v+a) + (4 : ℝ)⁻¹ * Q v| ≤ _
  rw [show E - L (v+a) + (4 : ℝ)⁻¹ * Q v =
    (E - L h + (4 : ℝ)⁻¹ * Q h) + (L h - L (v+a)) +
      (4 : ℝ)⁻¹ * (Q v - Q h) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hTaylor hLinear)) ?_)
  rw [abs_mul, abs_of_pos (by norm_num : 0 < (4 : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left hQuad' (by norm_num)

end LevyProbe
