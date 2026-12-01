module

public import Gaussian.ShiftGaussianIBP
public import Comparison.SiteDerivatives
public import Comparison.ResolventHeight
public import Local.Resolvent

/-! Entrywise weighted GOE resolvent identities for the mesoscopic loop equation. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LevyProbe

/-- The upper coordinate of a possibly lower-triangular matrix entry. -/
def upperSiteOfPair {n : ℕ} (i j : Fin n) : UpperIndex n :=
  ⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩

private theorem addAtSite_update_zero {n : ℕ} (w : UpperEntries n) (k : UpperIndex n) (t : ℝ) :
    addAtSite (Function.update w k 0) k t = Function.update w k t := by
  funext l
  by_cases hl : l = k <;> simp [addAtSite, hl]

private theorem upperSiteOfPair_diag_iff {n : ℕ} (i j : Fin n) :
    (upperSiteOfPair i j).val.1 = (upperSiteOfPair i j).val.2 ↔ i = j := by
  rcases le_total i j with h | h
  · simp [upperSiteOfPair, min_eq_left h, max_eq_right h]
  · simp [upperSiteOfPair, min_eq_right h, max_eq_left h, eq_comm]

/-- The normalized GOE upper coordinates have finite first moments. -/
theorem integrable_goeCoordinate {n : ℕ} (k : UpperIndex n) :
    Integrable (fun w => w k) (goe n) := by
  let ν (l : UpperIndex n) := gaussianReal 0 (goeCoordinateVariance l)
  let _ : ∀ l, IsProbabilityMeasure (ν l) := fun _ => by dsimp [ν]; infer_instance
  change Integrable (fun (w : UpperEntries n) => w k) (Measure.pi ν)
  exact (measurePreserving_eval (μ := ν) k).integrable_comp_of_integrable
    (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))

private theorem hasDerivAt_resolventEntry_update_pair {n : ℕ} (w : UpperEntries n)
    (i j : Fin n) (E η : ℝ) (hη : η ≠ 0) (t : ℝ) :
    let k := upperSiteOfPair i j
    let G := resolventMatrix (Function.update w k t) E η
    HasDerivAt (fun s => resolventEntry (Function.update w k s) j i E η)
      (-(if i = j then G i i * G i i else G i i * G j j + G i j * G j i)) t := by
  intro k G
  have h := hasDerivAt_resolventEntry_addAtSite (Function.update w k 0) k j i E η hη t
  simp only [addAtSite_update_zero] at h
  refine h.congr_deriv ?_
  change -(G * siteMatrix k * G) j i = _
  rw [mul_siteMatrix_mul_apply]
  have hdiag : k.val.1 = k.val.2 ↔ i = j := upperSiteOfPair_diag_iff i j
  simp only [hdiag]
  have hsym : G i j = G j i :=
    resolventEntry_symmetric (Function.update w k t) i j E η
  change -(G j (min i j) * G (max i j) i +
    if i = j then 0 else G j (max i j) * G (min i j) i) = _
  by_cases hij : i = j
  · subst j
    simp
  · rcases le_total i j with hi | hj
    · simp only [hij, if_false, min_eq_left hi, max_eq_right hi, hsym]
      ring
    · simp only [hij, if_false, min_eq_right hj, max_eq_left hj, hsym]
      ring

/-- The coordinate multiplier and the Gaussian test derivative in the exact
GOE loop equation, written for a single ordered matrix entry. -/
theorem goe_resolvent_loop_entry {n : ℕ} (hn : 0 < n) (i j : Fin n) (E : ℝ)
    {η : ℝ} (hη : 0 < η) {F : UpperEntries n → ℂ} {D : UpperIndex n → UpperEntries n → ℂ}
    (hF : Measurable F) (hD : ∀ k, Measurable (D k))
    {M M' : ℝ} (hM : ∀ w, ‖F w‖ ≤ M) (hM' : ∀ k w, ‖D k w‖ ≤ M')
    (hDiff : ∀ k w t, HasDerivAt (fun s => F (Function.update w k s))
      (D k (Function.update w k t)) t) :
    let G (w : UpperEntries n) := resolventMatrix w E η
    (n : ℂ) * (∫ w, (symmetricFill w i j : ℂ) * G w j i * F w ∂goe n) =
      ∫ w, -(G w i i * G w j j + G w i j * G w j i) * F w +
        (if i = j then 2 else 1) * G w j i * D (upperSiteOfPair i j) w ∂goe n := by
  intro G
  let k := upperSiteOfPair i j
  let d (w : UpperEntries n) : ℂ :=
    -(if i = j then G w i i * G w i i else G w i i * G w j j + G w i j * G w j i)
  let g (w : UpperEntries n) := G w j i * F w
  let g' (w : UpperEntries n) := d w * F w + G w j i * D k w
  let B := η⁻¹
  have hB (w : UpperEntries n) (a b : Fin n) : ‖G w a b‖ ≤ B :=
    norm_resolventEntry_le_inv_height w a b E hη
  have hBm (a b : Fin n) : Measurable (fun w => G w a b) :=
    (continuous_resolventEntry a b E η hη.ne').measurable
  have hdm : Measurable d := by
    unfold d
    split
    · exact ((hBm i i).mul (hBm i i)).neg
    · exact (((hBm i i).mul (hBm j j)).add ((hBm i j).mul (hBm j i))).neg
  have hg : Measurable g := (hBm j i).mul hF
  have hg' : Measurable g' := (hdm.mul hF).add ((hBm j i).mul (hD k))
  have hBound (w : UpperEntries n) : ‖g w‖ ≤ B * M := by
    change ‖G w j i * F w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hB _ _ _) (hM _) (norm_nonneg _) ((norm_nonneg _).trans (hB w j i))
  have hBound' (w : UpperEntries n) : ‖g' w‖ ≤ 2 * B^2 * M + B * M' := by
    have hB₀ : 0 ≤ B := inv_nonneg.mpr hη.le
    have hprod (a b c e : Fin n) : ‖G w a b * G w c e‖ ≤ B^2 := by
      rw [norm_mul, pow_two]
      exact mul_le_mul (hB _ _ _) (hB _ _ _) (norm_nonneg _) hB₀
    have hd : ‖d w‖ ≤ 2 * B^2 := by
      change ‖-(if i = j then _ else _)‖ ≤ _
      rw [norm_neg]
      split
      · exact (hprod i i i i).trans (by nlinarith only [sq_nonneg B])
      · calc
          _ ≤ ‖G w i i * G w j j‖ + ‖G w i j * G w j i‖ := norm_add_le _ _
          _ ≤ _ := by linarith only [hprod i i j j, hprod i j j i]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul hd (hM _) (norm_nonneg _) (by positivity)
    · rw [norm_mul]
      exact mul_le_mul (hB _ _ _) (hM' _ _) (norm_nonneg _) hB₀
  have hgDiff (w : UpperEntries n) (t : ℝ) :
      HasDerivAt (fun s => g (Function.update w k s)) (g' (Function.update w k t)) t :=
    (hasDerivAt_resolventEntry_update_pair w i j E η hη.ne' t).fun_mul (hDiff k w t)
  have hIBP := integral_mul_goe_coordinate_complex hn k hg hg' hBound hBound' hgDiff
  have hvar : (n : ℂ) * ((goeCoordinateVariance k : ℝ) : ℂ) =
      (if i = j then 2 else 1) := by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    change (n : ℂ) * (((if k.val.1 = k.val.2 then 2 else 1) / (n : ℝ) : ℝ) : ℂ) = _
    have hdiag : k.val.1 = k.val.2 ↔ i = j := upperSiteOfPair_diag_iff i j
    simp only [hdiag]
    split <;> push_cast <;> field_simp
  calc
    _ = (n : ℂ) * (∫ w, (w k : ℂ) * g w ∂goe n) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with w
      change (w k : ℂ) * G w j i * F w = (w k : ℂ) * (G w j i * F w)
      rw [mul_assoc]
    _ = ∫ w, (if i = j then 2 else 1) * g' w ∂goe n := by
      rw [hIBP, ← mul_assoc, hvar, integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with w
      dsimp only [g', d]
      by_cases hij : i = j
      · subst j
        simp only [if_true]
        ring
      · simp only [hij, if_false]
        ring

end LevyProbe
