module

public import EntryLaw.SmallAlphaFixedHeightRows
public import EntryLaw.SmallAlphaFixedHeightWard

/-! Native a priori moment hypotheses at every fixed positive height. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The two one-site moment inputs hold uniformly at positive fixed height on a
bounded region, independently of any infinite-tree identification. -/
theorem exists_removedLaw_fixedHeightMoments {α a H : ℝ} (hα : α ∈ Ioo 0 2)
    (ha : 0 < a) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ ε : ℝ, ε ∈ Ioc (0:ℝ) 1 ∧ ∀ {n : ℕ} (i : Fin n) (E η : ℝ),
      a ≤ η → ‖(E:ℂ)+(η:ℂ)*Complex.I‖ ≤ H →
      let P := removedLawAtCutoff p law n
      ε ≤ (∫ x, ((diagonalResolvent x i E η).im)^(α/2) ∂P) ∧
      (∫ x, ‖diagonalResolvent x i E η‖^2 ∂P) ≤ ε⁻¹ := by
  obtain ⟨R,hR,hRows⟩ := exists_removedLaw_rowSquares_bound hα p law
  let P₀ := 2*(R+H^2)
  have hP₀ : 0 < P₀ := mul_pos zero_lt_two (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hR) (sq_nonneg _))
  let m := (a/P₀)^(α/2)
  have hm : 0 < m := Real.rpow_pos_of_pos (div_pos ha hP₀) _
  let ε := min 1 (min (m/2) (a^2))
  have hε : 0 < ε := lt_min zero_lt_one (lt_min (half_pos hm) (sq_pos_of_pos ha))
  have hεm : ε ≤ m/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεa : ε ≤ a^2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,⟨hε,min_le_left _ _⟩,?_⟩
  intro n i E η hη hZ P
  have hη₀ := ha.trans_le hη
  let G : Set (UpperEntries n) := {x | (∑ j : Fin n, (x (rowUpperIndex i j))^2) ≤ R}
  let F (x : UpperEntries n) := ((diagonalResolvent x i E η).im)^(α/2)
  let D (x : UpperEntries n) := ‖diagonalResolvent x i E η‖^2
  let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
  have hG : MeasurableSet G := measurableSet_le
    (Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply (rowUpperIndex i j)).pow_const 2) measurable_const
  have hCap (x : UpperEntries n) : ‖diagonalResolvent x i E η‖ ≤ a⁻¹ := by
    have h := norm_diagonalResolvent_le_inv x i E η hη₀
    exact h.trans (by simpa only [one_div] using one_div_le_one_div_of_le ha hη)
  have hLo (x : UpperEntries n) (hx : x ∈ G) : a/P₀ ≤ (diagonalResolvent x i E η).im := by
    have hI := diagonalResolvent_im_pos x i E η hη₀
    have hW := height_le_rowSquares_mul_im_diagonalResolvent x i E η hη₀
    have hR' : (∑ j : Fin n, (x (rowUpperIndex i j))^2)+‖z‖^2 ≤ R+H^2 :=
      add_le_add (show (∑ j : Fin n, (x (rowUpperIndex i j))^2) ≤ R from hx)
        (pow_le_pow_left₀ (norm_nonneg _) hZ 2)
    apply (div_le_iff₀ hP₀).2
    rw [mul_comm]
    exact hη.trans (hW.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR' zero_le_two) hI.le))
  have hFI : Integrable F P := by
    have hM : Measurable F := (Real.continuous_rpow_const (half_pos hα.1).le).measurable.comp (Complex.continuous_im.measurable.comp
      (continuous_resolventEntry i i E η hη₀.ne').measurable)
    refine (integrable_const ((a⁻¹)^(α/2))).mono' hM.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hI := (diagonalResolvent_im_pos x i E η hη₀).le
    change ‖((diagonalResolvent x i E η).im)^(α/2)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hI _)]
    exact Real.rpow_le_rpow hI ((Complex.im_le_norm _).trans (hCap x)) (half_pos hα.1).le
  have hDI : Integrable D P := by
    have hM : Measurable D := (continuous_resolventEntry i i E η hη₀.ne').norm.measurable.pow_const _
    refine (integrable_const ((a⁻¹)^2)).mono' hM.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖‖diagonalResolvent x i E η‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hCap x) 2
  constructor
  · have hInd : Integrable (G.indicator (fun _ : UpperEntries n => m)) P := (integrable_const _).indicator hG
    have hPt (x : UpperEntries n) : G.indicator (fun _ : UpperEntries n => m) x ≤ F x := by
      by_cases hx : x ∈ G
      · rw [indicator_of_mem hx]
        exact Real.rpow_le_rpow (div_nonneg ha.le hP₀.le) (hLo x hx) (half_pos hα.1).le
      · rw [indicator_of_notMem hx]
        exact Real.rpow_nonneg (diagonalResolvent_im_pos x i E η hη₀).le _
    have h := integral_mono hInd hFI hPt
    rw [integral_indicator_const _ hG,smul_eq_mul] at h
    have hMass : 1/2 ≤ P.real G := hRows i
    calc
      _ ≤ m/2 := hεm
      _ = (1/2:ℝ)*m := by ring
      _ ≤ P.real G*m := mul_le_mul_of_nonneg_right hMass hm.le
      _ ≤ _ := h
  · have h := integral_mono hDI (integrable_const ((a⁻¹)^2))
      (fun x => pow_le_pow_left₀ (norm_nonneg _) (hCap x) 2)
    rw [integral_const,probReal_univ,one_smul,inv_pow] at h
    exact h.trans ((inv_le_inv₀ (sq_pos_of_pos ha) hε).2 hεa)

end LevyProbe
