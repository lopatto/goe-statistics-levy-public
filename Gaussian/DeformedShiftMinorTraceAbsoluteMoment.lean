module

public import Gaussian.DeformedShiftNativeDensity
public import Gaussian.ShiftExpectationBounds
import Gaussian.GOEConditioning

/-! Native local-law events give all fixed absolute centered cavity
trace moments, with the full rank-scale cap on their complements. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The centered cavity trace has a sharper bound on the measured native event,
and the resolvent rank bound everywhere. -/
theorem centered_normalizedMinorResolventTrace_event_bounds
    {n : ℕ} (u : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z.im ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|)) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
    let p := μ.real Gᶜ
    (∀ w ∈ G, ‖m w-(∫ v, m v ∂μ)‖ ≤ 2*K/((n : ℝ)*a)+(2/a)*p) ∧
      (∀ w, ‖m w-(∫ v, m v ∂μ)‖ ≤ 2/a) := by
  intro μ a m p
  let F := deformedFreeStieltjesComplex u t z
  let Q := K/((n : ℝ)*a)
  let X (w : UpperEntries n) := m w-(∫ v, m v ∂μ)
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have ha : 0 < a := abs_pos.mpr hz
  have hn := Nat.zero_lt_of_lt i.isLt
  have hm : Measurable m := measurable_normalizedMinorResolventTrace i z.re hz
  have hmb (w : UpperEntries n) : ‖m w‖ ≤ a⁻¹ :=
    norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz
  have hMI : Integrable m μ := (integrable_const (a⁻¹:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ hmb)
  have hMeanCap : ‖∫ w, m w ∂μ‖ ≤ a⁻¹ := by
    refine (norm_integral_le_of_norm_le (integrable_const (a⁻¹:ℝ)) (ae_of_all _ hmb)).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  have hF : ‖F‖ ≤ a⁻¹ := norm_deformedFreeStieltjesComplex_le_inv_abs_height hn u ht hz
  have hGlob (w : UpperEntries n) : ‖m w-F‖ ≤ 2/a :=
    (norm_sub_le _ _).trans ((add_le_add (hmb w) hF).trans_eq (by ring))
  have hV (w : UpperEntries n) : ‖X w‖ ≤ 2/a :=
    (norm_sub_le _ _).trans ((add_le_add (hmb w) hMeanCap).trans_eq (by ring))
  have hMean : ‖(∫ w, m w ∂μ)-F‖ ≤ Q+(2/a)*p := by
    have h := norm_integral_le_integral_norm (μ := μ) (f := fun w => m w-F)
    rw [integral_sub hMI (integrable_const _),integral_const,probReal_univ,one_smul] at h
    exact h.trans (integral_le_of_nonneg_of_good_event (μ := μ) (hm.sub_const F).norm
      (fun _ => norm_nonneg _) hG (by unfold Q; positivity) hLocal hGlob)
  have hOn (w : UpperEntries n) (hw : w ∈ G) : ‖X w‖ ≤ 2*Q+(2/a)*p := by
    have he : X w = (m w-F)-((∫ v, m v ∂μ)-F) := by unfold X; ring
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (hLocal w hw) hMean).trans_eq (by ring))
  exact ⟨fun w hw => (hOn w hw).trans_eq (by unfold Q; ring),hV⟩

/-- A measured cavity local-law event yields the actual kth moment
of the ensemble-centered cavity trace. -/
theorem integral_norm_pow_centered_normalizedMinorResolventTrace_le_of_good
    {n : ℕ} (u : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) {K : ℝ} (hK : 0 ≤ K)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|)) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
    let p := μ.real Gᶜ
    (∫ w, ‖m w-(∫ v, m v ∂μ)‖^k ∂μ) ≤
      (2*K/((n : ℝ)*a)+(2/a)*p)^k+(2/a)^k*p := by
  intro μ a m p
  let X (w : UpperEntries n) := m w-(∫ v, m v ∂μ)
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hX : Measurable X :=
    (measurable_normalizedMinorResolventTrace i z.re hz).sub_const _
  obtain ⟨hOn,hV⟩ := centered_normalizedMinorResolventTrace_event_bounds u i (t := t) ht hz hK hG hLocal
  exact integral_le_of_nonneg_of_good_event (μ := μ) (hX.norm.pow_const k)
    (fun _ => pow_nonneg (norm_nonneg _) _) hG
    (show 0 ≤ (2*K/((n : ℝ)*a)+(2/a)*p)^k by unfold a p; positivity)
    (fun w hw => pow_le_pow_left₀ (norm_nonneg _) (hOn w hw) k)
    (fun w => pow_le_pow_left₀ (norm_nonneg _) (hV w) k)

/-- The Ward density in the other factor of the mixed cubic retains its
bounded good-event scale after one centered cavity factor. -/
theorem integral_norm_centeredMinorTrace_mul_abs_im_le_of_good
    {n : ℕ} (u : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z.im ≠ 0) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|)) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
    let p := μ.real Gᶜ
    let q := K/((n : ℝ)*a)
    (∫ w, ‖m w-(∫ v, m v ∂μ)‖*|(m w).im| ∂μ) ≤
      (2*q+(2/a)*p)*(M+q)+(2/a^2)*p := by
  intro μ a m p q
  let X (w : UpperEntries n) := m w-(∫ v, m v ∂μ)
  let F := deformedFreeStieltjesComplex u t z
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hm : Measurable m := measurable_normalizedMinorResolventTrace i z.re hz
  have hIm : Measurable (fun w => |(m w).im|) :=
    continuous_abs.measurable.comp (Complex.continuous_im.measurable.comp hm)
  obtain ⟨hOn,hV⟩ := centered_normalizedMinorResolventTrace_event_bounds u i (t := t) ht hz hK hG hLocal
  refine (integral_le_of_nonneg_of_good_event (μ := μ) ((hm.sub_const (∫ v, m v ∂μ)).norm.mul hIm)
    (fun _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)) hG
    (show 0 ≤ (2*q+(2/a)*p)*(M+q) by unfold a p q; positivity)
    (b := (2/a)*a⁻¹) ?_ ?_).trans_eq ?_
  · intro w hw
    have hM' : |(m w).im| ≤ M+q := by
      calc
        _ = |F.im+(m w-F).im| := by rw [Complex.sub_im]; congr 1; ring
        _ ≤ |F.im|+|(m w-F).im| := abs_add_le _ _
        _ ≤ _ := add_le_add hFree ((Complex.abs_im_le_norm _).trans (hLocal w hw))
    exact mul_le_mul ((hOn w hw).trans_eq (by unfold q; ring)) hM' (abs_nonneg _) (by unfold a p q; positivity)
  · intro w
    exact mul_le_mul (hV w) ((Complex.abs_im_le_norm _).trans
      (norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz))
      (abs_nonneg _) (by unfold a; positivity)
  · ring

end LevyProbe
