module

public import Gaussian.InterpolationReferencePartition
import Mathlib.Topology.Order.IntermediateValue

/-! Linear local mass bounds for the interpolated central label segment. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- A bound on the change of position per unit of label gives a lower
mass bound for the interpolation reference, even if atoms overlap its ends. -/
theorem div_le_interpolationReferenceMeasure_real_Icc {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi) {path : ℝ → ℝ}
    (hPath : Measurable path) (hCont : ContinuousOn path (Icc (lo : ℝ) (hi : ℝ)))
    (hStrict : StrictMonoOn path (Icc (lo : ℝ) (hi : ℝ)))
    (particles : Fin n → ℝ) {L a b : ℝ} (hL : 0 < L)
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ),
      |path x-path y| ≤ L*|x-y|)
    (hab : a ≤ b) (ha : path lo ≤ a) (hb : b ≤ path hi) :
    (b-a)/((n : ℝ)*L) ≤ (interpolationReferenceMeasure p lo hi path particles).real (Icc a b) := by
  let J := Icc (lo : ℝ) (hi : ℝ)
  let μ := interpolationReferenceMeasure p lo hi path particles
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hPath particles
  have hOrd : (lo : ℝ) ≤ hi := by exact_mod_cast h.le
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hOrd hCont ⟨ha,hab.trans hb⟩
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hOrd hCont ⟨ha.trans hab,hb⟩
  have huv : u ≤ v := (hStrict.le_iff_le hu hv).mp (by simpa only [hu',hv'] using hab)
  have hLength : b-a ≤ L*(v-u) := by
    have he := hLip v hv u hu
    rwa [hv',hu',abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr huv)] at he
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt lo.isLt)
  have hLe : (b-a)/((n : ℝ)*L) ≤ (n : ℝ)⁻¹*(v-u) := by
    refine (div_le_div_of_nonneg_right hLength (by positivity)).trans_eq ?_
    field_simp [hN.ne',hL.ne']
  apply hLe.trans
  have hIcc : Ico u v ⊆ path ⁻¹' Icc a b ∩ Ico (lo : ℝ) (hi : ℝ) := by
    intro x hx
    have hxJ : x ∈ J := ⟨hu.1.trans hx.1, hx.2.le.trans hv.2⟩
    refine ⟨?_,hxJ.1,hx.2.trans_le hv.2⟩
    change path x ∈ Icc a b
    exact ⟨hu' ▸ hStrict.monotoneOn hu hxJ hx.1, hv' ▸ hStrict.monotoneOn hxJ hv hx.2.le⟩
  have hMap : ENNReal.ofReal (v-u) ≤
      (volume.restrict (Ico (lo : ℝ) (hi : ℝ))).map path (Icc a b) := by
    rw [Measure.map_apply hPath measurableSet_Icc,Measure.restrict_apply (hPath measurableSet_Icc),
      ← Real.volume_Ico]
    exact measure_mono hIcc
  have hMass : (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (v-u) ≤ μ (Icc a b) := by
    unfold μ
    rw [interpolationReferenceMeasure_eq_mapped_labels_add_atoms hp₀ hp₁ h.le hPath particles,
      smul_apply,smul_eq_mul]
    simp only [add_apply]
    gcongr
    exact hMap.trans ((le_self_add).trans ((le_self_add).trans le_self_add))
  have hReal := ENNReal.toReal_mono (measure_ne_top μ _) hMass
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (sub_nonneg.mpr huv)] at hReal
  exact hReal

/-- When every physical ball lies inside the interpolated continuous window,
the reference measure has a linear lower mass bound on each ball. -/
theorem interpolationReferenceMeasure_real_ball_ge {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi) {path : ℝ → ℝ}
    (hPath : Measurable path) (hCont : ContinuousOn path (Icc (lo : ℝ) (hi : ℝ)))
    (hStrict : StrictMonoOn path (Icc (lo : ℝ) (hi : ℝ)))
    (particles : Fin n → ℝ) {L E y : ℝ} (hL : 0 < L)
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ),
      |path x-path y| ≤ L*|x-y|)
    (hy : 0 ≤ y) (hLow : path lo ≤ E-y) (hHigh : E+y ≤ path hi) :
    (2/((n : ℝ)*L))*y ≤ (interpolationReferenceMeasure p lo hi path particles).real
      (Icc (E-y) (E+y)) := by
  convert div_le_interpolationReferenceMeasure_real_Icc hp₀ hp₁ h hPath hCont hStrict
    particles hL hLip (by linarith only [hy]) hLow hHigh using 1
  ring

end LevyProbe
