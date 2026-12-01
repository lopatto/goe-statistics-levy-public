module

public import Gaussian.StieltjesMatchedCells
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Exact mass accounting at the endpoints of the LSY label interpolation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

/-- The continuous portion of a unit label cell clipped to the interpolated ranks. -/
def interpolationLabelInterval {n : ℕ} (p : ℝ) (lo hi i : Fin n) : Set ℝ :=
  Ico (lo : ℝ) (hi : ℝ) ∩ Ico ((i : ℝ)-p) ((i : ℝ)+1-p)

theorem measurableSet_interpolationLabelInterval {n : ℕ} (p : ℝ) (lo hi i : Fin n) :
    MeasurableSet (interpolationLabelInterval p lo hi i) :=
  measurableSet_Ico.inter measurableSet_Ico

/-- The missing endpoint portions are placed at the two endpoint labels. -/
def interpolationLabelMeasure {n : ℕ} (p : ℝ) (lo hi i : Fin n) : Measure ℝ :=
  volume.restrict (interpolationLabelInterval p lo hi i) +
    (if i = lo then ENNReal.ofReal p • Measure.dirac (lo : ℝ) else 0) +
    (if i = hi then ENNReal.ofReal (1-p) • Measure.dirac (hi : ℝ) else 0)

private theorem one_add_le_real_of_lt_fin {n : ℕ} {i j : Fin n} (h : i < j) :
    (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h : i.val+1 ≤ j.val)

private theorem interpolationLabelInterval_left {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {lo hi : Fin n} (h : lo < hi) :
    interpolationLabelInterval p lo hi lo = Ico (lo : ℝ) ((lo : ℝ)+1-p) := by
  have hle := one_add_le_real_of_lt_fin h
  ext x
  change (((lo : ℝ) ≤ x ∧ x < (hi : ℝ)) ∧
      ((lo : ℝ)-p ≤ x ∧ x < (lo : ℝ)+1-p)) ↔ (lo : ℝ) ≤ x ∧ x < (lo : ℝ)+1-p
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁.1,h₂.2⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨h₁,by linarith only [h₂,hle,hp₀]⟩,⟨by linarith only [hp₀,h₁],h₂⟩⟩

private theorem interpolationLabelInterval_right {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {lo hi : Fin n} (h : lo < hi) :
    interpolationLabelInterval p lo hi hi = Ico ((hi : ℝ)-p) (hi : ℝ) := by
  have hle := one_add_le_real_of_lt_fin h
  ext x
  change (((lo : ℝ) ≤ x ∧ x < (hi : ℝ)) ∧
      ((hi : ℝ)-p ≤ x ∧ x < (hi : ℝ)+1-p)) ↔ (hi : ℝ)-p ≤ x ∧ x < hi
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₂.1,h₁.2⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨by linarith only [h₁,hle,hp₁],h₂⟩,⟨h₁,by linarith only [h₂,hp₁]⟩⟩

private theorem interpolationLabelInterval_interior {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi i : Fin n} (hlo : lo < i) (hhi : i < hi) :
    interpolationLabelInterval p lo hi i = Ico ((i : ℝ)-p) ((i : ℝ)+1-p) := by
  have hL := one_add_le_real_of_lt_fin hlo
  have hU := one_add_le_real_of_lt_fin hhi
  unfold interpolationLabelInterval
  apply inter_eq_right.mpr
  intro x hx
  exact ⟨by linarith only [hx.1,hL,hp₁],by linarith only [hx.2,hU,hp₀]⟩

/-- Each clipped cell and its endpoint correction have unit mass,
including when either endpoint correction is zero. -/
theorem interpolationLabelMeasure_univ {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {lo hi : Fin n} (h : lo < hi) (i : Fin n) (hI : i ∈ Icc lo hi) :
    interpolationLabelMeasure p lo hi i univ = 1 := by
  classical
  unfold interpolationLabelMeasure
  simp only [Measure.add_apply,Measure.restrict_apply_univ]
  by_cases hlo : i = lo
  · subst i
    simp only [ite_true,ite_eq_right h.ne,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul,mul_one,zero_apply,add_zero]
    rw [interpolationLabelInterval_left hp₀ hp₁ h,Real.volume_Ico]
    have he : ((lo : ℝ)+1-p)-(lo : ℝ)=1-p := by ring
    rw [he,← ENNReal.ofReal_add (sub_nonneg.mpr hp₁) hp₀,sub_add_cancel,ENNReal.ofReal_one]
  · by_cases hhi : i = hi
    · subst i
      simp only [ite_eq_right h.ne',ite_true,Measure.smul_apply,
        Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one,zero_apply,add_zero]
      rw [interpolationLabelInterval_right hp₀ hp₁ h,Real.volume_Ico]
      have he : (hi : ℝ)-((hi : ℝ)-p)=p := by ring
      rw [he,← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁),add_sub_cancel,ENNReal.ofReal_one]
    · simp only [ite_eq_right hlo,ite_eq_right hhi,zero_apply,add_zero]
      rw [interpolationLabelInterval_interior hp₀ hp₁ (lt_of_le_of_ne hI.1 (Ne.symm hlo))
        (lt_of_le_of_ne hI.2 hhi),Real.volume_Ico]
      have he : ((i : ℝ)+1-p)-((i : ℝ)-p)=1 := by ring
      rw [he,ENNReal.ofReal_one]

/-- The physical cell of a central rank is the pushed label cell; a rank
outside the smooth region retains its actual atom. Both have mass 1/n. -/
def interpolationSpectralCell {n : ℕ} (p : ℝ) (lo hi : Fin n)
    (path : ℝ → ℝ) (particles : Fin n → ℝ) (i : Fin n) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • (if i ∈ Icc lo hi then
    (interpolationLabelMeasure p lo hi i).map path else Measure.dirac (particles i))

theorem interpolationSpectralCell_measureReal_univ {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi) {path : ℝ → ℝ}
    (hPath : Measurable path) (particles : Fin n → ℝ) (i : Fin n) :
    (interpolationSpectralCell p lo hi path particles i).real univ = (n : ℝ)⁻¹ := by
  classical
  unfold interpolationSpectralCell Measure.real
  simp only [Measure.smul_apply,smul_eq_mul]
  by_cases hi : i ∈ Icc lo hi
  · rw [ite_eq_left hi,Measure.map_apply hPath MeasurableSet.univ,preimage_univ,
      interpolationLabelMeasure_univ hp₀ hp₁ h i hi,mul_one,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  · rw [ite_eq_right hi,Measure.dirac_apply_of_mem (mem_univ _),mul_one,
      ENNReal.toReal_inv,ENNReal.toReal_natCast]

end LevyProbe
