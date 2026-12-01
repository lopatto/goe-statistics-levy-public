module

public import Gaussian.ShiftMesoscopicDisplacement
public import Gaussian.ShiftMesoscopicIncrement

/-! The logarithmic upper bound for the cutoff-profile variance in LSY v4, (6.8). -/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped NNReal

namespace LevyProbe

private theorem disjoint_Ioc_adjacent (a b c : ℝ) : Disjoint (Ioc a b) (Ioc b c) := by
  exact Set.disjoint_left.2 fun _ hx hy => (not_lt_of_ge hx.2) hy.1

/-- `universalityperturbation2`: the unweighted mesoscopic variance of a cutoff primitive
is at most logarithmic in the ratio between the window radius and the heat time. The mass
in the bound is the actual cutoff-profile mass. -/
theorem cutoffShiftPrimitive_mesoscopicDifferenceEnergy_log_upper {χ p : ℝ → ℝ}
    (hχ : Continuous χ) (hpC : Continuous p) (hp : Integrable p)
    (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hp₀ : ∀ x, 0 ≤ p x)
    {C t T : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (hT : t ≤ 2 * T)
    (hShape : ∀ x, p x ≤ C * t / (x ^ 2 + t ^ 2)) :
    let M := ∫ x, χ x * p x
    mesoscopicDifferenceEnergy (cutoffShiftPrimitive χ p) T ≤
      2 * (C * M + M^2 * Real.log (2 * T / t)) := by
  intro M
  obtain ⟨K, hK, hLip⟩ := exists_lipschitzWith_cutoffShiftPrimitive hχ hpC hχRange hp₀ hC ht hShape
  let f := cutoffShiftPrimitive χ p
  let L := Ioc 0 (2 * T)
  let L₁ := Ioc 0 t
  let L₂ := Ioc t (2 * T)
  let B (h : ℝ) := if h ≤ t then (K : ℝ) * M else M^2 * h⁻¹
  have hM : 0 ≤ M := integral_nonneg fun x => mul_nonneg (hχRange x).1 (hp₀ x)
  have hDisjoint : Disjoint L₁ L₂ := disjoint_Ioc_adjacent 0 t (2 * T)
  have hUnion : L₁ ∪ L₂ = L := by
    ext x
    simp only [L, L₁, L₂, mem_union, mem_Ioc]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans hT⟩
      · exact ⟨ht.trans h.1, h.2⟩
    · intro h
      rcases le_or_gt x t with hx | hx
      · exact Or.inl ⟨h.1, hx⟩
      · exact Or.inr ⟨hx, h.2⟩
  have hB₁ : IntegrableOn B L₁ := by
    have hc : IntegrableOn (fun _ : ℝ => (K : ℝ) * M) L₁ :=
      integrableOn_const (by unfold L₁; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    exact hc.congr_fun (fun x hx => (if_pos hx.2).symm) measurableSet_Ioc
  have hInv₂ : IntegrableOn (fun x : ℝ => x⁻¹) L₂ := by
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc t (2 * T)) :=
      continuousOn_id.inv₀ (fun _ hx => (ht.trans_le hx.1).ne')
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hB₂ : IntegrableOn B L₂ := by
    have hc : IntegrableOn (fun h : ℝ => M^2 * h⁻¹) L₂ := hInv₂.const_mul (M^2)
    exact hc.congr_fun (fun _ hx => (if_neg (not_le.mpr hx.1)).symm) measurableSet_Ioc
  have hB : IntegrableOn B L := by rw [← hUnion]; exact hB₁.union hB₂
  have hBound (h : ℝ) (hh : h ∈ L) :
      Integrable (fun x => mesoscopicDifferenceQuotientSq f x (x + h)) ∧
        (∫ x, mesoscopicDifferenceQuotientSq f x (x + h)) ≤ B h := by
    have hh₀ : 0 < h := hh.1
    let Δ (x : ℝ) := f (x + h) - f x
    obtain ⟨hΔ, hΔMean⟩ := integral_sq_cutoffShiftPrimitive_increment_le hχ hpC hp hχRange hp₀ hLip hh₀.le
    have hEq : (fun x => mesoscopicDifferenceQuotientSq f x (x + h)) = fun x => (h^2)⁻¹ * (Δ x)^2 := by
      funext x
      unfold mesoscopicDifferenceQuotientSq Δ
      field_simp [show x - (x + h) = -h by ring, hh₀.ne'] <;> ring
    rw [hEq]
    refine ⟨hΔ.const_mul _, ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hΔMean (by positivity)).trans ?_
    by_cases hsmall : h ≤ t
    · unfold B
      rw [if_pos hsmall]
      calc
        _ ≤ (h ^ 2)⁻¹ * (((K : ℝ) * h) * (h * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
            (by positivity)
        _ = _ := by field_simp [hh₀.ne'] <;> ring
    · unfold B
      rw [if_neg hsmall]
      calc
        _ ≤ (h ^ 2)⁻¹ * (M * (h * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
            (by positivity)
        _ = _ := by field_simp [hh₀.ne'] <;> ring
  have h₁ : (∫ h in L₁, B h) = (K : ℝ) * M * t := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (K : ℝ) * M)
      (fun h hH => if_pos hH.2), setIntegral_const, smul_eq_mul]
    rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.le]
    ring
  have h₂ : (∫ h in L₂, B h) = M^2 * Real.log (2 * T / t) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun h => M^2 * h⁻¹)
      (fun h hH => if_neg (not_le.mpr hH.1))]
    rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ht (lt_of_lt_of_le ht hT)]
  have hFinal := mesoscopicDifferenceEnergy_le_integral_displacement hLip.continuous.measurable hLip hB hBound
  change mesoscopicDifferenceEnergy f T ≤ 2 * ∫ h in L, B h at hFinal
  rw [← hUnion, setIntegral_union hDisjoint measurableSet_Ioc hB₁ hB₂, h₁, h₂] at hFinal
  refine hFinal.trans_eq ?_
  rw [hK]
  congr 2
  field_simp [ht.ne']

end LevyProbe
