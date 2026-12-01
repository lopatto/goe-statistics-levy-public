module

public import Gaussian.RegularTrace
public import Gaussian.ShortRangeExteriorForceDerivative
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Original logarithmic and polynomial bounds for the exterior drift. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

private theorem abs_inv_gap_le_two_inversePole_norm {ι : Type*} (v : ι → ℝ)
    (E h : ℝ) (j : ι) (hh : 0 < h) (hj : h ≤ |E-v j|) :
    |(E-v j)⁻¹| ≤ 2*‖inversePole v ((E:ℂ)+(h:ℂ)*Complex.I) j‖ := by
  let z : ℂ := ((v j-E : ℝ):ℂ)-(h:ℂ)*Complex.I
  have hz : z ≠ 0 := by
    intro hz
    have him : z.im = -h := by simp [z,Complex.mul_im]
    rw [hz,Complex.zero_im] at him
    linarith
  have hzNorm : ‖z‖ ≤ 2*|E-v j| := by
    calc
      _ ≤ ‖((v j-E : ℝ):ℂ)‖+‖(h:ℂ)*Complex.I‖ := norm_sub_le _ _
      _ = |v j-E|+h := by rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,
        mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      _ ≤ _ := by rw [abs_sub_comm (v j) E,two_mul]; exact add_le_add_right hj _
  have hpos := hh.trans_le hj
  change |(E-v j)⁻¹| ≤ 2*‖((v j:ℂ)-((E:ℂ)+(h:ℂ)*Complex.I))⁻¹‖
  rw [show (v j:ℂ)-((E:ℂ)+(h:ℂ)*Complex.I) = z by
    dsimp [z]; push_cast; ring,abs_inv,norm_inv]
  rw [show |E-v j|⁻¹ = 2*(2*|E-v j|)⁻¹ by field_simp]
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (norm_pos_iff.2 hz)).2 hzNorm) zero_le_two

/-- A lower bound on the omitted gaps lets the empirical Poisson upper bound
control the unregularized absolute reciprocal sum. -/
theorem normalized_abs_omittedReciprocals_le_of_empirical_im {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Finset ι) (v : ι → ℝ) (E A : ℝ) {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (hGap : ∀ j ∈ K, h ≤ |E-v j|)
    (hReg : ∀ y ∈ Icc h 1, (stieltjesVector v ((E:ℂ)+(y:ℂ)*Complex.I)).im ≤ A) :
    (Fintype.card ι:ℝ)⁻¹*(∑ j ∈ K, |(E-v j)⁻¹|) ≤ 4+4*A+10*A*Real.log (1/h) := by
  let H (j : ι) := ‖inversePole v ((E:ℂ)+(h:ℂ)*Complex.I) j‖
  let N := (Fintype.card ι:ℝ)
  have hN : 0 ≤ N⁻¹ := by dsimp [N]; positivity
  have hSum : (∑ j ∈ K, |(E-v j)⁻¹|) ≤ 2*(∑ j, H j) := calc
    _ ≤ ∑ j ∈ K, 2*H j := Finset.sum_le_sum fun j hj => abs_inv_gap_le_two_inversePole_norm v E h j hh (hGap j hj)
    _ ≤ ∑ j, 2*H j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
      (fun j _ _ => mul_nonneg zero_le_two (norm_nonneg _))
    _ = _ := (Finset.mul_sum ..).symm
  have hAbs := average_inversePole_norm_le_of_im_le v E A hh hh₁ hReg
  calc
    _ ≤ N⁻¹*(2*(∑ j, H j)) := mul_le_mul_of_nonneg_left hSum hN
    _ = 2*(N⁻¹*(∑ j, H j)) := by ring
    _ ≤ 2*(2+2*A+5*A*Real.log (1/h)) := mul_le_mul_of_nonneg_left hAbs zero_le_two
    _ = _ := by ring

/-- LSY (3.75). For a bulk observation, the known empirical trace bound
and omitted gap separation control the original exterior drift. -/
theorem abs_shortRangeExteriorForcePath_le_of_empirical_im {n : ℕ} {T : ℝ}
    (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n))
    {Z : DysonWindowPath n T} (hZ : ∀ t, Function.Injective (Z t))
    (m : C(Icc (0:ℝ) T,ℝ)) (t : Icc (0:ℝ) T) (i : Fin n)
    {h A M : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hA : 0 ≤ A) (hM : |m t| ≤ M)
    (hGap : ∀ j ∈ Finset.univ \ J i, j ≠ i → h ≤ |Z t i-Z t j|)
    (hReg : ∀ y ∈ Icc h 1, (stieltjesVector (Z t) ((Z t i:ℂ)+(y:ℂ)*Complex.I)).im ≤ A) :
    |shortRangeExteriorForcePath J ext (n:ℝ) Z m t i| ≤ 4+4*A+10*A*Real.log (1/h)+M := by
  have hLog : 0 ≤ Real.log (1/h) := Real.log_nonneg ((le_div_iff₀ hh).2 (by simpa using hh₁))
  have hM₀ := (abs_nonneg (m t)).trans hM
  letI : Nonempty (Fin n) := ⟨i⟩
  rw [shortRangeExteriorForcePath_eval_of_simple J ext (n:ℝ) hZ m]
  by_cases hi : i ∈ ext
  · rw [ite_eq_left hi]
    let L := Finset.univ \ J i
    let K := L.erase i
    have hs : (∑ j ∈ L, |(Z t i-Z t j)⁻¹|) = ∑ j ∈ K, |(Z t i-Z t j)⁻¹| := by
      apply symm
      apply Finset.sum_subset (Finset.erase_subset i L)
      intro j hj hj'
      have hj'' : j = i := by
        by_contra hne
        exact hj' (Finset.mem_erase.2 ⟨hne,hj⟩)
      subst j
      simp
    have hSum := normalized_abs_omittedReciprocals_le_of_empirical_im K (Z t) (Z t i) A hh hh₁
      (fun j hj => hGap j (Finset.mem_erase.1 hj).2 (Finset.ne_of_mem_erase hj)) hReg
    rw [Fintype.card_fin,← hs] at hSum
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    exact add_le_add ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans hSum) hM
  · rw [ite_eq_right hi,abs_zero]
    positivity

/-- LSY (3.76). Omitted gaps of inverse polynomial size control all rows,
including those outside the rigid bulk. -/
theorem abs_shortRangeExteriorForcePath_le_of_omitted_gap {n : ℕ} {T : ℝ}
    (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n))
    {Z : DysonWindowPath n T} (hZ : ∀ t, Function.Injective (Z t))
    (m : C(Icc (0:ℝ) T,ℝ)) (t : Icc (0:ℝ) T) (i : Fin n)
    {h M : ℝ} (hh : 0 < h) (hM : |m t| ≤ M)
    (hGap : i ∈ ext → ∀ j ∈ Finset.univ \ J i, j ≠ i → h ≤ |Z t i-Z t j|) :
    |shortRangeExteriorForcePath J ext (n:ℝ) Z m t i| ≤ h⁻¹+M := by
  have hM₀ := (abs_nonneg (m t)).trans hM
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  rw [shortRangeExteriorForcePath_eval_of_simple J ext (n:ℝ) hZ m]
  by_cases hi : i ∈ ext
  · rw [ite_eq_left hi]
    let L := Finset.univ \ J i
    have hInv (j : Fin n) (hj : j ∈ L) : |(Z t i-Z t j)⁻¹| ≤ h⁻¹ := by
      by_cases hji : j = i
      · subst j
        simp only [sub_self,inv_zero,abs_zero]
        positivity
      · have hGap' := hGap hi j hj hji
        rw [abs_inv]
        exact (inv_le_inv₀ (hh.trans_le hGap') hh).2 hGap'
    have hSum : |∑ j ∈ L, (Z t i-Z t j)⁻¹| ≤ (n:ℝ)*h⁻¹ := calc
      _ ≤ ∑ j ∈ L, |(Z t i-Z t j)⁻¹| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ L, h⁻¹ := Finset.sum_le_sum hInv
      _ = (L.card:ℝ)*h⁻¹ := by simp
      _ ≤ (n:ℝ)*h⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show L.card ≤ n by simpa only [Fintype.card_fin] using Finset.card_le_univ L)
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (inv_nonneg.2 hn.le)]
    refine add_le_add ?_ hM
    exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.2 hn.le)).trans_eq (by
      rw [← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul])
  · rw [ite_eq_right hi,abs_zero]
    positivity

end LevyProbe
