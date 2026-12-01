module

public import Gaussian.SchurFluctuationAveragingSingletonEstimates
import Mathlib.Analysis.MeanInequalities

/-! Hölder's inequality at the common moment order of a finite product. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal

namespace LevyProbe

/-- Bounds on the common powers of the factors give the product bound for
their joint expectation, with no independence hypothesis. -/
theorem norm_integral_prod_le_of_norm_pow_moments
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (hm : 0 < Fintype.card I) (X : I → Ω → ℂ)
    (hX : ∀ a, MemLp (X a) (Fintype.card I : ℝ≥0∞) μ)
    (B : I → ℝ) (hB : ∀ a, 0 < B a)
    (hMom : ∀ a, (∫ y, ‖X a y‖^Fintype.card I ∂μ) ≤ (B a)^Fintype.card I) :
    ‖∫ y, (∏ a, X a y) ∂μ‖ ≤ ∏ a, B a := by
  let m := Fintype.card I
  let q : ℝ≥0∞ := (m : ℕ)
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hq₀ : q ≠ 0 := by simpa [q,m] using hm.ne'
  have hqTop : q ≠ ∞ := ENNReal.natCast_ne_top _
  have hExp : (∑ _a : I, q⁻¹)⁻¹ = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show (Fintype.card I : ℝ≥0∞) = q from rfl,
      ENNReal.mul_inv_cancel hq₀ hqTop,inv_one]
  have hInt : Integrable (fun y => ∏ a, X a y) μ := by
    have h := MemLp.fun_prod (f := X) (s := Finset.univ) (p := fun _ => q) (fun a _ => hX a)
    rw [hExp] at h
    exact memLp_one_iff_integrable.mp h
  let P : ℝ := ∏ a, B a
  let F (a : I) (y : Ω) := ‖X a y‖^m / (B a)^m
  let M (y : Ω) := (m : ℝ)⁻¹ * ∑ a, F a y
  have hP : 0 ≤ P := Finset.prod_nonneg fun a _ => (hB a).le
  have hFI (a : I) : Integrable (F a) μ :=
    ((hX a).integrable_norm_pow hm.ne').div_const _
  have hMI : Integrable M μ := (integrable_finsetSum _ (fun a _ => hFI a)).const_mul _
  have hM (y : Ω) : ‖∏ a, X a y‖ ≤ P * M y := by
    let z (a : I) := ‖X a y‖ / B a
    have hz (a : I) : 0 ≤ z a := div_nonneg (norm_nonneg _) (hB a).le
    have hSum : (∑ _a : I, (m : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_inv_cancel₀ hmR.ne'
    have hGeom := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : I => (m : ℝ)⁻¹) (fun a => z a ^ m) (fun _ _ => inv_nonneg.mpr hmR.le)
      hSum (fun a _ => pow_nonneg (hz a) m)
    have hPow (a : I) : (z a ^ m) ^ ((m : ℝ)⁻¹) = z a := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (hz a),mul_inv_cancel₀ hmR.ne',Real.rpow_one]
    simp_rw [hPow,← Finset.mul_sum] at hGeom
    have hZ (a : I) : z a ^ m = F a y := div_pow _ _ _
    simp_rw [hZ] at hGeom
    rw [Complex.norm_prod]
    calc
      _ = P * ∏ a, z a := by
        unfold P
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ => by dsimp [z]; field_simp [(hB a).ne']
      _ ≤ P * M y := mul_le_mul_of_nonneg_left hGeom hP
  have hMean : (∫ y, M y ∂μ) ≤ 1 := by
    change (∫ y, (m : ℝ)⁻¹ * ∑ a, F a y ∂μ) ≤ 1
    rw [integral_const_mul,integral_finsetSum _ (fun a _ => hFI a)]
    calc
      _ ≤ (m : ℝ)⁻¹ * ∑ _a : I, 1 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun a _ => by
          unfold F
          rw [integral_div]
          exact (div_le_one (pow_pos (hB a) m)).2 (hMom a)))
        (inv_nonneg.mpr hmR.le)
      _ = 1 := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
        exact inv_mul_cancel₀ hmR.ne'
  calc
    _ ≤ ∫ y, ‖∏ a, X a y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, P * M y ∂μ := integral_mono hInt.norm (hMI.const_mul P) hM
    _ ≤ P := by
      rw [integral_const_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hMean hP

/-- It suffices to estimate each individual mixed deletion at the full moment
order. Hölder supplies the mixed product hypothesis and the covering sum
then supplies the singleton gain. -/
theorem norm_integral_prod_gaussianSchurFluctuation_le_of_mixedFactorMoments {n : ℕ}
    (u : UpperEntries n) (hu : ∀ a b, a ≠ b → symmetricFill u a b = 0)
    {s : ℝ} (hs : 0 ≤ s) (E η : ℝ) (hη : 0 < η)
    {I : Type*} [Fintype I] [DecidableEq I] (hm : 0 < Fintype.card I)
    (j : I → Fin n) (S : I → Finset (Fin n)) (conjugate : I → Bool)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let μ := gaussianFrom u s
    let U := ((Finset.univ.image j).filter fun q => siteMultiplicity j q = 1)
    let Q (a : I) := U.erase (j a)
    let Z (a : I) (M : Finset (Fin n)) (y : UpperEntries n) :=
      if conjugate a then star (gaussianSchurFluctuation y s (j a) M E η)
      else gaussianSchurFluctuation y s (j a) M E η
    (∀ a (D : Finset (Fin n)), D ⊆ Q a →
      (∫ y, ‖maskAlternatingDifference (fun M => Z a M y) (S a ∪ (Q a \ D)) D‖^Fintype.card I ∂μ) ≤
        (B * δ^D.card)^Fintype.card I) →
    ‖∫ y, (∏ a, Z a (S a) y) ∂μ‖ ≤
      ((2 : ℝ) ^ Fintype.card I * B) ^ Fintype.card I * δ ^ singletonSiteCount j := by
  intro μ U Q Z hMom
  apply norm_integral_prod_gaussianSchurFluctuation_le_of_mixedProducts u hu hs E η hη
    j S conjugate hB.le hδ.le hδ₁
  intro D hD _
  let m := Fintype.card I
  let q : ℝ≥0∞ := (m : ℕ)
  let X (a : I) (y : UpperEntries n) :=
    maskAlternatingDifference (fun M => Z a M y) (S a ∪ (Q a \ D a)) (D a)
  let c (a : I) := B * δ^(D a).card
  have hZ (a : I) (M : Finset (Fin n)) : MemLp (Z a M) q μ := by
    have h := memLp_gaussianSchurFluctuation_of_ne_top u s (j a) M E η hη
      (p := q) (ENNReal.natCast_ne_top _)
    by_cases hc : conjugate a
    · have hEq : Z a M = star (fun y => gaussianSchurFluctuation y s (j a) M E η) := by
        funext y
        simp only [Z,ite_eq_left hc,Pi.star_apply]
      rw [hEq]
      exact h.star
    · simpa only [Z,ite_eq_right hc] using h
  have hX (a : I) : MemLp (X a) q μ := by
    change MemLp (fun y => ∑ V ∈ (D a).powerset,
      (-1 : ℂ)^V.card * Z a (S a ∪ (Q a \ D a) ∪ V) y) q μ
    exact memLp_finsetSum _ fun V _ => (hZ a _).const_mul _
  calc
    _ ≤ ∏ a, c a := norm_integral_prod_le_of_norm_pow_moments μ hm X hX c
      (fun a => mul_pos hB (pow_pos hδ _)) (fun a => hMom a (D a) (hD a))
    _ = _ := by simp only [c,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Finset.prod_pow_eq_pow_sum,m]

end LevyProbe
