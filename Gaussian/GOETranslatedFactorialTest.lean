module

public import Gaussian.GOEHermiteDetTranslation
public import Gaussian.GOEKernelDensity
import TauCeti.Analysis.Matrix.DeterminantBound

/-! The finite even-GOE density identity turns Hermite translation into
a quantitative comparison of centered factorial tests. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- `universalityperturbation2`: under the exact finite even-GOE kernel identity,
translating a smooth factorial test that stays in the central oscillator strip
changes its expectation by the square-root kernel error times its `L¹` norm. -/
theorem exists_norm_evenGOE_factorialTest_translate_sub_le
    (hKernel : EvenGOEHermiteKernelIdentity) {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {n : ℕ}, k ≤ n → Even n → ∀ {a b : ℝ}, a ≤ b →
      ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∀ v ∈ tsupport F, (∀ i j : Fin k, |v i - v j| ≤ L) ∧
        ∀ i t, t ∈ Icc a b → |goeHermiteMicroscopicScale n * (v i + t)| ≤ 1 / 2) →
      ‖factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - b)) -
        factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - a))‖ ≤
        Real.sqrt (C * ((Real.sqrt n)⁻¹ + (b - a) / n)) * ∫ v, ‖F v‖ := by
  obtain ⟨C,hC,hTranslation⟩ := exists_abs_sqrt_goeHermiteUnfoldedDet_translate_sub_le k hL
  refine ⟨C,hC,fun {n} hkn hEven {a b} hab F hF hCompact hGeometry => ?_⟩
  let V := Fin k → ℝ
  let μ : Measure V := volume
  let shift (t : ℝ) : V := fun _ => t
  let K : ℝ := Real.sqrt (C * ((Real.sqrt n)⁻¹ + (b - a) / n))
  have hn : 0 < n := hk.trans_le hkn
  obtain ⟨r,hr,hrDet,hrFormula⟩ := hKernel n k hk hkn hEven
  have hR : ∀ᵐ v ∂μ, r v = Real.sqrt (goeHermiteUnfoldedDet n v) := by
    filter_upwards [hrDet] with v hv
    rw [goeHermiteUnfoldedDet, ← hv.2, Real.sqrt_sq hv.1]
  have hRShift (t : ℝ) : ∀ᵐ v ∂μ, r (v + shift t) =
      Real.sqrt (goeHermiteUnfoldedDet n (v + shift t)) :=
    (measurePreserving_add_right μ (shift t)).quasiMeasurePreserving.ae hR
  have hFShift (t : ℝ) :
      factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - t)) =
        ∫ v, F v * r (v + shift t) ∂μ := by
    let G (v : V) := F (v + (-shift t))
    have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_id.add contDiff_const)
    have hC' : HasCompactSupport G := hCompact.comp_homeomorph (Homeomorph.addRight (-shift t))
    change factorialTest (goe n) 0 (semicircleDensity 0) G = _
    rw [hrFormula G hG hC']
    rw [← integral_add_right_eq_self (fun v => G v * r v) (shift t)]
    apply integral_congr_ae
    filter_upwards with v
    simp [G]
  have hIF : Integrable (fun v => ‖F v‖) μ :=
    hF.continuous.norm.integrable_of_hasCompactSupport hCompact.norm
  let d := goeHermiteMicroscopicScale n
  let R := 1 / (2 * d)
  let B := goeHermiteUnfoldedKernelBound R
  let m := Fintype.card (Fin k × Fin 2)
  let D := Real.sqrt ((m.factorial : ℝ) * B ^ m)
  have hd : 0 < d := goeHermiteMicroscopicScale_pos hn
  have hR₀ : 0 ≤ R := by unfold R; positivity
  have hDR : d * R = 1 / 2 := by unfold R; field_simp
  have hB : 0 ≤ B := by unfold B goeHermiteUnfoldedKernelBound; positivity
  have hIntegral (t : ℝ) (ht : t ∈ Icc a b) :
      Integrable (fun v => F v * r (v + shift t)) μ := by
    refine (hIF.mul_const D).mono'
      (hF.continuous.measurable.mul (hr.comp (measurable_id.add measurable_const))).aestronglyMeasurable ?_
    filter_upwards [hRShift t] with v hv
    by_cases hS : v ∈ tsupport F
    · have hCoord (i : Fin k) : |v i + t| ≤ R := by
        have h := (hGeometry v hS).2 i t ht
        change |d * (v i + t)| ≤ 1 / 2 at h
        rw [abs_mul, abs_of_pos hd, ← hDR] at h
        exact le_of_mul_le_mul_left h hd
      let A : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ := Matrix.of fun i j =>
        goeHermiteUnfoldedKernel n ((v + shift t) i.1) ((v + shift t) j.1) i.2 j.2
      have hEntry (i j : Fin k × Fin 2) : ‖A i j‖ ≤ B :=
        norm_goeHermiteUnfoldedKernel_le hn hR₀ hDR.le (hCoord i.1) (hCoord j.1) i.2 j.2
      have hDet := Matrix.norm_det_le_factorial_prod A hEntry
      have hDet' : |A.det| ≤ (m.factorial : ℝ) * B ^ m := by
        simpa only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, m] using hDet
      have hDensity : ‖r (v + shift t)‖ ≤ D := by
        rw [hv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        apply Real.sqrt_le_sqrt
        exact (le_abs_self A.det).trans hDet'
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hDensity (norm_nonneg _)
    · have hz : F v = 0 := by
        by_contra hne
        exact hS (subset_closure hne)
      simp [hz]
  have hShiftDiff : ∀ᵐ v ∂μ, ‖F v * (r (v + shift b) - r (v + shift a))‖ ≤ ‖F v‖ * K := by
    filter_upwards [hRShift a,hRShift b] with v ha hb
    by_cases hS : v ∈ tsupport F
    · have h := hTranslation hn v hab (hGeometry v hS).1 (hGeometry v hS).2
      have hadd (t : ℝ) : v + shift t = fun i => v i + t := by rfl
      rw [norm_mul, ha, hb, hadd b, hadd a]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs, K] using h) (norm_nonneg _)
    · have hz : F v = 0 := by
        by_contra hne
        exact hS (subset_closure hne)
      simp [hz]
  have hIdiff : Integrable (fun v => F v * (r (v + shift b) - r (v + shift a))) μ := by
    convert (hIntegral b ⟨hab,le_rfl⟩).sub (hIntegral a ⟨le_rfl,hab⟩) using 1
    funext v
    change F v * (r (v + shift b) - r (v + shift a)) = F v * r (v + shift b) - F v * r (v + shift a)
    exact mul_sub _ _ _
  rw [hFShift b,hFShift a, ← integral_sub (hIntegral b ⟨hab,le_rfl⟩) (hIntegral a ⟨le_rfl,hab⟩)]
  simp_rw [← mul_sub]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hIdiff.norm (hIF.mul_const K) hShiftDiff).trans_eq ?_)
  rw [integral_mul_const, mul_comm]

end LevyProbe
