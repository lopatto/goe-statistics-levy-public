module

public import Gaussian.DeformedShiftT2ReciprocalMoments
public import Gaussian.DeformedShiftSchurHigherIntegrability
public import Gaussian.DeformedShiftDenominatorStability
import Gaussian.GOEConditioning

/-! The linear minor phase term can use the centered denominator in
place of the actual diagonal resolvent, at explicit second-order cost.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The reciprocal replacement in (6.77) is controlled by the deleted
statistic's second moment, the Schur fourth moment and the bad-event eighth
moment. It works at either nonreal spectral height. -/
theorem norm_integral_weighted_centeredDiagonal_sub_linear_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {P : UpperEntries n → ℂ} (hP : Measurable P) (hP₁ : ∀ w, ‖P w‖ ≤ 1)
    {Δ : UpperEntries n → ℝ} (hΔ : MemLp Δ 2 (gaussianFrom u t))
    {L : ℝ} (hL : 0 < L) {S : Set (UpperEntries n)} (hS : MeasurableSet S)
    (hFloor : ∀ w ∈ S, L ≤ ‖deformedShiftSchurDenominator w i z.re z.im‖) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let a₀ := ∫ v, A v ∂μ
    let D (w : UpperEntries n) := A w-a₀
    let G (w : UpperEntries n) := diagonalResolvent w i z.re z.im
    a₀ ≠ 0 →
    ‖∫ w, P w*(Δ w : ℂ)*(G w-(∫ v, G v ∂μ)-D w/a₀^2) ∂μ‖ ≤
      2*Real.sqrt (∫ w, (Δ w)^2 ∂μ)*
      Real.sqrt (((∫ w, ‖D w‖^4 ∂μ)/L^2+
        Real.sqrt (∫ w, ‖D w‖^8 ∂μ)*Real.sqrt (μ.real Sᶜ)/a^2)/‖a₀‖^4) := by
  intro μ a A a₀ D G ha₀
  let Q (w : UpperEntries n) := D w^2/(a₀^2*A w)
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have ha : 0 < a := abs_pos.mpr hz
  have hA : Measurable A := ((continuous_resolventEntry i i z.re z.im hz).measurable.inv).neg
  have hDirect (w : UpperEntries n) : a ≤ ‖A w‖ :=
    abs_height_le_norm_deformedShiftSchurDenominator w i z.re hz
  have hAk (k : ℕ) (hk : 0 < k) : MemLp A k μ :=
    memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz hk
  have hDk (k : ℕ) (hk : 0 < k) : MemLp D k μ := (hAk k hk).sub (memLp_const a₀)
  obtain ⟨hQ,hVar⟩ := integral_norm_sq_schur_quadraticRemainder_le hA ha₀ ha hL hDirect hS hFloor
    (hDk 4 (by decide)).integrable_norm_pow' (hDk 8 (by decide)).integrable_norm_pow'
  have hA₁ := (hAk 2 (by decide)).integrable (by norm_num)
  have hD₁ := (hDk 2 (by decide)).integrable (by norm_num)
  have hQ₁ := hQ.integrable (by norm_num)
  have hDmean : (∫ v, D v ∂μ) = 0 := by
    change (∫ v, A v-a₀ ∂μ) = _
    rw [integral_sub hA₁ (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  have hPoint (w : UpperEntries n) : G w = -a₀⁻¹+D w/a₀^2-Q w := by
    rw [show G w = -(A w)⁻¹ from by
      rw [show (A w)⁻¹ = -G w from inv_deformedShiftSchurDenominator_eq_neg_diagonalResolvent w i z.re z.im,
        neg_neg]]
    unfold Q D
    field_simp [ha₀,norm_pos_iff.mp (ha.trans_le (hDirect w))]
    ring
  have hMean : (∫ v, G v ∂μ) = -a₀⁻¹-(∫ v, Q v ∂μ) := by
    have hL₁ : Integrable (fun v => -a₀⁻¹+D v/a₀^2) μ :=
      (integrable_const _).add (hD₁.div_const _)
    simp_rw [hPoint]
    rw [integral_sub hL₁ hQ₁,integral_add (integrable_const _) (hD₁.div_const _),
      integral_div,hDmean,zero_div,add_zero,integral_const,probReal_univ,one_smul]
  have hCenter (w : UpperEntries n) :
      G w-(∫ v, G v ∂μ)-D w/a₀^2 = -(Q w-(∫ v, Q v ∂μ)) := by
    rw [hMean,hPoint w]
    ring
  simp_rw [hCenter,mul_neg,integral_neg,norm_neg]
  exact (norm_integral_mul_sub_mean_le_two_root_secondMoments hP hP₁ hΔ hQ).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVar) (by positivity))

end LevyProbe
