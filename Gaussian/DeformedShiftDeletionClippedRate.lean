module

public import Gaussian.DeformedShiftDeletionRate
public import Gaussian.DeformedShiftSchurReferenceMoments
public import Gaussian.DeformedShiftCavityRadiusMoment

/-! The same native Schur ratio works on a circle clipped by the bulk
interval, with only a changed deterministic Cauchy radius budget. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The native Ward scale is unchanged when the Cauchy circle is made
narrower to stay inside the original horizontal local-law window. -/
theorem integral_norm_sq_centered_deformedShift_deletionTrace_le_ward_of_radius
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) {G H : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hH : MeasurableSet H)
    (hNη : 1 ≤ (n : ℝ)*|z.im|) (hKsmall : K^2 ≤ (n : ℝ)*|z.im|)
    (hP : (gaussianFrom u t).real Gᶜ ≤ |z.im|/(n : ℝ))
    (hPH : (gaussianFrom u t).real Hᶜ ≤ 1/((n : ℝ)*|z.im|))
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    {R : ℝ} (hR : 0 < R) (hRadius : R ≤ |z.im|/2)
    (hRSize : (2*K/((n : ℝ)*|z.im| * R))^2 ≤ 4/((n : ℝ)*|z.im|^3))
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.sphere z R),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|))
    {L c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hLh : |z.im| ≤ L) (hLc : c*t ≤ L)
    (hStable : ‖1+(t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ C)
    (hMean : L ≤ ‖∫ w, deformedShiftSchurDenominator w i z.re z.im ∂gaussianFrom u t‖)
    (hFloor : ∀ w ∈ H, L ≤ ‖deformedShiftSchurDenominator w i z.re z.im‖) :
    let μ := gaussianFrom u t
    let D (w : UpperEntries n) := (n : ℂ)*
      (traceResolvent w z.re z.im-normalizedMinorResolventTrace w i z.re z.im)
    let A := 3*(7+(4*Real.exp 1*(200000 : ℝ)^2)*(M+2))
    let B := 4*(M+2)+58
    (∫ w, ‖D w-(∫ v, D v ∂μ)‖^2 ∂μ) ≤
      (2*B*(c⁻¹)^2+2*C^2*A*(c⁻¹+(c⁻¹)^2)+(2+C)^2)/((n : ℝ)*|z.im|^3) := by
  intro μ D A B
  let a := |z.im|
  have ha : 0 < a := abs_pos.mpr hz
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hL := ha.trans_le hLh
  have hLocalZ (w : UpperEntries n) (hw : w ∈ G) :=
    hLocal w hw z (mem_insert _ _)
  have hLocalR (w : UpperEntries n) (hw : w ∈ G) (v : ℂ) (hv : v ∈ Metric.sphere z R) :=
    hLocal w hw v (mem_insert_of_mem _ hv)
  have hDen := (integral_norm_sq_centered_deformedShiftSchurDenominator_le u hu i ht.le hz hK hG hLocalZ).trans
    (deformedShift_native_denominatorVarianceBound_le_ward u hu i ht.le hz hM hK hG hNη hKsmall hP hFree hLocalZ)
  have hDensity := deformedShift_nativeMinor_densityBound u i t hz hM hK hG hNη hKsmall hP hFree hLocalZ
  have hSquare := integral_norm_sq_minorSquare_sub_freeDeriv_le_of_radius u i ht hz hK hR hRadius hG hLocalR
  have hPSq : (5/a^2)^2*μ.real Gᶜ ≤ 25/((n : ℝ)*a^3) := by
    exact (mul_le_mul_of_nonneg_left hP (sq_nonneg _)).trans_eq (by field_simp [hN.ne',ha.ne']; norm_num [a, mul_comm])
  have hSquare' : _ ≤ 29/((n : ℝ)*a^3) :=
    hSquare.trans ((add_le_add hRSize hPSq).trans_eq (by ring))
  have hResponse := integral_norm_sq_deformedShiftSchurTraceResponse_sub_freeDeriv_le_of_reference u hu i ht hz
  dsimp only at hResponse
  have hResp : _ ≤ B*t^2/((n : ℝ)*a^3) := hResponse.trans
    ((add_le_add (mul_le_mul_of_nonneg_left hDensity (by positivity))
      (mul_le_mul_of_nonneg_left hSquare' (by positivity))).trans_eq (by unfold B; ring))
  have hRatio := integral_norm_sq_centered_deformedShift_deletionTrace_le_of_entry_moments u hu i ht hz
    hH hL hC hStable hMean hFloor hDen hResp
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  exact hRatio.trans (deformedShift_deletionRatio_budget_le hN ha ht.le hc hC hA hB measureReal_nonneg
    hLh hLc hPH)

end LevyProbe
