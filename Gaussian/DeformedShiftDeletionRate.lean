module

public import Gaussian.DeformedShiftDeletionVariance
public import Gaussian.DeformedShiftMomentScales

/-! The native centered cavity deletion rate (LSY v4 (6.69)). -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

theorem deformedShift_deletionRatio_budget_le
    {N a t L c C A B p : ℝ} (hN : 0 < N) (ha : 0 < a) (ht : 0 ≤ t)
    (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hL : a ≤ L) (hLc : c*t ≤ L) (hP : p ≤ 1/(N*a)) :
    (2/L^2)*(B*t^2/(N*a^3))+(2*C^2/L^4)*(A*(t/N+t^2/(N*a)))+(2/a+C/L)^2*p ≤
      (2*B*(c⁻¹)^2+2*C^2*A*(c⁻¹+(c⁻¹)^2)+(2+C)^2)/(N*a^3) := by
  have hL₀ : 0 < L := ha.trans_le hL
  have hTa : a/L ≤ 1 := (div_le_one hL₀).2 hL
  have hTt : t/L ≤ c⁻¹ := by
    rw [← one_div]
    apply (div_le_div_iff₀ hL₀ hc).2
    simpa only [mul_comm t,one_mul] using hLc
  have hTt₂ := pow_le_pow_left₀ (div_nonneg ht hL₀.le) hTt 2
  have hTa₂ : (a/L)^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hTa 2
  have hTa₃ : (a/L)^3 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hTa 3
  have h2 : (2/L^2)*(B*t^2/(N*a^3)) ≤ (2*B*(c⁻¹)^2)/(N*a^3) := by
    calc
      _ = (2*B*(t/L)^2)/(N*a^3) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTt₂ (by positivity)) (by positivity)
  have h4 : (2*C^2/L^4)*(A*(t/N+t^2/(N*a))) ≤ (2*C^2*A*(c⁻¹+(c⁻¹)^2))/(N*a^3) := by
    calc
      _ = (2*C^2*A*(t/L*(a/L)^3+(t/L)^2*(a/L)^2))/(N*a^3) := by
        field_simp [ha.ne',hN.ne',hL₀.ne']
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add
          ((mul_le_mul hTt hTa₃ (by positivity) (by positivity)).trans_eq (by ring))
          ((mul_le_mul hTt₂ hTa₂ (by positivity) (by positivity)).trans_eq (by ring))
  have hBad : (2/a+C/L)^2*p ≤ (2+C)^2/(N*a^3) := by
    have h := add_le_add (le_refl (2/a)) (div_le_div_of_nonneg_left hC ha hL)
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h 2) hP hp (by positivity)).trans_eq ?_
    field_simp [hN.ne',ha.ne']
  refine (add_le_add (add_le_add h2 h4) hBad).trans_eq ?_
  ring

/-- For both nonreal spectral half-planes, the native cavity trace
fluctuation has squared scale at most a size-independent constant
times (n|η|³)⁻¹. The displayed hypotheses provide the good event and
the native probability budget explicitly. -/
theorem integral_norm_sq_centered_deformedShift_deletionTrace_le_ward
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) {G H : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hH : MeasurableSet H)
    (hNη : 1 ≤ (n : ℝ)*|z.im|) (hKsmall : K^2 ≤ (n : ℝ)*|z.im|)
    (hP : (gaussianFrom u t).real Gᶜ ≤ |z.im|/(n : ℝ))
    (hPH : (gaussianFrom u t).real Hᶜ ≤ 1/((n : ℝ)*|z.im|))
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.sphere z (|z.im|/2)),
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
    let B := 4*(M+2)+164
    (∫ w, ‖D w-(∫ v, D v ∂μ)‖^2 ∂μ) ≤
      (2*B*(c⁻¹)^2+2*C^2*A*(c⁻¹+(c⁻¹)^2)+(2+C)^2)/((n : ℝ)*|z.im|^3) := by
  intro μ D A B
  have ha := abs_pos.mpr hz
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hL := ha.trans_le hLh
  have hD := integral_norm_sq_centered_deformedShift_deletionTrace_le u hu i ht hz hK hG hH hLocal
    hL hC hStable hMean hFloor
  have hA := deformedShift_native_denominatorVarianceBound_le_ward u hu i ht.le hz hM hK hG
    hNη hKsmall hP hFree (fun w hw => hLocal w hw z (mem_insert _ _))
  have hB := deformedShift_native_responseVarianceBound_le_ward u i ht hz hM hK hG
    hNη hKsmall hP hFree hLocal
  dsimp only at hD hA hB
  refine hD.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hB (by positivity))
    (mul_le_mul_of_nonneg_left hA (by positivity))) le_rfl).trans ?_)
  have hA₀ : 0 ≤ A := by unfold A; positivity
  have hB₀ : 0 ≤ B := by unfold B; positivity
  exact deformedShift_deletionRatio_budget_le hN ha ht.le hc hC hA₀ hB₀ measureReal_nonneg hLh hLc hPH

end LevyProbe
