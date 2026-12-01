module

public import Gaussian.InterpolationInitialClassicalLabel
public import Gaussian.FreeSpectralMeasureDistribution

/-! Identify the rank predicate in the original shrunken energy chart. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- On the original interior energy fraction, the genuine time-zero
quantile is exactly the chart value at its retained rank. -/
theorem interpolationReference_classicalLocation_eq_chart_of_scaledInitialBulk
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hMeas : Measurable ψ)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    {v : Fin n → ℝ} (hv : Monotone v) {q q' g b L R : ℝ}
    (hq : q < q') (hq' : q' < 1) (hg : 0 < g) (hL : 0 < L) (hb : b < (1-q')*g)
    (hEnds : ψ lo ≤ -g ∧ g ≤ ψ hi)
    (hLeft : |v lo-ψ lo| ≤ b) (hRight : |v hi-ψ hi| ≤ b)
    (hDer : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), HasDerivAt ψ (deriv ψ x) x ∧
      0 < deriv ψ x ∧ deriv ψ x ≤ L/(n : ℝ))
    (hR : 0 ≤ R) (hPath : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), |ψ x| ≤ R)
    (hV : ∀ j, |v j| ≤ R) (i : Fin n) (hp : 0 < (i : ℝ)+p) :
    let μ := interpolationReferenceMeasure p lo hi ψ v
    let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hMeas v
    let rank := ((i : ℝ)+p)/(n : ℝ)
    let γ₀ := classicalSpectralLocation (fun e => (freeSpectralMeasureLaw μ 0).real (Iic e)) rank
    γ₀ ∈ Icc (q*ψ lo) (q*ψ hi) → i ∈ Ioo lo hi ∧ γ₀ = ψ i := by
  intro μ hProb rank γ₀ hLoc
  let _ : IsProbabilityMeasure μ := hProb
  let J := Ioo (q'*ψ lo) (q'*ψ hi)
  have hLo (E : ℝ) (hE : E ∈ J) : ψ lo+b < E := by
    have h := mul_le_mul_of_nonneg_left hEnds.1 (sub_nonneg.mpr hq'.le)
    nlinarith only [h,hE.1,hb]
  have hHi (E : ℝ) (hE : E ∈ J) : E < ψ hi-b := by
    have h := mul_le_mul_of_nonneg_left hEnds.2 (sub_nonneg.mpr hq'.le)
    nlinarith only [h,hE.2,hb]
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans hLeft
  have hWin : J ⊆ Ioo (ψ lo) (ψ hi) :=
    fun E hE => ⟨(le_add_of_nonneg_right hb₀).trans_lt (hLo E hE),
      (hHi E hE).trans_le (sub_le_self _ hb₀)⟩
  have hLsep (E : ℝ) (hE : E ∈ J) (i : Fin n) (hi' : i < lo) : v i < E :=
    ((hv hi'.le).trans (by linarith only [(abs_le.mp hLeft).2])).trans_lt (hLo E hE)
  have hRsep (E : ℝ) (hE : E ∈ J) (i : Fin n) (hi' : i > hi) : E < v i :=
    (hHi E hE).trans_le ((show ψ hi-b ≤ v hi by linarith only [(abs_le.mp hRight).1]).trans (hv hi'.le))
  have hEq : γ₀ = classicalSpectralLocation (fun e => μ.real (Iic e)) rank := by
    unfold γ₀
    rw [freeSpectralMeasureLaw_zero]
  have hLoc' : γ₀ ∈ J := by
    have hL := mul_lt_mul_of_neg_right hq (hEnds.1.trans_lt (neg_neg_of_pos hg))
    have hH := mul_lt_mul_of_pos_right hq (hg.trans_le hEnds.2)
    exact ⟨hL.trans_le hLoc.1,hLoc.2.trans_lt hH⟩
  rw [hEq] at hLoc' ⊢
  exact interpolationReference_classicalLocation_eq_chart_of_initialBulk hp₀ hp₁ h hMeas hC hS v
    isOpen_Ioo hWin hL hR hDer hLsep hRsep hPath hV i hp hLoc'

end LevyProbe
