module

public import Gaussian.DeformedShiftVarianceContourLogArea
public import Gaussian.DeformedShiftVarianceContourBothHorizontals

/-! Each of the four spectral sign pairs has the same log trace with
orientations determined by the vertical endpoints. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

theorem deformedShiftVarianceContourAreaPair_actual_eq_logHorizontals_of_endpoints
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hχ : ContDiff ℝ 1 χ)
    {a b ε H : ℝ} (hab : a ≤ b) (hε : 0 < ε) (hEH : ε ≤ H)
    (hA : ∀ v, ε ≤ |v| → |v| ≤ H → helfferDbarTwice f χ a v=0)
    (hB : ∀ v, ε ≤ |v| → |v| ≤ H → helfferDbarTwice f χ b v=0)
    (hfa' : deriv f a=0) (hfa'' : deriv (deriv f) a=0)
    (hfb' : deriv f b=0) (hfb'' : deriv (deriv f) b=0) (s q : Bool) :
    let D := deformedShiftVarianceContourStrip a b ε H
    let y := deformedShiftVarianceContourHeight
    let Q (y v : ℝ) := deformedShiftVarianceContourHorizontalPair (deriv f) (deriv f) χ a b y v
      (deformedShiftVarianceContourLog u t)
    let o := (if s then (1:ℂ) else -1)*(if q then (1:ℂ) else -1)
    deformedShiftVarianceContourAreaPair f f χ (D s) (D q) (deformedShiftVarianceContourActual u t) =
      o*(Q (y H s) (y H q)-Q (y ε s) (y H q)-Q (y H s) (y ε q)+Q (y ε s) (y ε q)) := by
  intro D y Q o
  let r (s : Bool) := if s then ε else -H
  let h (s : Bool) := if s then H else -ε
  have hRH (s : Bool) : r s ≤ h s := by cases s <;> simp [r,h,hEH]
  have hN (s : Bool) (v : ℝ) (hv : v ∈ Icc (r s) (h s)) : v ≠ 0 := by
    cases s
    · exact (lt_of_le_of_lt hv.2 (neg_neg_of_pos hε)).ne
    · exact (lt_of_lt_of_le hε hv.1).ne'
  have hD (s : Bool) : D s = Icc a b ×ˢ Icc (r s) (h s) := by cases s <;> rfl
  have hf' : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hV (s : Bool) (v : ℝ) (hv : v ∈ Icc (r s) (h s)) : ε ≤ |v| ∧ |v| ≤ H := by
    cases s
    · have hv' : -H ≤ v ∧ v ≤ -ε := hv
      rw [abs_of_nonpos (hv'.2.trans (neg_nonpos.mpr hε.le))]
      exact ⟨by linarith only [hv'.2],by linarith only [hv'.1]⟩
    · have hv' : ε ≤ v ∧ v ≤ H := hv
      rwa [abs_of_nonneg (hε.le.trans hv'.1)]
  have hU (v : ℝ) (hv : v ∈ Icc (r s) (h s) ∪ Icc (r q) (h q)) : ε ≤ |v| ∧ |v| ≤ H :=
    hv.elim (hV s v) (hV q v)
  rw [hD s,hD q]
  rw [deformedShiftVarianceContourAreaPair_actual_eq_neg_log_of_endpoints hn u ht hf hχ hab
    (hN s) (hN q) (fun v hv => hA v (hU v hv).1 (hU v hv).2)
    (fun v hv => hB v (hU v hv).1 (hU v hv).2)]
  rw [deformedShiftVarianceContourAreaPair_eq_both_horizontals hf' hf' hχ hab
    (hRH s) (hRH q) (hN s) (hN q) hfa' hfa'' hfb' hfb'' hfa' hfa'' hfb' hfb''
    (analyticOnNhd_uncurry_deformedShiftVarianceContourLog hn u ht).differentiableOn]
  change -(-(Q (h s) (h q)-Q (r s) (h q)-Q (h s) (r q)+Q (r s) (r q))) = _
  cases s <;> cases q <;> simp only [r,h,y,o,deformedShiftVarianceContourHeight,Bool.false_eq_true,
    ite_false,ite_true] <;> ring

theorem deformedShiftVarianceContourHorizontalPair_eq_zero_of_cutoff
    {g χ : ℝ → ℝ} {a b y v : ℝ} {K : ℂ → ℂ → ℂ}
    (h : χ y=0 ∨ χ v=0) : deformedShiftVarianceContourHorizontalPair g g χ a b y v K=0 := by
  rcases h with h | h <;> simp [deformedShiftVarianceContourHorizontalPair,helfferAlmostAnalytic,h]

end LevyProbe
