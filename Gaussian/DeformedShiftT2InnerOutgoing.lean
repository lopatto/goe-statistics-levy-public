module

public import Gaussian.DeformedShiftT2InnerHighMeasured
public import Gaussian.DeformedShiftT2InnerExterior
public import Gaussian.DeformedShiftT2OffRealHolomorphic
public import Gaussian.DeformedShiftVarianceContourCentralArea
import Gaussian.GOEConditioning

/-! The real and vertical area outside the central inner rectangle is
controlled for the same test and measure as the stochastic expansion. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace LevyProbe

theorem ae_spectral_height_ne (h : ℝ) : ∀ᵐ p : ℝ × ℝ, p.2 ≠ h := by
  apply ae_iff.mpr
  have hEq : {p : ℝ × ℝ | ¬p.2 ≠ h} = univ ×ˢ {h} := by ext p; simp
  rw [hEq,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero]

theorem setIntegral_strict_abs_height_eq (h : ℝ) (F : ℝ × ℝ → ℂ) :
    (∫ p in {q : ℝ × ℝ | h < |q.2|}, F p) = ∫ p in {q : ℝ × ℝ | h ≤ |q.2|}, F p := by
  apply setIntegral_congr_set
  filter_upwards [ae_spectral_height_ne h,ae_spectral_height_ne (-h)] with p hp hnp
  refine ⟨le_of_lt,fun hp' => lt_of_le_of_ne hp' ?_⟩
  intro he
  rcases le_or_gt 0 p.2 with hy | hy
  · rw [abs_of_nonneg hy] at he
    exact hp he.symm
  · rw [abs_of_neg hy] at he
    apply hnp
    linarith only [he]

theorem retained_spectral_sub_central_eq_high_union_low_exterior {q ε h : ℝ} (hεh : ε ≤ h) :
    {p : ℝ × ℝ | ε ≤ |p.2|} \ deformedShiftVarianceContourCentralRegion q ε h =
      {p : ℝ × ℝ | h < |p.2|} ∪
        ((Icc (-q) q)ᶜ ×ˢ {y : ℝ | ε ≤ |y| ∧ |y| ≤ h}) := by
  ext p
  constructor
  · intro hp
    by_cases hY : |p.2| ≤ h
    · exact Or.inr ⟨fun hx => hp.2 ⟨hx,hp.1,hY⟩,hp.1,hY⟩
    · exact Or.inl (lt_of_not_ge hY)
  · rintro (hp|hp)
    · exact ⟨hεh.trans (le_of_lt hp),fun h => (not_le_of_gt hp) h.2.2⟩
    · exact ⟨hp.2.1,fun h => hp.1 h.1⟩

set_option maxHeartbeats 700000 in
theorem eventually_norm_integral_deformedShiftT2_inner_outgoing_le
    {density : ℝ≥0} (hρ : 0 < density) {h : ℝ} (hh : 0 < h) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n)
      (_hu : ∀ j k, j ≠ k → symmetricFill u j k = 0) (i : Fin n) (t : ℝ),
      0 < t → t ≤ min 1 (min (h/4) ((h/4)^2/4)) →
      ∀ (W : UpperEntries n → ℂ), Measurable W → MemLp W 2 (gaussianFrom u t) →
      ∀ (time cutoff : ℝ≥0) (r : ℝ) {R q ε : ℝ},
        0 < time → time ≤ 1 → time ≤ cutoff → (time:ℝ) ≤ r → 1 ≤ R →
        h < R → 1 ≤ (density:ℝ)*R → 2*r/(density:ℝ) < q → 0 < ε → ε ≤ h →
        let μ := gaussianFrom u t
        let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
        let χ := scaledShiftCutoff R
        let F := deformedShiftComplexDeletionCovariance μ i W
        let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
        let S' := deformedShiftVarianceContourCentralRegion q ε h
        let L := Real.sqrt (∫ w, ‖W w‖^2 ∂μ)
        ‖∫ p in S \ S', helfferDbarTwice f χ p.1 p.2*F ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖ ≤
          C*((L/Real.sqrt n)*(1+Real.log (2*R/h))+(∫ w, ‖W w‖ ∂μ)/R) := by
  obtain ⟨A,hA,hHigh⟩ := eventually_norm_integral_deformedShiftT2_inner_high_covariance_le hh
  obtain ⟨B,hB,hTest⟩ := exists_deformedShiftGrowingRawHeatProfileTest_norms hρ
  refine ⟨A*B+8*h*B,by positivity,?_⟩
  filter_upwards [hHigh] with n hHigh
  intro u hu i t ht htHi W hW hW₂ time cutoff r R q ε htime htime₁ hcut hr hR₁
    hhR hρR hGap hε hεh μ f χ F S S' L
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let X := (Icc (-q) q)ᶜ
  let Y : Set ℝ := {y | ε ≤ |y| ∧ |y| ≤ h}
  let Z : Set (ℝ × ℝ) := {p | h < |p.2|}
  let G (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2*F ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hρ₀ : 0 < (density:ℝ) := hρ
  have hWI : Integrable W μ := hW₂.integrable (by norm_num)
  obtain ⟨hf,hfs,_,_,hL₀,hL₁,_,_,_,hL₂⟩ := hTest time cutoff r R htime htime₁ hcut hr hR hρR
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hf'' : Continuous (deriv (deriv f)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2.continuous
  have hfI₂ : Integrable (deriv (deriv f)) := hf''.integrable_of_hasCompactSupport hfs.deriv.deriv
  have hX : MeasurableSet X := measurableSet_Icc.compl
  have hY : MeasurableSet Y :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hZ : MeasurableSet Z := measurableSet_lt measurable_const (continuous_abs.comp continuous_snd).measurable
  have hSmall (y : ℝ) (hy : |y| < R) : deriv χ y=0 :=
    (eventuallyEq_one_scaledShiftCutoff hR hy).deriv_eq.trans (deriv_const _ _)
  have hI {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (hNz : ∀ p ∈ D, p.2 ≠ 0) : IntegrableOn G D :=
    integrableOn_helfferDbarTwice_mul_deletionCovariance i hW hWI hf₂
      ((contDiff_scaledShiftCutoff R).of_le (by simp)) hfs (hasCompactSupport_scaledShiftCutoff hR)
      hR hSmall hD hNz
  have hDisj : Disjoint Z (X ×ˢ Y) := disjoint_left.mpr fun p hp hq =>
    (not_le_of_gt hp) hq.2.2
  have hG : (∫ p in S \ S', G p) = (∫ p in Z,G p)+(∫ p in X ×ˢ Y,G p) := by
    rw [retained_spectral_sub_central_eq_high_union_low_exterior hεh,setIntegral_union hDisj (hX.prod hY)
      (hI hZ (fun p hp => abs_pos.mp (hh.trans hp))) (hI (hX.prod hY)
        (fun p hp => abs_pos.mp (hε.trans_le hp.2.1)))]
  have hOut (x : ℝ) (hx : x ∈ X) : 2*r < (density:ℝ)*|x| := by
    have hx' : q < |x| := lt_of_not_ge (fun hx' => hx (abs_le.mp hx'))
    rw [mul_comm (density:ℝ) |x|]
    exact (div_lt_iff₀ hρ₀).mp (hGap.trans hx')
  have hLow := norm_integral_deformedShiftT2_inner_low_exterior_le i hWI hfI₂ hX hε hεh hhR (hL₂ X hX hOut)
  have hDer (x : ℝ) (hx : 2*R < |x|) :
      deriv f x=0 ∧ deriv (deriv f) x=0 :=
    (deformedShiftGrowingRawHeatProfileTest_eq_zero_with_derivs_of_outer time density cutoff r hR hx).2
  have hHigh' := hHigh u hu i t ht htHi W hW hW₂ hf₂ hfs
    (a:=-(3*R)) (b:=3*R) (by linarith only [hR]) hhR hR₁ hB.le
    ((hDer (-(3*R)) (by rw [abs_neg,abs_of_nonneg (by positivity)]; linarith only [hR])).1)
    ((hDer (3*R) (by rw [abs_of_nonneg (by positivity)]; linarith only [hR])).1)
    (fun x hx => (hDer x ((by linarith only [hR] : 2*R ≤ 3*R).trans_lt
      (lt_of_not_ge (fun h => hx (abs_le.mp h))))).2) hL₀ hL₁
  have hHigh'' : ‖∫ p in Z, G p‖ ≤ A*B*(L/Real.sqrt n)*(1+Real.log (2*R/h)) := by
    unfold Z
    rw [setIntegral_strict_abs_height_eq]
    exact hHigh'
  have hRhs₁ : 0 ≤ (L/Real.sqrt n)*(1+Real.log (2*R/h)) := by
    have hLog : 0 ≤ Real.log (2*R/h) := Real.log_nonneg
      ((le_div_iff₀ hh).mpr (by linarith only [hhR,hR]))
    unfold L
    positivity
  have hRhs₂ : 0 ≤ (∫ w, ‖W w‖ ∂μ)/R := by
    exact div_nonneg (integral_nonneg fun _ => norm_nonneg _) hR.le
  change ‖∫ p in S \ S', G p‖ ≤ _
  rw [hG]
  calc
    _ ≤ ‖∫ p in Z,G p‖+‖∫ p in X ×ˢ Y,G p‖ := norm_add_le _ _
    _ ≤ A*B*(L/Real.sqrt n)*(1+Real.log (2*R/h)) + (8*h*B/R)*(∫ w, ‖W w‖ ∂μ) :=
      add_le_add hHigh'' hLow
    _ = A*B*((L/Real.sqrt n)*(1+Real.log (2*R/h)))+8*h*B*((∫ w, ‖W w‖ ∂μ)/R) := by ring
    _ ≤ (A*B+8*h*B)*((L/Real.sqrt n)*(1+Real.log (2*R/h)))+
        (A*B+8*h*B)*((∫ w, ‖W w‖ ∂μ)/R) :=
      add_le_add (mul_le_mul_of_nonneg_right
        (show A*B ≤ A*B+8*h*B from le_add_of_nonneg_right (by positivity)) hRhs₁)
        (mul_le_mul_of_nonneg_right
          (show 8*h*B ≤ A*B+8*h*B from le_add_of_nonneg_left (by positivity)) hRhs₂)
    _ = _ := by ring

end LevyProbe
