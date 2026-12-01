module

public import Gaussian.DeformedShiftHighTraceDeterministic
public import Gaussian.DeformedShiftHighTraceSchurThreshold
public import Gaussian.SchurFluctuationAveragingError
import Gaussian.WeakDiagonalMesh
import Gaussian.GOEStart
import Gaussian.GOEConditioning

/-! The original signed Schur argument gives an unrestricted-energy
mean-square local law for spectral heights bounded below by a constant. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

private theorem measurable_deformedDiagonalSchurError_largeHeight {n : ℕ}
    (u : UpperEntries n) (i : Fin n) (s E : ℝ) {a : ℝ} (ha : 0 < a) :
    Measurable (fun y => deformedDiagonalSchurError u y s i E a) := by
  simp only [deformedDiagonalSchurError_eq_fluctuation u _ s i E a ha.ne']
  have hD : Measurable (fun y : UpperEntries n =>
      ((symmetricFill y i i-symmetricFill u i i : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply (rowUpperIndex i i)).sub_const _)
  have hQ := measurable_gaussianSchurFluctuation s i ∅ E a ha.ne'
  have hT := (continuous_traceResolvent (n := n) E a ha.ne').measurable
  have hM := measurable_normalizedMinorResolventTrace i E ha.ne'
  exact (hD.sub hQ).add ((hT.sub hM).const_mul _)

/-- The high-height moment with the measured Schur threshold and the
actual lower bound for the subordination height relative to time. -/
theorem integral_norm_sq_trace_sub_freeStieltjes_le_of_large_height_threshold
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {h s E a L : ℝ} (hh : 0 < h) (ha : h ≤ a) (hNh : 1 ≤ (n : ℝ)*h)
    (hs : 0 < s) (hsA : s ≤ h^2/4) (hL : 1 ≤ L)
    {c B : ℝ} (hc : 0 < c) (hct : c*s ≤ h) (hB : 0 ≤ B)
    (hThreshold : ∀ (y : UpperEntries n) (i : Fin n),
      deformedDiagonalSchurThreshold y s i E a L ≤ B) :
    let C := h⁻¹
    let K := 3*(2*C/c+2*C*(C+2*C+3+C)/c^2+(2*C/c)^2)
    (∫ y, ‖traceResolvent y E a-freeStieltjes u s E a‖^2 ∂gaussianFrom u s) ≤
      8*K/((n : ℝ)*a)^2+32*B^4/a^6+
        (4/a^2)*((n : ℝ)*4*Real.exp (-L^2)) := by
  intro C K
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  let w := subordinatePoint u s E a
  let d (i : Fin n) := symmetricFill u i i
  let A (y : UpperEntries n) :=
    ∑ i, (inversePole d w i)^2/(n : ℂ)*deformedDiagonalSchurError u y s i E a
  let X (y : UpperEntries n) := ‖traceResolvent y E a-freeStieltjes u s E a‖^2
  let G : Set (UpperEntries n) := {y | ∀ i, ‖deformedDiagonalSchurError u y s i E a‖ ≤ B}
  let R := 32*B^4/a^6
  let P := 4/a^2
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha₀ := hh.trans_le ha
  have hNa := hNh.trans (mul_le_mul_of_nonneg_left ha hN.le)
  have hsaA : s ≤ a^2/4 := hsA.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hh.le ha 2) (by norm_num))
  have hC : 0 ≤ C := inv_nonneg.mpr hh.le
  have hR : 0 ≤ R := by unfold R; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hG : MeasurableSet G := by
    rw [show G = ⋂ i : Fin n, {y | ‖deformedDiagonalSchurError u y s i E a‖ ≤ B} by ext y; simp [G]]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (measurable_deformedDiagonalSchurError_largeHeight u i s E ha₀).norm measurable_const
  let H : Set (UpperEntries n) := {y | ∃ (j : Unit) (i : Fin n),
    deformedDiagonalSchurThreshold y s i E a L < ‖deformedDiagonalSchurError u y s i E a‖}
  have hSub : Gᶜ ⊆ H := by
    intro y hy
    simp only [G,mem_compl_iff,mem_ofPred_eq,not_forall,not_le] at hy
    obtain ⟨i, hi⟩ := hy
    exact ⟨(),i,(hThreshold y i).trans_lt hi⟩
  have hProb : μ.real Gᶜ ≤ (n : ℝ)*4*Real.exp (-L^2) :=
    (measureReal_mono hSub).trans (by
      simpa only [H,Fintype.card_unit,Nat.cast_one,one_mul] using
        measureReal_deformedDiagonal_grid_schurFailure_le u hu hs hL
          (fun _ : Unit => E) (fun _ => a) (fun _ => ha₀))
  have hw : a ≤ w.im := by
    change _ ≤ (subordinatePoint u s E a).im
    rw [subordinatePoint_im]
    exact le_add_of_nonneg_right (mul_nonneg hs.le (freeStieltjes_isSubordination hn u hs.le ha₀).1.le)
  have hFix : stieltjesVector d w = freeStieltjes u s E a :=
    (stieltjesVector_diagonal_subordinatePoint hn u hu hs.le ha₀).2
  have hFree : (freeStieltjes u s E a).im ≤ C :=
    (Complex.im_le_norm _).trans ((freeStieltjes_norm_le_inv_height hn u hs.le ha₀).trans (inv_anti₀ hh ha))
  have hX₁ (y : UpperEntries n) : ‖traceResolvent y E a-freeStieltjes u s E a‖ ≤ 2/a := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_traceResolvent_le_inv_height hn y E a ha₀)
      (freeStieltjes_norm_le_inv_height hn u hs.le ha₀)).trans_eq ?_)
    ring
  have hXcap (y : UpperEntries n) : X y ≤ P := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hX₁ y) 2).trans_eq ?_
    unfold P
    ring
  have hM : Measurable X :=
    (((continuous_traceResolvent E a ha₀.ne').measurable.sub_const _).norm).pow_const 2
  have hXi : Integrable X μ := (integrable_const P).mono' hM.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hXcap y)
  have hAi : Integrable (fun y => ‖A y‖^2) μ :=
    (memLp_finsetSum _ fun i _ => (memLp_deformedDiagonalSchurError u hs.le i E a ha₀).const_mul
      ((inversePole d w i)^2/(n : ℂ))).integrable_norm_pow'
  have hMain : (∫ y, ‖A y‖^2 ∂μ) ≤ K*(((n : ℝ)*a)⁻¹)^2 := by
    have h := integral_norm_sq_deformedDiagonalSchurErrorPoleAverage_le hn u hu hs.le E a ha₀ hNa w
      (freeStieltjes u s E a) hw (c := c) (A := C) (R := 2*C) hc
      (hct.trans (ha.trans hw)) hC (by positivity)
      (by rw [hFix]; exact hFree) hFree (bad := ∅) MeasurableSet.empty
      (by simp [ha₀.le]) (fun y _ => (hX₁ y).trans
        ((mul_le_mul_of_nonneg_left (inv_anti₀ hh ha) zero_le_two).trans_eq (by ring)))
    exact h
  let U (y : UpperEntries n) := 8*‖A y‖^2+R
  let V : UpperEntries n → ℝ := Gᶜ.indicator (fun _ => P)
  have hUi : Integrable U μ := (hAi.const_mul 8).add (integrable_const R)
  have hVi : Integrable V μ := (integrable_const P).indicator hG.compl
  have hXU (y : UpperEntries n) : X y ≤ U y+V y := by
    by_cases hy : y ∈ G
    · have he := norm_deformedTrace_sub_freeStieltjes_le_of_large_height hn u y hu hs.le ha₀ hsaA hB hy
      have hSq : X y ≤ (2*‖A y‖+4*B^2/a^3)^2 := pow_le_pow_left₀ (norm_nonneg _) he 2
      have hBound : (2*‖A y‖+4*B^2/a^3)^2 ≤ 8*‖A y‖^2+2*(4*B^2/a^3)^2 := by
        nlinarith only [sq_nonneg (2*‖A y‖-4*B^2/a^3)]
      have hEq : 2*(4*B^2/a^3)^2 = R := by unfold R; ring
      rw [hEq] at hBound
      exact (hSq.trans hBound).trans (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => hP) _))
    · rw [show V y = P from indicator_of_mem hy _]
      exact (hXcap y).trans (le_add_of_nonneg_left (by unfold U; positivity))
  change (∫ y, X y ∂μ) ≤ _
  refine (integral_mono hXi (hUi.add hVi) hXU).trans ?_
  rw [integral_add' hUi hVi,show (∫ y, U y ∂μ) = 8*(∫ y, ‖A y‖^2 ∂μ)+R by
    unfold U; rw [integral_add (hAi.const_mul 8) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul]]
  rw [show (∫ y, V y ∂μ) = P*μ.real Gᶜ by
    unfold V; rw [integral_indicator_const _ hG.compl,smul_eq_mul,mul_comm]]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hMain (by norm_num)) le_rfl)
    (mul_le_mul_of_nonneg_left hProb hP)).trans_eq ?_
  unfold P R
  simp only [inv_pow,div_eq_mul_inv]
  ring

/-- Uniform high-height local-law moment obtained from actual conditional
Gaussian row tails, the signed-averaged Schur term, and the exact remainder. -/
theorem integral_norm_sq_trace_sub_freeStieltjes_le_of_large_height
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {h s E a L : ℝ} (hh : 0 < h) (ha : h ≤ a) (hNh : 1 ≤ (n : ℝ)*h)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hst : s ≤ h) (hsA : s ≤ h^2/4) (hL : 1 ≤ L) :
    let C := h⁻¹
    let K := 3*(2*C+2*C*(C+2*C+3+C)+(2*C)^2)
    let B := 200006*L^2/Real.sqrt n
    (∫ y, ‖traceResolvent y E a-freeStieltjes u s E a‖^2 ∂gaussianFrom u s) ≤
      8*K/((n : ℝ)*a)^2+32*B^4/a^6+
        (4/a^2)*((n : ℝ)*4*Real.exp (-L^2)) := by
  intro C K B
  have h := integral_norm_sq_trace_sub_freeStieltjes_le_of_large_height_threshold
    hn u hu (E := E) hh ha hNh hs hsA hL (c := 1) (B := B) zero_lt_one
    (by simpa only [one_mul] using hst) (by unfold B; positivity)
    (fun y i => deformedDiagonalSchurThreshold_le_of_large_height y i hs.le hs₁ (hh.trans_le ha)
      (hst.trans ha) hL)
  simpa only [C,K,one_pow,div_one] using h

end LevyProbe
