module

public import Gaussian.FiniteFreeSecondDerivative
public import Gaussian.NativeQuantileCumulatives

/-! Quantitative second derivative of the actual native free boundary density. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The actual boundary density differentiates twice at every real point
with a positive internal height and nonzero scalar stability factor. -/
theorem hasDerivAt_deriv_freeDensity_native_real {n : ℕ} [Nonempty (Fin n)]
    (u : UpperEntries n) {s : ℝ} (hs : 0 < s) (E : ℝ)
    (hHeight : 0 < (freeBranchPoint (eigenvalue u) hs (E : ℂ)).im)
    (hStab : 1-(s : ℂ)*inversePoleProductAverage (eigenvalue u)
      (freeBranchPoint (eigenvalue u) hs (E : ℂ)) (freeBranchPoint (eigenvalue u) hs (E : ℂ)) ≠ 0) :
    let w := freeBranchPoint (eigenvalue u) hs (E : ℂ)
    let K := inversePoleProductAverage (eigenvalue u) w w
    HasDerivAt (deriv (freeDensity u s))
      ((2*inversePoleCubeAverage (eigenvalue u) w/(1-(s : ℂ)*K)^3).im/Real.pi) E := by
  intro w₀ K
  let v := eigenvalue u
  let w := fun e : ℝ => freeBranchPoint v hs (e : ℂ)
  let f := fun e => stieltjesVector v (w e)
  let d := fun e => (1 : ℂ)-(s : ℂ)*inversePoleProductAverage v (w e) (w e)
  have hSec := hasDerivAt_deriv_freeBranchStieltjes_real v hs E hHeight hStab
  have hDf := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt E hSec).div_const Real.pi
  have hn : 0 < n := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin n))).isLt
  have hρ : (fun e => (f e).im/Real.pi) = freeDensity u s := by
    funext e
    exact im_stieltjesVector_freeBranchPoint_div_pi_eq_freeDensity hn u hs e
  have hW : HasDerivAt w (d E)⁻¹ E := hasDerivAt_freeBranchPoint_real v hs E hHeight hStab
  have hA := ((hasDerivAt_inversePoleProductAverage_diag v hHeight).comp E hW).continuousAt
  have hC : ContinuousAt d E := continuousAt_const.sub
    (continuousAt_const.mul (show ContinuousAt (fun e => inversePoleProductAverage v (w e) (w e)) E
      from hA))
  have hH : ∀ᶠ e in 𝓝 E, 0 < (w e).im :=
    (Complex.continuous_im.continuousAt.comp hW.continuousAt).eventually (lt_mem_nhds hHeight)
  have hRight : HasDerivAt (fun e => (deriv f e).im/Real.pi)
      ((2*inversePoleCubeAverage v w₀/(1-(s : ℂ)*K)^3).im/Real.pi) E := by
    simpa only [Complex.imCLM_apply,Function.comp_apply] using hDf
  apply hRight.congr_of_eventuallyEq
  filter_upwards [hH,hC.eventually_ne hStab] with e he hd
  have hD := hasDerivAt_freeBranchStieltjes_real v hs e he hd
  have hρD := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt e hD).div_const Real.pi
  have hy : HasDerivAt (fun x => (f x).im/Real.pi) ((deriv f e).im/Real.pi) e := by
    have hEq := hD.deriv
    change deriv f e = inversePoleProductAverage v (w e) (w e)/d e at hEq
    simpa only [hEq,Complex.imCLM_apply,Function.comp_apply] using hρD
  rw [hρ] at hy
  exact hy.deriv

/-- A uniform lower density and real stability margin imply the
source-scale `s^(-2)` bound for the actual second density derivative. -/
theorem abs_deriv_deriv_freeDensity_native_real_le {n : ℕ} [Nonempty (Fin n)]
    (u : UpperEntries n) {s c b : ℝ} (hs : 0 < s) (hc : 0 < c) (hb : 0 < b) (E : ℝ)
    (hIm : c ≤ (stieltjesVector (eigenvalue u) (freeBranchPoint (eigenvalue u) hs (E : ℂ))).im)
    (hStab : b ≤ (1-(s : ℂ)*inversePoleProductAverage (eigenvalue u)
      (freeBranchPoint (eigenvalue u) hs (E : ℂ)) (freeBranchPoint (eigenvalue u) hs (E : ℂ))).re) :
    |deriv (deriv (freeDensity u s)) E| ≤ 2/(s^2*c*b^3*Real.pi) := by
  let v := eigenvalue u
  let w := freeBranchPoint v hs (E : ℂ)
  let m := stieltjesVector v w
  let D := (1 : ℂ)-(s : ℂ)*inversePoleProductAverage v w w
  let B := inversePoleCubeAverage v w
  have hM : 0 < m.im := hc.trans_le hIm
  have hChar : w-(s : ℂ)*m = (E : ℂ) :=
    characteristic_freeBranchPoint v hs (by rw [Complex.ofReal_im])
  have hImEq : w.im = s*m.im := by
    have h := congrArg Complex.im hChar
    rw [Complex.sub_im,Complex.im_ofReal_mul,Complex.ofReal_im] at h
    linarith only [h]
  have hHeight : 0 < w.im := hImEq ▸ mul_pos hs hM
  have hDen : b ≤ ‖D‖ := hStab.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hNon : D ≠ 0 := norm_pos_iff.mp (hb.trans_le hDen)
  have hDer := hasDerivAt_deriv_freeDensity_native_real u hs E hHeight hNon
  have hCube : ‖B‖ ≤ (s^2*c)⁻¹ := by
    refine (norm_inversePoleCubeAverage_le_im_div_sq v hHeight).trans ?_
    change m.im/w.im^2 ≤ _
    rw [hImEq,show m.im/(s*m.im)^2 = (s^2*m.im)⁻¹ by field_simp [hs.ne',hM.ne']]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hIm (sq_nonneg _))
  rw [hDer.deriv,abs_div,abs_of_pos Real.pi_pos]
  refine (div_le_div_of_nonneg_right (Complex.abs_im_le_norm ((2 : ℂ)*B/D^3))
    Real.pi_pos.le).trans ?_
  change ‖(2 : ℂ)*B/D^3‖/Real.pi ≤ _
  rw [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
  calc
    _ ≤ (2*(s^2*c)⁻¹/b^3)/Real.pi := by
      apply div_le_div_of_nonneg_right _ Real.pi_pos.le
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCube (by norm_num))
        (pow_nonneg (norm_nonneg _) _)).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hb _) (pow_le_pow_left₀ hb.le hDen _))
    _ = _ := by ring

end LevyProbe
