module

public import Gaussian.FiniteNativeQuantileTime
public import Gaussian.FiniteFreeRealPathDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! The density at a fixed native rank has a time derivative with no logarithmic loss. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- At a fixed classical rank, the real transport velocity cancels the
real transform in the time derivative of the density. -/
theorem hasDerivWithinAt_freeDensity_freeClassicalLocation_time {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (i : Fin n) {S : Set ℝ} {s lo hi : ℝ} (hs : s ∈ S)
    (hTimes : ∀ b ∈ S, 0 < b) (hWindow : ∀ b ∈ S, freeClassicalLocation u b i ∈ Ioo lo hi)
    (hDensity : ∀ b ∈ S, ∀ e ∈ Ioo lo hi, 0 < freeDensity u b e) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    let w := finiteFreeRealBranch (eigenvalue u) s (freeClassicalLocation u s i)
    let K := inversePoleProductAverage (eigenvalue u) w w
    1-(s : ℂ)*K ≠ 0 →
    HasDerivWithinAt (fun b => freeDensity u b (freeClassicalLocation u b i))
      (freeDensity u s (freeClassicalLocation u s i)*(K/(1-(s : ℂ)*K)).re) S s := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro w K hStab
  let v := eigenvalue u
  let E := fun b => freeClassicalLocation u b i
  let m := fun b => finiteFreeRealStieltjes v b (E b)
  have hTime := hTimes s hs
  have hR (b : ℝ) (hb : b ∈ S) : (m b).im/Real.pi = freeDensity u b (E b) :=
    im_finiteFreeRealStieltjes_div_pi_eq_freeDensity hn u (hTimes b hb) (E b)
  have hM : 0 < (m s).im := (div_pos_iff_of_pos_right Real.pi_pos).mp
    ((hR s hs).trans_gt (hDensity s hs _ (hWindow s hs)))
  have hw : 0 < w.im := by
    change 0 < (finiteFreeRealBranch v s (E s)).im
    rw [finiteFreeRealBranch_eq_ofReal_add_mul v hTime,Complex.add_im,Complex.ofReal_im,
      Complex.im_ofReal_mul,zero_add]
    exact mul_pos hTime hM
  have hE := hasDerivWithinAt_freeClassicalLocation_time hn u i hs hTimes hWindow hDensity
  have hDer := hasDerivWithinAt_finiteFreeRealStieltjes_onPath v E hTime hE hw hStab
  let R := K/(1-(s : ℂ)*K)
  have hD : HasDerivWithinAt m (R*(((-((m s).re) : ℝ):ℂ)+m s)) S s := hDer
  have hCancel : ((-((m s).re) : ℝ):ℂ)+m s = ((m s).im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have hDin : HasDerivWithinAt m (R*(((m s).im:ℂ)*Complex.I)) S s := by
    simpa only [hCancel] using hD
  have hReal := (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s hDin).div_const Real.pi
  have hCoeff : (R*(((m s).im:ℂ)*Complex.I)).im/Real.pi =
      freeDensity u s (E s)*R.re := by
    rw [← hR s hs]
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_im,Complex.I_re]
    ring
  change HasDerivWithinAt (fun b => (m b).im/Real.pi)
    ((R*(((m s).im:ℂ)*Complex.I)).im/Real.pi) S s at hReal
  rw [hCoeff] at hReal
  exact hReal.congr_of_mem (fun b hb => (hR b hb).symm) hs

/-- Absolute material derivative estimate at one stable interior rank. -/
theorem abs_freeDensity_freeClassicalLocation_timeDerivative_le {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (i : Fin n) {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hDensity : 0 < freeDensity u s (freeClassicalLocation u s i)) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    let w := finiteFreeRealBranch (eigenvalue u) s (freeClassicalLocation u s i)
    let K := inversePoleProductAverage (eigenvalue u) w w
    b ≤ (1-(s : ℂ)*K).re →
    |freeDensity u s (freeClassicalLocation u s i)*(K/(1-(s : ℂ)*K)).re| ≤
      freeDensity u s (freeClassicalLocation u s i)/(b*s) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro w K hStable
  let E := freeClassicalLocation u s i
  let m := finiteFreeRealStieltjes (eigenvalue u) s E
  let D := (1 : ℂ)-(s : ℂ)*K
  have hM : 0 < m.im := (div_pos_iff_of_pos_right Real.pi_pos).mp
    ((im_finiteFreeRealStieltjes_div_pi_eq_freeDensity hn u hs E).trans_gt hDensity)
  have hIm : w.im = s*m.im := by
    change (finiteFreeRealBranch (eigenvalue u) s E).im = _
    rw [finiteFreeRealBranch_eq_ofReal_add_mul _ hs,Complex.add_im,Complex.ofReal_im,
      Complex.im_ofReal_mul,zero_add]
  have hw : 0 < w.im := by rw [hIm]; exact mul_pos hs hM
  have hK : ‖K‖ ≤ s⁻¹ := by
    refine (norm_inversePoleProductAverage_self_le_im_ratio (eigenvalue u) hw).trans_eq ?_
    change m.im/w.im=s⁻¹
    rw [hIm]
    field_simp [hs.ne',hM.ne']
  have hD : b ≤ ‖D‖ := hStable.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [abs_mul,abs_of_pos hDensity]
  apply (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hDensity.le).trans
  rw [norm_div]
  calc
    _ ≤ freeDensity u s E*(s⁻¹/b) :=
      mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right hK (hb.trans_le hD).le).trans
          (div_le_div_of_nonneg_left (by positivity) hb hD)) hDensity.le
    _ = _ := by ring

end LevyProbe
