module

public import Gaussian.FiniteFreeRealTimeContinuity
public import Gaussian.FiniteFreeBoundaryDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Differentiation of the finite physical branch along a real energy path. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem finiteFreeRealBranch_eq_ofReal_add_mul (v : ι → ℝ) {s : ℝ} (hs : 0 < s) (E : ℝ) :
    finiteFreeRealBranch v s E = (E : ℂ)+(s : ℂ)*finiteFreeRealStieltjes v s E := by
  rw [finiteFreeRealStieltjes,finiteFreeRealBranch_of_pos v hs]
  exact sub_eq_iff_eq_add.mp (characteristic_freeBranchPoint v hs (by rw [Complex.ofReal_im]))

private theorem characteristic_path_derivative (v : ι → ℝ) (z w : ℝ → ℂ)
    {S : Set ℝ} {s : ℝ} {z' : ℂ} (hs : 0 < s) (hZ : HasDerivWithinAt z z' S s)
    (hW : ContinuousWithinAt w S s) (hHeight : 0 < (w s).im)
    (hChar : ∀ t, 0 < t → w t = z t+(t : ℂ)*stieltjesVector v (w t))
    (hStab : 1-(s : ℂ)*inversePoleProductAverage v (w s) (w s) ≠ 0) :
    HasDerivWithinAt w ((z'+stieltjesVector v (w s))/
      (1-(s : ℂ)*inversePoleProductAverage v (w s) (w s))) S s := by
  let m := fun t => stieltjesVector v (w t)
  let k := fun t => inversePoleProductAverage v (w t) (w s)
  let d := fun t => (1 : ℂ)-(s : ℂ)*k t
  have hM : ContinuousWithinAt m S s :=
    (hasDerivAt_stieltjesVector_complex v hHeight).continuousAt.tendsto.comp hW
  have hK : ContinuousWithinAt k S s :=
    (continuousAt_inversePoleProductAverage_left v hHeight (w s)).tendsto.comp hW
  have hD : ContinuousWithinAt d S s := continuousWithinAt_const.sub (continuousWithinAt_const.mul hK)
  have hSet : 𝓝[S \ {s}] s ≤ 𝓝[S] s := nhdsWithin_mono _ sdiff_subset
  have hS : 𝓝[S \ {s}] s ≤ 𝓝 s := hSet.trans nhdsWithin_le_nhds
  have hESlope : Tendsto (slope z s) (𝓝[S \ {s}] s) (𝓝 z') :=
    hasDerivWithinAt_iff_tendsto_slope.mp hZ
  have hMlim : Tendsto m (𝓝[S \ {s}] s) (𝓝 (m s)) := hM.mono_left hSet
  have hDlim : Tendsto d (𝓝[S \ {s}] s) (𝓝 (d s)) := hD.mono_left hSet
  have hSlope : Tendsto (fun t => (slope z s t+m t)/(d t)) (𝓝[S \ {s}] s)
      (𝓝 ((z'+m s)/(d s))) := (hESlope.add hMlim).div hDlim hStab
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply hSlope.congr'
  have hNearHeight : ∀ᶠ t in 𝓝[S \ {s}] s, 0 < (w t).im :=
    ((Complex.continuous_im.continuousAt.comp_continuousWithinAt hW).eventually
      (lt_mem_nhds hHeight)).filter_mono hSet
  have hDS : d s ≠ 0 := hStab
  have hNearDen : ∀ᶠ t in 𝓝[S \ {s}] s, d t ≠ 0 :=
    (hD.eventually (isOpen_compl_singleton.mem_nhds hDS)).filter_mono hSet
  filter_upwards [hNearHeight,hNearDen,hS (Ioi_mem_nhds hs),
    self_mem_nhdsWithin (s := S \ {s}) (a := s)] with t hwt hdt ht hts
  have htc : ((t-s : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (show t ≠ s from hts.2))
  have hSt : m t-m s = (w t-w s)*k t :=
    stieltjesVector_sub_eq_mul_inversePoleProductAverage v hwt hHeight
  have hEq : (w t-w s)*d t = (z t-z s)+((t-s : ℝ) : ℂ)*m t := by
    dsimp only [d]
    push_cast
    linear_combination hChar t ht-hChar s hs+(s : ℂ)*hSt
  symm
  apply (eq_div_iff hdt).mpr
  simp only [slope_def_module,RCLike.real_smul_eq_coe_mul,RCLike.ofReal_inv]
  rw [mul_assoc,hEq,mul_add]
  congr 1
  change (((t-s : ℝ) : ℂ)⁻¹)*(((t-s : ℝ) : ℂ)*m t) = m t
  rw [← mul_assoc,inv_mul_cancel₀ htc,one_mul]

/-- Differentiate the real boundary characteristic in a moving energy
coordinate. Its positive internal height and stable slope suffice. -/
theorem hasDerivWithinAt_finiteFreeRealBranch_onPath (v : ι → ℝ) (E : ℝ → ℝ)
    {S : Set ℝ} {s E' : ℝ} (hs : 0 < s) (hE : HasDerivWithinAt E E' S s)
    (hHeight : 0 < (finiteFreeRealBranch v s (E s)).im)
    (hStab : 1-(s : ℂ)*inversePoleProductAverage v
      (finiteFreeRealBranch v s (E s)) (finiteFreeRealBranch v s (E s)) ≠ 0) :
    let w := fun t => finiteFreeRealBranch v t (E t)
    let m := fun t => finiteFreeRealStieltjes v t (E t)
    let K := inversePoleProductAverage v (w s) (w s)
    HasDerivWithinAt w (((E' : ℂ)+m s)/(1-(s : ℂ)*K)) S s := by
  intro w m K
  let z := fun t => (E t : ℂ)
  have hZ : HasDerivWithinAt z (E' : ℂ) S s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s hE
  have hPair : Tendsto (fun t : ℝ => (t,E t)) (𝓝[S] s) (𝓝 (s,E s)) :=
    continuousWithinAt_id.prodMk hE.continuousWithinAt
  have hJoint : Tendsto (fun p : ℝ×ℝ => finiteFreeRealBranch v p.1 p.2) (𝓝 (s,E s)) (𝓝 (w s)) :=
    continuousAt_finiteFreeRealBranch v (E := E s) hs
  have hW : ContinuousWithinAt w S s := hJoint.comp hPair
  exact characteristic_path_derivative v z w hs hZ hW hHeight
    (fun t ht => finiteFreeRealBranch_eq_ofReal_add_mul v ht (E t)) hStab

/-- The corresponding moving Stieltjes derivative, with its numerator
split into the speed of the moving energy and the transform. -/
theorem hasDerivWithinAt_finiteFreeRealStieltjes_onPath (v : ι → ℝ) (E : ℝ → ℝ)
    {S : Set ℝ} {s E' : ℝ} (hs : 0 < s) (hE : HasDerivWithinAt E E' S s)
    (hHeight : 0 < (finiteFreeRealBranch v s (E s)).im)
    (hStab : 1-(s : ℂ)*inversePoleProductAverage v
      (finiteFreeRealBranch v s (E s)) (finiteFreeRealBranch v s (E s)) ≠ 0) :
    let w := fun t => finiteFreeRealBranch v t (E t)
    let m := fun t => finiteFreeRealStieltjes v t (E t)
    let K := inversePoleProductAverage v (w s) (w s)
    HasDerivWithinAt m ((K/(1-(s : ℂ)*K))*((E' : ℂ)+m s)) S s := by
  intro w m K
  have hW := hasDerivWithinAt_finiteFreeRealBranch_onPath v E hs hE hHeight hStab
  have hM := (hasDerivAt_stieltjesVector_complex v hHeight).comp_hasDerivWithinAt s hW
  change HasDerivWithinAt m (K*(((E' : ℂ)+m s)/(1-(s : ℂ)*K))) S s at hM
  have hCoeff : K*(((E' : ℂ)+m s)/(1-(s : ℂ)*K)) =
      (K/(1-(s : ℂ)*K))*((E' : ℂ)+m s) := by
    simp only [div_eq_mul_inv]
    ring
  rwa [hCoeff] at hM

end LevyProbe
