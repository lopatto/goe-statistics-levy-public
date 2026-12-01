module

public import Gaussian.ShortRangeBlockMassTail
public import Gaussian.ShortRangePointSourceSmoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The block-average comparison for a rescaled cutoff kernel column. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix NNReal

namespace LevyProbe

/-- `universalityperturbation2`: a buffered observation block captures
nearly the same mass from an evolved point source and its continuum
smoothing. This works with rigidity only inside the observation block.
The weights use the same total counting mass at both times. -/
theorem ShortRangeKernelOn.abs_profile_blockComparison_le {n : ℕ}
    {rate : ℝ → Fin n → Fin n → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ rate u i j)
    {s first t : ℝ} (hs : s ∈ Icc a b) (hFirst : first ∈ Icc s b) (ht : t ∈ Icc s b)
    (center source : Fin n) {radius initialRadius margin : ℕ} (hInitialRadius : 0 < initialRadius)
    (hMargin : 0 < margin) (hBuffer : Nat.dist center.val source.val + initialRadius + margin ≤ radius)
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (origin : ℝ) {mesh rigidity count : ℝ} (hMesh : 0 < mesh) (hRigidity : 0 ≤ rigidity) (hCount : 0 < count)
    (hSmall : rigidity ≤ Real.pi * (density : ℝ) * (time : ℝ)) (position : Fin n → ℝ)
    (hRigid : ∀ i ∈ shortRangeIndexBlock center radius, |position i - flatParticleGrid origin mesh i| ≤ rigidity)
    {R : ℝ} (hEndpoint : ∀ j ∈ shortRangeIndexBlock source initialRadius,
      R < flatParticleGrid origin mesh j - origin ∧
      R < origin+(n : ℝ)*mesh-flatParticleGrid origin mesh j)
    {startTail observeTail : ℝ} (hST : 0 ≤ startTail) (hOT : 0 ≤ observeTail)
    (hStartDecay : ∀ i, initialRadius < Nat.dist source.val i.val →
      U s first i source ≤ startTail * ((Nat.dist source.val i.val : ℝ)^2)⁻¹)
    (hObserveDecay : ∀ i, margin < Nat.dist source.val i.val →
      U s t i source ≤ observeTail * ((Nat.dist source.val i.val : ℝ)^2)⁻¹) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    let w (i : Fin n) := count * U s first i source
    let f (i : Fin n) := truncatedCauchyGridSmoothing time density cutoff origin mesh w (position i)
    let block := shortRangeIndexBlock center radius
    |count⁻¹ * ((∑ i ∈ block, count * U s t i source) - (∑ i ∈ block, f i))| ≤
      observeTail * (2 / (margin : ℝ)) +
      ((9 * Real.exp (u * (Real.pi + 1)) * (rigidity / (γ : ℝ))) * (1 + mesh / (γ : ℝ)) +
        (mesh * (3 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)) +
          2 * Real.exp ((2 * (time : ℝ) * (density : ℝ) - R) / (cutoff : ℝ))) +
        (2 * (density : ℝ) * (time : ℝ) * Real.exp u / mesh) * (2 / (margin : ℝ))) +
      (1 + Real.exp u * (3 * (1 + mesh / (γ : ℝ)))) * (startTail * (2 / (initialRadius : ℝ))) := by
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let block := shortRangeIndexBlock center radius
  let near := shortRangeIndexBlock source initialRadius
  let w (i : Fin n) := count * U s first i source
  let v (i : Fin n) := count * U s t i source
  let P := sampledTruncatedCauchyKernel time density cutoff origin mesh position
  let e := (9 * Real.exp (u * (Real.pi + 1)) * (rigidity / (γ : ℝ))) * (1 + mesh / (γ : ℝ)) +
    (mesh * (3 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)) +
      2 * Real.exp ((2 * (time : ℝ) * (density : ℝ) - R) / (cutoff : ℝ))) +
    (2 * (density : ℝ) * (time : ℝ) * Real.exp u / mesh) * (2 / (margin : ℝ))
  let M := Real.exp u * (3 * (1 + mesh / (γ : ℝ)))
  have hWsum : (∑ i, w i) = count := hU.sum_scaled_column hSym hs hFirst source count
  have hVsum : (∑ i, v i) = count := hU.sum_scaled_column hSym hs ht source count
  have hW (i : Fin n) : 0 ≤ w i := mul_nonneg hCount.le (hU.nonneg hSym hRate hs hFirst i source)
  have hV (i : Fin n) : 0 ≤ v i := mul_nonneg hCount.le (hU.nonneg hSym hRate hs ht i source)
  have hNear (j : Fin n) (hj : j ∈ near) : |(∑ i ∈ block, P i j)-1| ≤ e := by
    have hd : Nat.dist source.val j.val ≤ initialRadius := (Finset.mem_filter.mp hj).2
    have hTri := Nat.dist.triangle_inequality center.val source.val j.val
    have hBuffer' : Nat.dist center.val j.val+margin ≤ radius := by omega
    exact abs_sampledTruncatedCauchyKernel_blockColumn_sub_one_le hTime hDensity hCutoff center j hMargin
      hBuffer' origin hMesh hRigidity hSmall position hRigid (hEndpoint j hj).1 (hEndpoint j hj).2
  have hFar (j : Fin n) (_ : j ∉ near) : |(∑ i ∈ block, P i j)-1| ≤ 1+M := by
    have hUpper : (∑ i ∈ block, P i j) ≤ M := sampledTruncatedCauchyKernel_blockColumn_le hTime hDensity hCutoff
      block j origin hMesh.le position (fun i hi => (hRigid i hi).trans hSmall)
    have hPos : 0 ≤ ∑ i ∈ block, P i j := Finset.sum_nonneg fun i _ =>
      sampledTruncatedCauchyKernel_nonneg hTime hDensity hCutoff origin hMesh.le position i j
    rw [abs_le]
    refine ⟨?_,?_⟩ <;> linarith only [hUpper,hPos]
  have hOutside : count⁻¹ * (∑ i ∈ Finset.univ \ block, v i) ≤ observeTail * (2 / (margin : ℝ)) := by
    have hBuffer' : Nat.dist center.val source.val + margin ≤ radius := by omega
    have h := sum_shortRangeIndexBlock_compl_le_of_invSq (fun i => U s t i source) center source hMargin
      hBuffer' hOT (fun i => hU.nonneg hSym hRate hs ht i source) hObserveDecay
    simp only [v, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hCount.ne', one_mul]
    exact h
  have hInputTail : count⁻¹ * (∑ i ∈ Finset.univ \ near, w i) ≤ startTail * (2 / (initialRadius : ℝ)) := by
    have hBuffer' : Nat.dist source.val source.val + initialRadius ≤ initialRadius := by simp
    have h := sum_shortRangeIndexBlock_compl_le_of_invSq (fun i => U s first i source) source source hInitialRadius
      hBuffer' hST (fun i => hU.nonneg hSym hRate hs hFirst i source) hStartDecay
    simp only [w, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hCount.ne', one_mul]
    exact h
  have h := abs_shortRangeBlock_mass_sub_smoothed_le block near P v w (inv_nonneg.mpr hCount.le)
    (by dsimp only [e]; positivity) (by dsimp only [M]; positivity) hV hW (hVsum.trans hWsum.symm) hNear hFar hOutside hInputTail
  simp only [hWsum, inv_mul_cancel₀ hCount.ne', mul_one] at h
  change |count⁻¹ * ((∑ i ∈ block, v i) -
    (∑ i ∈ block, truncatedCauchyGridSmoothing time density cutoff origin mesh w (position i)))| ≤ _
  simp_rw [truncatedCauchyGridSmoothing_at_position]
  exact h

end LevyProbe
