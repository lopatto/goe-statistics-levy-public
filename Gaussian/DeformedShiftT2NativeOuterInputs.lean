module

public import Gaussian.DeformedShiftNativeLoopEvents
public import Gaussian.DeformedShiftT2MomentScales
public import Gaussian.DeformedShiftExpectedDenominatorHeightMoments
public import Gaussian.DeformedShiftT2NearAxisSolved

/-! Both native T2 height remainders use the same actual expected Ward
sum, stable loop denominator, and measured Schur second moment. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

set_option maxHeartbeats 650000 in
theorem eventually_exists_deformedShift_native_T2_outer_inputs
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let h := 1/(32*A^2)
    let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      0 < n ∧ ∀ (u : UpperEntries n) (r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n:ℝ)^(δ-1) ≤ η₀ → (n:ℝ)^(2*δ)*η₀ < r →
        RegularAt u 0 r η₀ 1 A → (n:ℝ)^δ*η₀ ≤ t → t ≤ (n:ℝ)^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        0 < t ∧ ∀ z : ℂ, z.re ∈ Icc (-(r/4)) (r/4) →
          2*(n:ℝ)^(4*δ-1) ≤ |z.im| → |z.im| ≤ h →
          let μ := gaussianFrom u t
          let N := (n:ℝ)
          let a := |z.im|
          let L := a+t/(2*A)
          b/2 ≤ ‖1-deformedShiftExpectedSchurResponse u t z‖ ∧
          (∑ i : Fin n, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2)/N ≤ (4*A)/L ∧
          ∀ i : Fin n,
            Real.sqrt (∫ w, ‖deformedShiftSchurDenominator w i z.re z.im-
              deformedShiftMeanSchurDenominator u i t z‖^2 ∂μ) ≤
                C*N^δ*deformedShiftSchurScale N t a := by
  intro h b
  have hA₀ := zero_lt_one.trans hA
  obtain ⟨W,hW,D,hD,hLoop⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  obtain ⟨C,E,hC,hE,hMom⟩ := exists_deformedShift_T2_native_moment_scales hA₀.le
  refine ⟨C*(W+3),mul_pos (zero_lt_one.trans_le hC) (by positivity),?_⟩
  filter_upwards [hLoop] with n hLoop
  obtain ⟨hn,hLoop⟩ := hLoop
  refine ⟨hn,?_⟩
  intro u r η₀ t hr hr₁ hLo hWall hReg htLo htHi hu
  obtain ⟨ht,G,hG,hProb,hPoint⟩ := hLoop u 0 r η₀ t hr hr₁ hLo hWall hReg htLo htHi hu
  refine ⟨ht,?_⟩
  intro z hzX hzY hzH μ N a L
  let K := W*N^δ+2
  let R := min (a/2) (r/4)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hK : 0 ≤ K := by unfold K; positivity
  have hHeight : h = (1/(16*A^2))/2 := by unfold h; ring
  have hPt := hPoint z (by simpa only [zero_sub,zero_add] using hzX) hzY (hHeight ▸ hzH)
  obtain ⟨ha,ha₁,hNa,hKSize,hR,hRη,_,hClip,hFreeLo,hFreeHi,_,hStable,hProb16,hMean,hLoc,_,_,_⟩ := hPt
  have hz := abs_pos.mp ha
  refine ⟨hStable,?_,?_⟩
  · have hWard := deformedShift_expectedDenominator_heightWard_pow_le hn u hu ht hz
      (by positivity : 0 < 1/A) hK hFreeLo hFreeHi hG (fun w hw i => hLoc w hw i z (mem_insert _ _)) 0 hMean
    have hEq : |z.im|+t*(1/A)/2=L := by unfold L a; ring
    simpa only [N,zero_add,pow_one,deformedShiftMeanSchurDenominator,hEq] using hWard
  · intro i
    have hQ := (hMom u hu i ht hz hK ha₁ hNa hKSize hR hRη hClip hFreeHi hG
      (fun w hw v hv => hLoc w hw i v (insert_subset_insert Metric.sphere_subset_closedBall hv))
      hProb16).1 2 (by decide) (by decide)
    let F := deformedShiftSchurScale N t a
    have hF : 0 ≤ F := by unfold F deformedShiftSchurScale; positivity
    have hRoot :
        Real.sqrt (∫ w, ‖deformedShiftSchurDenominator w i z.re z.im-
          deformedShiftMeanSchurDenominator u i t z‖^2 ∂μ) ≤ C*(K+1)*F :=
      (Real.sqrt_le_sqrt hQ).trans_eq (Real.sqrt_sq (by positivity))
    refine hRoot.trans ?_
    have hGain : 1 ≤ N^δ := Real.one_le_rpow hN₁ hδ.le
    have hScale : K+1 ≤ (W+3)*N^δ := by
      unfold K
      nlinarith only [hGain]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale (by positivity)) hF)).trans_eq (by ring)

theorem norm_deformedShiftT2OuterWeight_eq_centered_denominator
    {n : ℕ} (u : UpperEntries n) (t : ℝ) (f : ℝ → ℝ) (i : Fin n) (s : ℝ) (z : ℂ)
    (w : UpperEntries n) :
    ‖deformedShiftT2OuterWeight u t f i s z w‖ =
      ‖deformedShiftSchurDenominator w i z.re z.im-deformedShiftMeanSchurDenominator u i t z‖ := by
  unfold deformedShiftT2OuterWeight
  rw [norm_mul,norm_deformedShiftMinorPhase,one_mul]

end LevyProbe
