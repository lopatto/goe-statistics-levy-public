module

public import Gaussian.DeformedShiftNativeLoopEvents
public import Gaussian.DeformedShiftT2MomentScales
public import Gaussian.DeformedShiftResponseMeanRadius
public import Gaussian.DeformedShiftT2DeletionRate
public import Gaussian.DeformedShiftExpectedDenominatorHeightMoments

/-! Applying the measured native loop events to both spectral arguments
proves the genuine T2 inner deletion residual's contour envelopes. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace LevyProbe

private theorem real_sqrt_wardScale {N a t : ℝ} (hN : 0 < N) (ha : 0 < a) :
    (t/N)*Real.sqrt (N/a^3) = t/Real.sqrt (N*a^3) := by
  have h := show Real.sqrt (N/a^3)*Real.sqrt (N*a^3) = N by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (N/a^3)*(N*a^3) = N^2 by field_simp [ha.ne'],Real.sqrt_sq hN.le]
  apply (eq_div_iff (Real.sqrt_pos.2 (by positivity)).ne').2
  rw [mul_assoc,h,div_mul_cancel₀ _ hN.ne']

/-- Under the original finite diagonal assumptions, the measured native
T2 under actual denominator and minor phases has the combined contour
error envelope uniformly at both signs and heights. -/
theorem eventually_norm_deformedShift_T2_deletionResidual_le_native_contour
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let H := 1/(16*A^2)
    let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
    ∃ W > 0, ∃ Cₐ Cᵦ : ℝ, 1 ≤ Cₐ ∧ 1 ≤ Cᵦ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ (f : ℝ → ℝ), Measurable f → ∀ (s : ℝ) (z q : ℂ),
          z.re ∈ Icc (E₀-r/4) (E₀+r/4) → q.re ∈ Icc (E₀-r/4) (E₀+r/4) →
          2*(n : ℝ)^(4*δ-1) ≤ |z.im| → 2*(n : ℝ)^(4*δ-1) ≤ |q.im| →
          |z.im| ≤ H/2 → |q.im| ≤ H/2 →
          let N := (n : ℝ)
          let K := W*N^δ+2
          let μ := gaussianFrom u t
          let a := |q.im|
          let L := a+t*(1/A)/2
          let L₀ := |z.im|+t*(1/A)/2
          let Bₐ := 4*A*Cₐ*(K+1)
          let Bᵦ := Cᵦ*(K+3)
          let F := deformedShiftSchurScale N t |z.im| / L₀
          let P (i : Fin n) := deformedShiftT2OuterWeight u t f i s z
          let Q (i : Fin n) := deformedShiftComplexDeletionCovariance μ i (P i) q-
            deformedShiftT2LinearDeletion u t i (P i) q
          ‖(∑ i, Q i/(deformedShiftMeanSchurDenominator u i t z)^2)/
            (1-deformedShiftExpectedSchurResponse u t z)‖ ≤
            (4*A*Cₐ*(K+1)/(b/2))*F*(
              Bₐ*Bᵦ*t/(L*a^2)+8*Bₐ^2*b⁻¹/(L*a)+
              8*Bₐ^2*(7+Bᵦ)*t/(L*a*Real.sqrt (N*a^3))) := by
  intro H b
  obtain ⟨W,hW,D,hD,hEvent⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hb : 0 < b := by unfold b; exact lt_min zero_lt_one (by positivity)
  obtain ⟨Cₐ,Cᵦ,hCₐ,hCᵦ,hMom⟩ := exists_deformedShift_T2_native_moment_scales hA₀.le
  refine ⟨W,hW,Cₐ,Cᵦ,hCₐ,hCᵦ,?_⟩
  filter_upwards [hEvent] with n hNEvents
  obtain ⟨hn,hEvent⟩ := hNEvents
  intro u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu f hf s z q hzE hqE hzLo hqLo hzHi hqHi
    N K μ a L L₀ Bₐ Bᵦ F P Q
  obtain ⟨ht,G,hG,hProb,hC⟩ := hEvent u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu
  obtain ⟨ha₀,ha₀₁,hNZ,hKZ,hRZ,hRZη,hClipZ,hWardZ,hFreeLoZ,hFreeHiZ,hRespZ,hStabZ,hPZ,hMeanZ,hLocZ,
    hDZ,hFloorZ,SZ,hSZ⟩ := hC z hzE hzLo hzHi
  obtain ⟨ha,ha₁,hNQ,hKQ,hRQ,hRQη,hClipQ,hWardQ,hFreeLoQ,hFreeHiQ,hRespQ,hStabQ,hPQ,hMeanQ,hLocQ,
    hDQ,hFloorQ,SQ,hSQ⟩ := hC q hqE hqLo hqHi
  have hz := abs_pos.mp ha₀
  have hq := abs_pos.mp ha
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by change 1 ≤ (n : ℝ); exact_mod_cast (Nat.succ_le_of_lt hn)
  have hK : 0 ≤ K := by unfold K; positivity
  have hL₀ : 0 < L₀ := by unfold L₀; positivity
  have hL : 0 < L := by unfold L; positivity
  let RZ := min (|z.im|/2) (r/4)
  let RQ := min (a/2) (r/4)
  have hCircleZ (i : Fin n) (w : UpperEntries n) (hw : w ∈ G) (v : ℂ)
      (hv : v ∈ insert z (Metric.sphere z RZ)) := hLocZ w hw i v
      (insert_subset_insert Metric.sphere_subset_closedBall hv)
  have hCircleQ (i : Fin n) (w : UpperEntries n) (hw : w ∈ G) (v : ℂ)
      (hv : v ∈ insert q (Metric.sphere q RQ)) := hLocQ w hw i v
      (insert_subset_insert Metric.sphere_subset_closedBall hv)
  let α₀ := Cₐ*(K+1)*deformedShiftSchurScale N t |z.im|
  let α := Cₐ*(K+1)*deformedShiftSchurScale N t a
  let β := Bᵦ*(t/Real.sqrt (N*a^3))
  let B₀ := b⁻¹+7*(t/Real.sqrt (N*a^3))
  have hα₀ : 0 ≤ α₀ := by unfold α₀ deformedShiftSchurScale; positivity
  have hα : 0 ≤ α := by unfold α deformedShiftSchurScale; positivity
  have hβ : 0 ≤ β := by unfold β Bᵦ; positivity
  have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
  have hProbQ : μ.real Gᶜ ≤ a/N := by
    refine hPQ.trans ?_
    simpa only [pow_one] using pow_le_pow_of_le_one (by positivity : 0 ≤ a/N)
      ((div_le_one hN).2 (ha₁.trans hN₁)) (by decide : 1 ≤ 16)
  have hMean (i : Fin n) : ‖1+(∫ w, deformedShiftSchurTraceResponse w i q.re q.im ∂μ)‖ ≤ B₀ := by
    have h := norm_one_add_integral_deformedShiftSchurTraceResponse_le_nativeRadius u hu i ht hq
      hK ha₁ hRQ hRQη hWardQ hRespQ hG hProbQ
      (fun w hw v hv => hCircleQ i w hw v (mem_insert_of_mem _ hv))
    refine h.trans_eq ?_
    change b⁻¹+7*(t/N)*Real.sqrt (N/a^3) = B₀
    unfold B₀
    rw [mul_assoc,real_sqrt_wardScale hN ha]
  have hWard : (∑ i, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2)/(n : ℝ) ≤ (4*A)/L₀ := by
    simpa only [L₀, zero_add, pow_one, deformedShiftMeanSchurDenominator] using
      deformedShift_expectedDenominator_heightWard_pow_le hn u hu ht hz (by positivity : 0 < 1/A) hK
        hFreeLoZ hFreeHiZ hG (fun w hw i => hLocZ w hw i z (mem_insert _ _)) 0 hMeanZ
  let C := α₀*(α*β+4*α^2*(B₀+β)/(L/2))
  have hSite (i : Fin n) : ‖Q i‖ ≤ C/‖deformedShiftMeanSchurDenominator u i t q‖^2 := by
    have hMZ := (hMom u hu i ht hz hK ha₀₁ hNZ hKZ hRZ hRZη hWardZ hFreeHiZ hG (hCircleZ i) hPZ).1
    obtain ⟨hMQ,hMB⟩ := hMom u hu i ht hq hK ha₁ hNQ hKQ hRQ hRQη hWardQ hFreeHiQ hG (hCircleQ i) hPQ
    have hL₂ : 0 < L/2 := half_pos hL
    have haL : a ≤ L := le_add_of_nonneg_right (by positivity)
    have hBad : μ.real (SQ i)ᶜ ≤ (a/(L/2))^4 := by
      refine ((hSQ i).2.2.1.trans (pow_le_pow_of_le_one (by positivity : 0 ≤ a/L)
        ((div_le_one hL).2 haL) (by decide : 4 ≤ 8))).trans ?_
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left ha.le hL₂ (half_le_self hL.le)) _
    have hFloor (w : UpperEntries n) (hw : w ∈ SQ i) := ((hSQ i).2.2.2 w hw).2
    have hMB' (k : ℕ) (hk : 0 < k) (h8 : k ≤ 8) :
        (∫ w, ‖deformedShiftSchurTraceResponse w i q.re q.im-
          (∫ v, deformedShiftSchurTraceResponse v i q.re q.im ∂μ)‖^k ∂μ) ≤ β^k := by
      refine (hMB k hk h8).trans_eq ?_
      unfold β Bᵦ
      rw [real_sqrt_wardScale hN ha]
    have h := norm_deformedShift_T2_siteDeletionResidual_le u hu i ht.le hz hq hf s
      (hSQ i).1 hL₂ hFloor hα₀ hα hβ hBad
      (hMZ 2 (by decide) (by decide)) (hMQ 4 (by decide) (by decide))
      (hMQ 8 (by decide) (by decide)) (hMQ 16 (by decide) (by decide))
      (hMB' 4 (by decide) (by decide)) (hMB' 8 (by decide) (by decide)) (hMean i)
    exact h.trans_eq (by unfold C; ring)
  have hC₀ : 0 ≤ C := by unfold C; positivity
  have hSum := norm_deformedShift_T2_sumSiteDeletionResidual_le hn u t f s z q hL₀ hL (half_pos hb)
    (show 0 ≤ 4*A by positivity) hC₀ hStabZ hWard hFloorQ hSite
  have hBound : α ≤ Bₐ*L/Real.sqrt (N*a) := by
    have h := deformedShiftSchurScale_le_heightTime_floor hN ht.le ha hA.le
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Cₐ*(K+1))).trans_eq ?_
    unfold Bₐ
    ring
  have hI : B₀+β ≤ b⁻¹+(7+Bᵦ)*t/Real.sqrt (N*a^3) := by unfold B₀ β; ring_nf; exact le_rfl
  have hF : 0 ≤ F := by unfold F deformedShiftSchurScale; positivity
  have hβ' : β ≤ Bᵦ*t/Real.sqrt (N*a^3) := by unfold β; ring_nf; exact le_rfl
  have hR := deformedShift_T2_deletionRate_le hN ha ht.le hL hα hβ hF (add_nonneg hB₀ hβ)
    (by unfold Bₐ; positivity) (by unfold Bᵦ; positivity) (inv_nonneg.mpr hb.le)
    (by unfold Bᵦ; positivity) hBound hβ' hI
  refine hSum.trans ?_
  refine (show (N*(4*A)/L₀)*(C/L^2)/(b/2) =
      (4*A*Cₐ*(K+1)/(b/2))*(N*F/L^2*(α*β+8*α^2*(B₀+β)/L)) by
    unfold C α₀ F
    ring).trans_le ?_
  exact (mul_le_mul_of_nonneg_left hR (by positivity)).trans_eq (by ring)

end LevyProbe
