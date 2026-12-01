module

public import Gaussian.DeformedShiftT2LinearWick
public import Gaussian.DeformedShiftT2WickRate
public import Gaussian.DeformedShiftNativeLoopEvents
public import Gaussian.DeformedShiftResponseMeanRadius
import Gaussian.GOEConditioning

/-! The actual clipped conditional Wick replacement, summed using the
outer expected inverse-square Ward mass. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The Wick remainder after the true linear deletion has been
contracted at the actual conditional minor phase. -/
def deformedShiftT2WickRemainderKernel {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f : ℝ → ℝ) (s : ℝ) (z q : ℂ) : ℂ :=
  (∑ i, (deformedShiftT2LinearDeletion u t i
      (deformedShiftT2OuterWeight u t f i s z) q-
      (n : ℂ)⁻¹*deformedShiftT2LinearWick u t f i s z q)/
      (deformedShiftMeanSchurDenominator u i t z)^2)/
    (1-deformedShiftExpectedSchurResponse u t z)

/-- Both native heights, including mixed signs, give the actual
Wick replacement with one outer and the two clipped inner factors. -/
theorem eventually_norm_deformedShiftT2_wickRemainder_le_native_contour
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let H := 1/(16*A^2)
    let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
    ∃ W > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ (f : ℝ → ℝ), Measurable f → ∀ (s : ℝ) (z q : ℂ),
          z.re ∈ Icc (E₀-r/4) (E₀+r/4) → q.re ∈ Icc (E₀-r/4) (E₀+r/4) →
          2*(n : ℝ)^(4*δ-1) ≤ |z.im| → 2*(n : ℝ)^(4*δ-1) ≤ |q.im| →
          |z.im| ≤ H/2 → |q.im| ≤ H/2 → z ≠ q →
          let N := (n : ℝ)
          let K := W*N^δ+2
          let a := |z.im|
          let v := |q.im|
          let R := min (v/2) (r/4)
          let L₀ := a+t*(1/A)/2
          let L := v+t*(1/A)/2
          ‖deformedShiftT2WickRemainderKernel u t f s z q‖ ≤
            (4*A/(b/2))*(200*(K+3)^2/(N*a*L₀))*(
              t^2/(L*R^2)+t^2/(L^2*R)*(b⁻¹+7*(t/N)*Real.sqrt (N/v^3))) := by
  intro H b
  obtain ⟨W,hW,C,hC,hEvent⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hb : 0 < b := by unfold b; exact lt_min zero_lt_one (by positivity)
  refine ⟨W,hW,?_⟩
  filter_upwards [hEvent] with n hNEvents
  obtain ⟨hn,hEvent⟩ := hNEvents
  intro u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu f hf s z q hzE hqE hzLo hqLo hzHi hqHi hne
    N K a v R L₀ L
  obtain ⟨ht,G,hG,hProb,hC⟩ := hEvent u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu
  obtain ⟨ha,ha₁,hNZ,hKZ,hRZ,hRZη,hClipZ,hWardZ,hFreeLoZ,hFreeHiZ,hRespZ,hStabZ,hPZ,hMeanZ,hLocZ,
    hDZ,hFloorZ,SZ,hSZ⟩ := hC z hzE hzLo hzHi
  obtain ⟨hv,hv₁,hNQ,hKQ,hRQ,hRQη,hClipQ,hWardQ,hFreeLoQ,hFreeHiQ,hRespQ,hStabQ,hPQ,hMeanQ,hLocQ,
    hDQ,hFloorQ,SQ,hSQ⟩ := hC q hqE hqLo hqHi
  let μ := gaussianFrom u t
  let a₀ (j : Fin n) := deformedShiftMeanSchurDenominator u j t z
  let A₀ (j : Fin n) := deformedShiftMeanSchurDenominator u j t q
  let B₀ := b⁻¹+7*(t/N)*Real.sqrt (N/v^3)
  let E := t^2/(L*R^2)+t^2/(L^2*R)*B₀
  let D := 200*(K+3)^2/(N^2*a)*E
  let T (j : Fin n) := deformedShiftT2LinearDeletion u t j (deformedShiftT2OuterWeight u t f j s z) q-
    (n : ℂ)⁻¹*deformedShiftT2LinearWick u t f j s z q
  let Q := 1-deformedShiftExpectedSchurResponse u t z
  have hz := abs_pos.mp ha
  have hq := abs_pos.mp hv
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by change 1 ≤ (n : ℝ); exact_mod_cast (Nat.succ_le_of_lt hn)
  have hK : 0 ≤ K := by unfold K; positivity
  have hL₀ : 0 < L₀ := by unfold L₀; positivity
  have hL : 0 < L := by unfold L; positivity
  have hR : 0 < R := hRQ
  have hR' : R ≤ v/2 := hRQη
  have hp : μ.real Gᶜ ≤ 1/N^2 := by
    have h₁ : a/N ≤ 1 := (div_le_one hN).2 (ha₁.trans hN₁)
    refine (hPZ.trans (pow_le_pow_of_le_one (by positivity) h₁ (by decide : (2:ℕ) ≤ 16))).trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_right (pow_le_one₀ ha.le ha₁) (by positivity)
  have hp' : μ.real Gᶜ ≤ 1/N := by
    refine hp.trans (div_le_div_of_nonneg_left zero_le_one hN ?_)
    exact le_self_pow₀ hN₁ (by decide)
  have hpQ : μ.real Gᶜ ≤ v/N := by
    refine hPQ.trans ?_
    simpa only [pow_one] using pow_le_pow_of_le_one (by positivity : 0 ≤ v/N)
      ((div_le_one hN).2 (hv₁.trans hN₁)) (by decide : (1:ℕ) ≤ 16)
  have hMeanB (j : Fin n) : ‖1+(∫ w, deformedShiftSchurTraceResponse w j q.re q.im ∂μ)‖ ≤ B₀ :=
    norm_one_add_integral_deformedShiftSchurTraceResponse_le_nativeRadius u hu j ht hq hK hv₁
      hRQ hRQη hWardQ hRespQ hG hpQ
      (fun w hw w₀ hw₀ => hLocQ w hw j w₀ (mem_insert_of_mem _ (Metric.sphere_subset_closedBall hw₀)))
  have hLocal (j : Fin n) (w : UpperEntries n) (hw : w ∈ G) (x : ℂ)
      (hx : x ∈ insert z (Metric.closedBall q R)) :
      ‖normalizedMinorResolventTrace w j x.re x.im-deformedFreeStieltjesComplex u t x‖ ≤ K/(N*|x.im|) := by
    rcases Set.mem_insert_iff.mp hx with he | he
    · subst x
      exact hLocZ w hw j z (mem_insert _ _)
    · exact hLocQ w hw j x (mem_insert_of_mem _ he)
  have hScale := deformedShift_T2_wickRates_le hN ha hv hR (hR'.trans (half_le_self hv.le)) ht.le hK hp'
  have hSite (j : Fin n) : ‖T j‖ ≤ D := by
    let V := deformedShiftT2LinearDeletion u t j (deformedShiftT2OuterWeight u t f j s z) q
    let Lw := deformedShiftT2LinearWick u t f j s z q
    have h := norm_deformedShiftT2LinearDeletion_sub_wick_le_of_radius u hu j ht hz hq hne
      hf s hK hR hR' hG hp (hLocal j)
    dsimp only at h
    have hFloor : L ≤ ‖A₀ j‖ := hFloorQ j
    have hNumer : ‖(n : ℂ)*V-Lw‖ ≤ (200*(K+3)^2/(N*a))*E := by
      refine h.trans ((add_le_add
        (div_le_div₀ (by positivity) hScale.2 hL hFloor)
        (mul_le_mul (div_le_div₀ (by positivity) (hMeanB j) (pow_pos hL 2) (pow_le_pow_left₀ hL.le hFloor 2))
          hScale.1 (by positivity) (by positivity))).trans_eq ?_)
      unfold E a
      ring
    have hNc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hEq : T j = (n : ℂ)⁻¹*((n : ℂ)*V-Lw) := by
      unfold T V Lw
      field_simp [hNc]
    rw [hEq,norm_mul,norm_inv,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hNumer (by positivity)).trans_eq (by unfold D; ring)
  have hW₀ : (∑ j, ‖(a₀ j)⁻¹‖^2)/N ≤ 4*A/L₀ := by
    simpa only [a₀,L₀,zero_add,pow_one,deformedShiftMeanSchurDenominator] using
      deformedShift_expectedDenominator_heightWard_pow_le hn u hu ht hz
        (by positivity : 0 < 1/A) hK hFreeLoZ hFreeHiZ hG
        (fun w hw i => hLocZ w hw i z (mem_insert _ _)) 0 hMeanZ
  have hW' : (∑ j, ‖(a₀ j)⁻¹‖^2) ≤ N*(4*A)/L₀ :=
    ((div_le_iff₀ hN).1 hW₀).trans_eq (by ring)
  have hD₀ : 0 ≤ D := by unfold D E B₀; positivity
  have hSite' (j : Fin n) : ‖T j/(a₀ j)^2‖ ≤ D*‖(a₀ j)⁻¹‖^2 := by
    rw [norm_div,norm_pow,div_eq_mul_inv,norm_inv,inv_pow]
    exact mul_le_mul_of_nonneg_right (hSite j) (by positivity)
  have hSum : ‖∑ j, T j/(a₀ j)^2‖ ≤ (N*(4*A)/L₀)*D := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hSite' j)).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hW' hD₀).trans_eq (by ring)
  change ‖(∑ j, T j/(a₀ j)^2)/Q‖ ≤ _
  rw [norm_div]
  refine (div_le_div₀ (by positivity) hSum (half_pos hb) hStabZ).trans_eq ?_
  change ((N*(4*A)/L₀)*D)/(b/2) =
    (4*A/(b/2))*(200*(K+3)^2/(N*a*L₀))*E
  unfold D
  field_simp [hN.ne',hL₀.ne',ha.ne',hb.ne'] <;> ring

end LevyProbe
