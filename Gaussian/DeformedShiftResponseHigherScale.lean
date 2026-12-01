module

public import Gaussian.DeformedShiftResponseNativeMoments
public import Gaussian.DeformedShiftCavityRadius

/-! The finite fourth and eighth native derivative-response moments use
the Ward scale on the same measured two-height event. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The deterministic response moment coefficient at each fixed order. -/
def deformedShiftResponseMomentConstant (M : ℝ) (k : ℕ) : ℝ :=
  (2:ℝ)^(k-1)*
    (2*Real.exp 1*(k.factorial : ℝ)*(200000:ℝ)^k*((Real.sqrt (M+1))^k+1)+
      (13:ℝ)^k+(2:ℝ)^k)

/-- The Ward response and the centered conditional trace contribute
at the common scale t/sqrt(N a³), with the local-law constant retained. -/
theorem deformedShift_native_responseMomentProfile_le_of_derivative_error
    {N a t M K p : ℝ} {k : ℕ} (hN : 1 ≤ N) (ha : 0 < a) (ha₁ : a ≤ 1)
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hK : 0 ≤ K) (hp₀ : 0 ≤ p)
    (hNa : 1 ≤ N*a) (hSize : K ≤ N*a) (hk : 0 < k)
    (hp : p ≤ (a/N)^k) {q e : ℝ} (hq : 0 ≤ q) (he : 0 ≤ e)
    (hQextra : t*q ≤ t*(4*K/(N*a^2))+e) :
    let Q := K+1
    let B := Real.sqrt (N/a^3)
    let F := (t/N)*B
    (2:ℝ)^(k-1)*
      (2*Real.exp 1*(k.factorial : ℝ)*(200000*(t/N))^k*
        ((Real.sqrt (N*(M+K/(N*a))/a^3))^k+(Real.sqrt (N/a^4))^k*p)+
        t^k*((2*q+(5/a^2)*p)^k+(2/a^2)^k*p)) ≤
      deformedShiftResponseMomentConstant M k*(Q*F+e)^k := by
  intro Q B F
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hQ : 1 ≤ Q := by unfold Q; linarith only [hK]
  have hK₁ : K/(N*a) ≤ 1 := (div_le_one (mul_pos hN₀ ha)).2 hSize
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B^2 = N/a^3 := Real.sq_sqrt (by positivity)
  have hF : 0 ≤ F := by unfold F; positivity
  have hFF : F ≤ Q*F+e := (le_mul_of_one_le_left hF hQ).trans (le_add_of_nonneg_right he)
  have hA : a/N ≤ 1 := (div_le_one hN₀).2 (ha₁.trans hN)
  have hPN : p ≤ a/N := hp.trans (by
    simpa only [pow_one] using pow_le_pow_of_le_one (by positivity : 0 ≤ a/N) hA hk)
  have hPa : p ≤ a^k := hp.trans (pow_le_pow_left₀ (by positivity)
    (div_le_self ha.le hN) k)
  have hBSize : 1/a^2 ≤ B := by
    apply (sq_le_sq₀ (by positivity) hB).1
    rw [hBsq]
    field_simp [ha.ne']
    simpa only [mul_comm] using hNa
  have hC₁ : Real.sqrt (N*(M+K/(N*a))/a^3) ≤ B*Real.sqrt (M+1) := by
    refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hK₁) hN₀.le) (by positivity))).trans_eq ?_
    rw [show N*(M+1)/a^3 = (N/a^3)*(M+1) by ring,Real.sqrt_mul (by positivity)]
  have hC₂ : Real.sqrt (N/a^4) ≤ B/a := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (by positivity),div_pow,hBsq]
    field_simp [ha.ne']
    exact ha₁
  have hTail : (Real.sqrt (N/a^4))^k*p ≤ B^k := by
    refine (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hC₂ k) hPa hp₀ (by positivity)).trans_eq ?_
    rw [← mul_pow,div_mul_cancel₀ _ ha.ne']
  have hMain : 2*Real.exp 1*(k.factorial : ℝ)*(200000*(t/N))^k*
      ((Real.sqrt (N*(M+K/(N*a))/a^3))^k+(Real.sqrt (N/a^4))^k*p) ≤
      (2*Real.exp 1*(k.factorial : ℝ)*(200000:ℝ)^k*((Real.sqrt (M+1))^k+1))*(Q*F+e)^k := by
    calc
      _ ≤ 2*Real.exp 1*(k.factorial : ℝ)*(200000*(t/N))^k*((B*Real.sqrt (M+1))^k+B^k) :=
        mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (Real.sqrt_nonneg _) hC₁ k) hTail)
          (by positivity)
      _ = (2*Real.exp 1*(k.factorial : ℝ)*(200000:ℝ)^k*((Real.sqrt (M+1))^k+1))*F^k := by
        unfold F
        simp only [mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF hFF _)
        (by positivity)
  have hNB : 1/(N*a^2) ≤ B/N := by
    rw [show 1/(N*a^2) = (1/a^2)/N by ring]
    exact div_le_div_of_nonneg_right hBSize hN₀.le
  have hPN' : p ≤ 1/N := hPN.trans (div_le_div_of_nonneg_right ha₁ hN₀.le)
  have hMean : t*(2*q+(5/a^2)*p) ≤ 13*(Q*F+e) := by
    have hMean₀ : 2*(4*K/(N*a^2))+(5/a^2)*p ≤ 13*Q*(B/N) := by
      calc
        _ ≤ 2*(4*K/(N*a^2))+(5/a^2)*(1/N) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hPN' (by positivity))
        _ = (8*K+5)*(1/(N*a^2)) := by ring
        _ ≤ (8*K+5)*(B/N) := mul_le_mul_of_nonneg_left hNB (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold Q; linarith only [hK]) (by positivity)
    have hFirst : t*(2*q+(5/a^2)*p) ≤ t*(2*(4*K/(N*a^2))+(5/a^2)*p)+2*e := by
      have h := mul_le_mul_of_nonneg_left hQextra (by norm_num : (0:ℝ) ≤ 2)
      linarith only [h]
    refine hFirst.trans ((add_le_add (mul_le_mul_of_nonneg_left hMean₀ ht) le_rfl).trans ?_)
    have hEq : t*(13*Q*(B/N))+2*e = 13*(Q*F)+2*e := by unfold F; ring
    rw [hEq]
    linarith only [he]
  have hTail' : (2/a^2)^k*p ≤ (2*(B/N))^k := by
    calc
      _ ≤ (2/a^2)^k*(a/N)^k := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (2*a*(1/(N*a^2)))^k := by rw [← mul_pow]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) ((mul_le_mul
        (show 2*a ≤ 2 by linarith only [ha₁]) hNB (by positivity) (by norm_num)).trans_eq (by ring)) _
  have hMinor : t^k*((2*q+(5/a^2)*p)^k+(2/a^2)^k*p) ≤
      ((13:ℝ)^k+(2:ℝ)^k)*(Q*F+e)^k := by
    rw [mul_add]
    have h₀ := pow_le_pow_left₀ (show 0 ≤ t*(2*q+(5/a^2)*p) by positivity) hMean k
    simp only [mul_pow] at h₀
    have h₁ : t^k*((2/a^2)^k*p) ≤ (2:ℝ)^k*F^k := by
      refine (mul_le_mul_of_nonneg_left hTail' (by positivity)).trans_eq ?_
      unfold F
      simp only [mul_pow,div_pow]
      ring
    have h₂ : (2:ℝ)^k*F^k ≤ (2:ℝ)^k*(Q*F+e)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF hFF _) (by positivity)
    exact (add_le_add h₀ (h₁.trans h₂)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (add_le_add hMain hMinor) (by positivity)).trans_eq ?_
  unfold deformedShiftResponseMomentConstant
  ring

/-- With the half-height derivative error, the extra term vanishes and
we recover the original compact Ward response coefficient exactly. -/
theorem deformedShift_native_responseMomentProfile_le
    {N a t M K p : ℝ} {k : ℕ} (hN : 1 ≤ N) (ha : 0 < a) (ha₁ : a ≤ 1)
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hK : 0 ≤ K) (hp₀ : 0 ≤ p)
    (hNa : 1 ≤ N*a) (hSize : K ≤ N*a) (hk : 0 < k)
    (hp : p ≤ (a/N)^k) :
    let Q := K+1
    let B := Real.sqrt (N/a^3)
    let F := (t/N)*B
    (2:ℝ)^(k-1)*
      (2*Real.exp 1*(k.factorial : ℝ)*(200000*(t/N))^k*
        ((Real.sqrt (N*(M+K/(N*a))/a^3))^k+(Real.sqrt (N/a^4))^k*p)+
        t^k*((2*(4*K/(N*a^2))+(5/a^2)*p)^k+(2/a^2)^k*p)) ≤
      deformedShiftResponseMomentConstant M k*(Q*F)^k := by
  have he := deformedShift_native_responseMomentProfile_le_of_derivative_error hN ha ha₁
    ht hM hK hp₀ hNa hSize hk hp (q := 4*K/(N*a^2)) (e := 0) (by positivity)
    (by norm_num) (by rw [add_zero])
  simpa only [add_zero] using he

/-- The actual centered row response has the compact native fourth and
eighth moment bounds needed by T2, from the same measured cavity trace. -/
theorem integral_norm_pow_centered_deformedShiftSchurTraceResponse_le_nativeScale
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {k : ℕ} (hk : 0 < k) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : |z.im| ≤ 1) (hNa : 1 ≤ (n : ℝ)*|z.im|) (hSize : K ≤ (n : ℝ)*|z.im|)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.sphere z (|z.im|/2)),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|))
    (hProb : (gaussianFrom u t).real Gᶜ ≤ (|z.im|/(n : ℝ))^k) :
    let μ := gaussianFrom u t
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
    let F := (t/(n : ℝ))*Real.sqrt ((n : ℝ)/|z.im|^3)
    (∫ w, ‖B w-(∫ v, B v ∂μ)‖^k ∂μ) ≤ deformedShiftResponseMomentConstant M k*((K+1)*F)^k := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have h := integral_norm_pow_centered_deformedShiftSchurTraceResponse_le_native u hu i ht hz hk hM hK
    (q := 4*K/((n : ℝ)*|z.im|^2)) (by positivity) hG hFree
    (fun w hw => hLocal w hw z (mem_insert _ _)) (fun w hw =>
      norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le u w i ht hz hK
        (fun v hv => hLocal w hw v (mem_insert_of_mem _ hv)))
  exact h.trans (deformedShift_native_responseMomentProfile_le hn (abs_pos.mpr hz) ha ht.le hM hK
    measureReal_nonneg hNa hSize hk hProb)

/-- The squared native Cauchy radius estimate gives the linear Ward
rate used for the response mean and all its fixed moments. -/
theorem deformedShift_cavityRadius_error_le_ward {N a q : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hq : 0 ≤ q) (h : q^2 ≤ 4/(N*a^3)) :
    q ≤ 2*Real.sqrt (N/a^3)/N := by
  apply (sq_le_sq₀ hq (by positivity)).1
  refine h.trans_eq ?_
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp [hN.ne',ha.ne']
  ring

/-- The actual centered response at the smaller native Cauchy radius
retains its Ward scale under the native quadratic time and width budget. -/
theorem integral_norm_pow_centered_deformedShiftSchurTraceResponse_le_nativeRadius
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {k : ℕ} (hk : 0 < k) {M K R : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : |z.im| ≤ 1) (hNa : 1 ≤ (n : ℝ)*|z.im|) (hSize : K ≤ (n : ℝ)*|z.im|)
    (hR : 0 < R) (hRη : R ≤ |z.im|/2)
    (hCavity : (2*K/((n : ℝ)*|z.im| * R))^2 ≤ 4/((n : ℝ)*|z.im|^3))
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.sphere z R),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|))
    (hProb : (gaussianFrom u t).real Gᶜ ≤ (|z.im|/(n : ℝ))^k) :
    let μ := gaussianFrom u t
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
    let F := (t/(n : ℝ))*Real.sqrt ((n : ℝ)/|z.im|^3)
    (∫ w, ‖B w-(∫ v, B v ∂μ)‖^k ∂μ) ≤
      deformedShiftResponseMomentConstant M k*((K+3)*F)^k := by
  let a := |z.im|
  let N := (n : ℝ)
  let q := 2*K/(N*a*R)
  let B := Real.sqrt (N/a^3)
  let F := (t/N)*B
  let e := 2*F
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hN₁ : 1 ≤ N := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have ha₀ : 0 < a := abs_pos.mpr hz
  have hq : 0 ≤ q := by unfold q; positivity
  have he : 0 ≤ e := by unfold e F; positivity
  have hQ : q ≤ 2*B/N := deformedShift_cavityRadius_error_le_ward hN ha₀ hq hCavity
  have hErr : t*q ≤ t*(4*K/(N*a^2))+e := by
    refine ((mul_le_mul_of_nonneg_left hQ ht.le).trans_eq (show t*(2*B/N) = e by unfold e F; ring)).trans ?_
    exact le_add_of_nonneg_left (by positivity)
  have h := integral_norm_pow_centered_deformedShiftSchurTraceResponse_le_native u hu i ht hz hk hM hK
    (q := q) hq hG hFree (fun w hw => hLocal w hw z (mem_insert _ _)) (fun w hw =>
      norm_normalizedMinorResolventSquareTraceComplex_sub_freeDeriv_le_of_radius u w i ht hz hK hR hRη
        (fun v hv => hLocal w hw v (mem_insert_of_mem _ hv)))
  refine (h.trans (deformedShift_native_responseMomentProfile_le_of_derivative_error hN₁ ha₀ ha ht.le
    hM hK measureReal_nonneg hNa hSize hk hProb hq he hErr)).trans_eq ?_
  change deformedShiftResponseMomentConstant M k*((K+1)*F+e)^k =
    deformedShiftResponseMomentConstant M k*((K+3)*F)^k
  rw [show (K+1)*F+e = (K+3)*F by unfold e; ring]

end LevyProbe
