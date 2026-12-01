module

public import Gaussian.DeformedShiftT2ExpectedWick
public import Gaussian.DeformedShiftT2WickCoefficientBounds
public import Gaussian.DeformedShiftT2ResponseMeanError
public import Gaussian.DeformedShiftFreeDividedWard
public import Gaussian.DeformedShiftNativeLoopEvents
public import Gaussian.DeformedShiftMinorPhaseMean
import Gaussian.DeformedShiftNativeDerivativeBounds
import Gaussian.GOEConditioning

/-! The actual normalized Wick coefficients are replaced by their free
reference with a single outer Ward sum for all four measured errors. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- Under the actual clipped native Schur law, every expected
coefficient in the normalized Wick kernel can be replaced with its
free counterpart. The filled physical kernel includes both signs. -/
theorem eventually_norm_deformedShiftT2ExpectedWick_sub_reference_le
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let H := 1/(16*A^2)
    let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
    ∃ W > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f →
        ∀ {V : ℝ}, 0 ≤ V →
        let μ := gaussianFrom u t
        (∀ i : Fin n, (∫ w, (deformedShiftDeletionStatistic μ f i w)^2 ∂μ) ≤ V) →
        ∀ (s : ℝ) (z q : ℂ),
          z.re ∈ Icc (E₀-r/4) (E₀+r/4) → q.re ∈ Icc (E₀-r/4) (E₀+r/4) →
          2*(n : ℝ)^(4*δ-1) ≤ |z.im| → 2*(n : ℝ)^(4*δ-1) ≤ |q.im| →
          |z.im| ≤ H/2 → |q.im| ≤ H/2 →
          let N := (n : ℝ)
          let K := W*N^δ+2
          let a := |z.im|
          let v := |q.im|
          let R := min (v/2) (r/4)
          let L₀ := a+t*(1/A)/2
          let L := v+t*(1/A)/2
          let E₀' := (2+12/b)*A*(K+2)/(N*a)
          let E₁ := A*(K+2)/(N*v)
          let E₂ := t*(2*K/(N*v*R)+5/(N*v^2))
          let E₃ := |s| *Real.sqrt V
          let P := charFun (μ.map (centeredShiftSpectralStatistic μ f)) s
          ‖deformedShiftT2ExpectedWick u t f s z q-deformedShiftT2ReferenceWick u t z q P‖ ≤
            (16*A/(b*L₀))*((E₀'+E₁+E₃)*(4*A*t^2/(R*Real.sqrt (a*v)))/L+
              ((E₀'+2*E₁+E₃)*b⁻¹+E₂)*(2*t+2*A*t^2/Real.sqrt (a*v))/L^2) := by
  intro H b
  obtain ⟨W,hW,C,hC,hEvent⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  obtain ⟨nD,hD⟩ := eventually_deformedShift_native_density hδ hA
  obtain ⟨nSt,hSt⟩ := eventually_deformedShift_native_stability hδ hA
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hb : 0 < b := by unfold b; exact lt_min zero_lt_one (by positivity)
  refine ⟨W,hW,?_⟩
  filter_upwards [hEvent,eventually_ge_atTop nD,eventually_ge_atTop nSt] with n hNEvents hnD hnSt
  obtain ⟨hn,hEvent⟩ := hNEvents
  intro u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu f hf hfS V hV μ hPhase
  intro s z q hzE hqE hzLo hqLo hzHi hqHi N K a v R L₀ L E₀' E₁ E₂ E₃ P
  obtain ⟨ht,G,hG,hProb,hC⟩ := hEvent u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu
  obtain ⟨ha,ha₁,hNZ,hKZ,hRZ,hRZη,hClipZ,hWardZ,hFreeLoZ,hFreeHiZ,hRespZ,hStabZ,hPZ,hMeanZ,hLocZ,
    hDZ,hFloorZ,SZ,hSZ⟩ := hC z hzE hzLo hzHi
  obtain ⟨hv,hv₁,hNQ,hKQ,hRQ,hRQη,hClipQ,hWardQ,hFreeLoQ,hFreeHiQ,hRespQ,hStabQ,hPQ,hMeanQ,hLocQ,
    hDQ,hFloorQ,SQ,hSQ⟩ := hC q hqE hqLo hqHi
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let c := 1/A
  let m := deformedFreeStieltjesComplex u t
  let p := μ.real Gᶜ
  let Aa (w : ℂ) (j : Fin n) := deformedShiftMeanSchurDenominator u j t w
  let Af (w : ℂ) (j : Fin n) := w-(symmetricFill u j j : ℂ)+(t : ℂ)*m w
  let Q := deformedShiftExpectedSchurResponse u t z
  let Qf := (t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z
  let r₀ := 1+(t : ℂ)*deriv m q
  let r₁ (j : Fin n) := 1+∫ w, deformedShiftSchurTraceResponse w j q.re q.im ∂μ
  let X (j : Fin n) := ∫ w, deformedShiftMinorPhase μ f j s w ∂μ
  let H₁ := -(2*(t : ℂ)^2*deriv (deformedShiftFreeDividedDifference u t z) q)
  let H₂ := 2*(t : ℂ)^2*deformedShiftFreeDividedDifference u t z q+2*(t : ℂ)
  let Ez := (K/(N*a)+2/a*p)/c
  let Eq := (K/(N*v)+2/v*p)/c
  let B₀ := 4*A*t^2/(R*Real.sqrt (a*v))
  let B₁ := 2*t+2*A*t^2/Real.sqrt (a*v)
  let F := (E₀'+E₁+E₃)*B₀/L+((E₀'+2*E₁+E₃)*b⁻¹+E₂)*B₁/L^2
  have hc : 0 < c := by unfold c; positivity
  have hz := abs_pos.mp ha
  have hq := abs_pos.mp hv
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by change 1 ≤ (n : ℝ); exact_mod_cast (Nat.succ_le_of_lt hn)
  have hK : 0 ≤ K := by unfold K; positivity
  have hp₀ : 0 ≤ p := measureReal_nonneg
  have hL₀ : 0 < L₀ := by unfold L₀; positivity
  have hL : 0 < L := by unfold L; positivity
  have hR : 0 < R := hRQ
  have hp : p ≤ 1/N := by
    have hFr := (div_le_one hN).2 (ha₁.trans hN₁)
    calc
      _ ≤ (a/N)^16 := hPZ
      _ ≤ (a/N)^1 := pow_le_pow_of_le_one (by positivity) hFr (by decide)
      _ ≤ _ := by rw [pow_one]; exact div_le_div_of_nonneg_right ha₁ hN.le
  have hr₂ : r^2 ≤ r := by rw [pow_two]; exact mul_le_of_le_one_right hr.le hr₁
  have htR : t ≤ N^(-δ)*r := ht₂.trans (mul_le_mul_of_nonneg_left hr₂ (by positivity))
  have hI {x : ℝ} (hx : x ∈ Icc (E₀-r/4) (E₀+r/4)) : x ∈ Icc (E₀-r/2) (E₀+r/2) :=
    ⟨by linarith only [hx.1,hr],by linarith only [hx.2,hr]⟩
  have hH : 0 < H := by unfold H; positivity
  have hStabFree : b ≤ ‖1-Qf‖ :=
    ((hSt n hnSt hn u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ htR hu).2
      z (hI hzE) ha (hzHi.trans (half_le_self hH.le))).1
  have hFreeV (w : ℂ) (hw : w ∈ Metric.sphere q R) : |(m w).im| ≤ A := by
    have hClose := Metric.mem_closedBall.mp (Metric.sphere_subset_closedBall hw)
    rw [Complex.dist_eq] at hClose
    have hRe : |w.re-q.re| ≤ R := (Complex.abs_re_le_norm (w-q)).trans hClose
    have hIm : |w.im-q.im| ≤ R := (Complex.abs_im_le_norm (w-q)).trans hClose
    have hRr : R ≤ r/4 := min_le_right _ _
    have hwin : w.re ∈ Icc (E₀-r/2) (E₀+r/2) := by
      obtain ⟨hLo,hHi⟩ := abs_le.mp hRe
      exact ⟨by linarith only [hLo,hRr,hqE.1],by linarith only [hHi,hRr,hqE.2]⟩
    have hw₀ : 0 < |w.im| := (half_pos hv).trans_le (half_abs_im_le_of_mem_closedBall
      (Metric.closedBall_subset_closedBall hRQη (Metric.sphere_subset_closedBall hw)))
    have hwH : |w.im| ≤ H := by
      have hs := (abs_sub_abs_le_abs_sub w.im q.im).trans hIm
      linarith only [hs,hRQη,hqHi,hH]
    exact ((hD n hnD hn u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ htR hu).2 w hwin hw₀ hwH).2
  have hEw (y : ℝ) (hy : 0 < y) :
      (K/(N*y)+2/y*p)/c ≤ A*(K+2)/(N*y) := by
    refine (div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity))) hc.le).trans_eq ?_
    unfold c
    field_simp [hA₀.ne',hN.ne',hy.ne'] <;> ring
  have hEz₀ : 0 ≤ Ez := by unfold Ez; positivity
  have hEq₀ : 0 ≤ Eq := by unfold Eq; positivity
  have hEz : Ez ≤ 1 := (div_le_iff₀ hc).2 (by simpa only [one_mul] using hMeanZ.trans (half_le_self hc.le))
  have hQclose : ‖Q-Qf‖ ≤ 6*Ez := by
    have h := (deformedShift_expectedDenominator_average_le hn u hu ht hz hc hK hFreeLoZ hG
      (fun w hw i => hLocZ w hw i z (mem_insert _ _)) hMeanZ).2
    simpa only [Q,Qf,Ez,c,p,deformedShiftExpectedSchurResponse,deformedShiftMeanSchurDenominator,
      Complex.ofReal_div,Complex.ofReal_natCast] using h
  have hAf {w : ℂ} (hw : w.im ≠ 0) (hD : c ≤ |(m w).im|) (j : Fin n) :
      |w.im|+t*c ≤ ‖Af w j‖ := by
    have h := Complex.abs_im_le_norm (Af w j)
    change |(w-(symmetricFill u j j : ℂ)+(t : ℂ)*deformedFreeStieltjesComplex u t w).im| ≤ _ at h
    rw [abs_im_deformedShift_referenceDenominator hn u j ht.le hw] at h
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD ht.le)).trans h
  have hAc {w : ℂ} (hw : w.im ≠ 0) (j : Fin n)
      (hLoc : ∀ y ∈ G, ‖normalizedMinorResolventTrace y j w.re w.im-m w‖ ≤ K/(N*|w.im|)) :
      ‖Aa w j-Af w j‖ ≤ ((K/(N*|w.im|)+2/|w.im| *p)/c)*(|w.im|+t*c) := by
    have h := norm_integral_deformedShiftSchurDenominator_sub_freeStieltjes_le u hu j ht.le hw hK hG hLoc
    refine h.trans ?_
    have hE : 0 ≤ (K/(N*|w.im|)+2/|w.im| *p)/c := by positivity
    calc
      _ = ((K/(N*|w.im|)+2/|w.im| *p)/c)*(t*c) := by field_simp [hc.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hE
  have hB₀ : ‖H₁‖ ≤ B₀ := by
    unfold H₁ B₀
    rw [norm_neg,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_left (norm_deriv_deformedShiftFreeDividedDifference_le_ward_radius
      hn u ht hz hq hA₀.le hR hRQη hFreeHiZ hFreeV) (by positivity)).trans_eq (by ring)
  have hB₁ : ‖H₂‖ ≤ B₁ := by
    let D := deformedShiftFreeDividedDifference u t z q
    have hOne : ‖2*(t : ℂ)^2*D‖ ≤ 2*t^2*(A/Real.sqrt (a*v)) := by
      rw [norm_mul,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left
        (norm_deformedShiftFreeDividedDifference_le_sqrt_heights hn u ht hz hq hA₀.le hFreeHiZ hFreeHiQ) (by positivity)
    have hTwo : ‖(2:ℂ)*(t : ℂ)‖ = 2*t := by
      rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg ht.le]
    change ‖2*(t : ℂ)^2*D+2*(t : ℂ)‖ ≤ _
    exact ((norm_add_le _ _).trans (add_le_add hOne hTwo.le)).trans_eq (by unfold B₁; ring)
  have hSite (i : Fin n) :
      ‖((Aa z i)⁻¹)^2/(1-Q)*((Aa q i)⁻¹*H₁+((Aa q i)⁻¹)^2*r₁ i*H₂)*X i-
        ((Af z i)⁻¹)^2/(1-Qf)*((Af q i)⁻¹*H₁+((Af q i)⁻¹)^2*r₀*H₂)*P‖ ≤
        (4/b)*‖(Aa z i)⁻¹‖^2*F := by
    have hAz := norm_pos_iff.mp (hL₀.trans_le (hFloorZ i))
    have hAq := norm_pos_iff.mp (hL.trans_le (hFloorQ i))
    have hAfq : L ≤ ‖Af q i‖ :=
      (add_le_add le_rfl (half_le_self (mul_nonneg ht.le hc.le))).trans (hAf hq hFreeLoQ i)
    obtain ⟨hO,hOf,hOd⟩ := norm_deformedShift_T2_outerCoefficients_le (add_pos ha (mul_pos ht hc)) hb
      hEz₀ hEz hAz (hAf hz hFreeLoZ i)
      (hAc hz i (fun y hy => hLocZ y hy i z (mem_insert _ _))) hStabZ hStabFree hQclose
    have hOd' : _ ≤ E₀'*((4/b)*‖(Aa z i)⁻¹‖^2) := hOd.trans (mul_le_mul_of_nonneg_right
      (by unfold E₀'; exact (mul_le_mul_of_nonneg_left (hEw a ha) (by positivity)).trans_eq (by ring))
      (by positivity))
    have hInv : ‖(Aa q i)⁻¹‖ ≤ 1/L := by rw [norm_inv,one_div]; exact inv_anti₀ hL (hFloorQ i)
    have hInvf : ‖(Af q i)⁻¹‖ ≤ 1/L := by rw [norm_inv,one_div]; exact inv_anti₀ hL hAfq
    have hInvd : ‖(Aa q i)⁻¹-(Af q i)⁻¹‖ ≤ E₁/L := by
      have h := (norm_inv_and_inv_sq_sub_le_of_reference_floor (add_pos hv (mul_pos ht hc))
        hEq₀ hAq (hAf hq hFreeLoQ i) (hAc hq i (fun y hy => hLocQ y hy i q (mem_insert _ _)))).1
      exact h.trans ((mul_le_mul (hEw v hv) hInv (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hResp : ‖r₁ i-r₀‖ ≤ E₂ := by
      have he : r₁ i-r₀ = (∫ w, deformedShiftSchurTraceResponse w i q.re q.im ∂μ)-(t : ℂ)*deriv m q := by
        unfold r₁ r₀
        ring
      rw [he]
      have h := norm_integral_deformedShiftSchurTraceResponse_sub_freeDeriv_le_of_radius u hu i ht hq
        hK hR hRQη hG (fun y hy w hw => hLocQ y hy i w (mem_insert_of_mem _ (Metric.sphere_subset_closedBall hw)))
      refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) ht.le)
      exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)
    have hX : ‖X i‖ ≤ 1 := by
      simpa only [X,probReal_univ,mul_one] using
        (norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun w => (norm_deformedShiftMinorPhase μ f i s w).le))
    have hXd : ‖X i-P‖ ≤ E₃ :=
      (norm_integral_deformedShiftMinorPhase_sub_charFun_le (μ := μ) hf hfS i s).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hPhase i)) (abs_nonneg _))
    have h₀ := norm_deformedShift_T2_wickCoefficient_sub_le (H:=H₁) (D:=H₂) hL (by positivity) (by positivity)
      (by unfold E₀'; positivity) (by unfold E₁; positivity) (by unfold E₂; positivity) (by unfold E₃; positivity)
      hO hOf hOd' hInv hInvf hInvd hRespQ hResp hX hXd
    exact h₀.trans (mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB₀ (by positivity)) hL.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB₁ (by positivity)) (by positivity))) (by positivity))
  let U (i : Fin n) := ((Aa z i)⁻¹)^2/(1-Q)*((Aa q i)⁻¹*H₁+((Aa q i)⁻¹)^2*r₁ i*H₂)*X i
  let Z (i : Fin n) := ((Af z i)⁻¹)^2/(1-Qf)*((Af q i)⁻¹*H₁+((Af q i)⁻¹)^2*r₀*H₂)*P
  have hEq : deformedShiftT2ExpectedWick u t f s z q-deformedShiftT2ReferenceWick u t z q P =
      (n : ℂ)⁻¹*(∑ i, (U i-Z i)) := by
    have hRef : deformedShiftT2ReferenceWick u t z q P = (n : ℂ)⁻¹*(∑ i, Z i) := by
      unfold deformedShiftT2ReferenceWick
      dsimp only
      rw [mul_assoc,Finset.sum_mul]
      apply congrArg ((n : ℂ)⁻¹ * ·)
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold Z H₁ H₂ Af Qf r₀ m
      ring
    rw [Finset.sum_sub_distrib,mul_sub,hRef]
    rfl
  rw [hEq,norm_mul,norm_inv,Complex.norm_natCast]
  have hWard : (∑ i, ‖(Aa z i)⁻¹‖^2)/N ≤ 4*A/L₀ := by
    simpa only [Aa,L₀,zero_add,pow_one,deformedShiftMeanSchurDenominator] using
      deformedShift_expectedDenominator_heightWard_pow_le hn u hu ht hz hc hK hFreeLoZ hFreeHiZ hG
        (fun w hw i => hLocZ w hw i z (mem_insert _ _)) 0 hMeanZ
  have hSum : (∑ i, ‖(Aa z i)⁻¹‖^2) ≤ N*(4*A)/L₀ :=
    ((div_le_iff₀ hN).1 hWard).trans_eq (by ring)
  have hF : 0 ≤ F := by unfold F E₀' E₁ E₂ E₃ B₀ B₁; positivity
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun i _ => hSite i))) (by positivity)).trans ?_
  rw [show (∑ i, (4/b)*‖(Aa z i)⁻¹‖^2*F) = ((4/b)*∑ i, ‖(Aa z i)⁻¹‖^2)*F by
    rw [← Finset.sum_mul,← Finset.mul_sum]]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ 4/b)) hF) (by positivity)).trans_eq ?_
  change N⁻¹*((4/b)*(N*(4*A)/L₀)*F) = (16*A/(b*L₀))*F
  field_simp [hN.ne',hb.ne',hL₀.ne'] <;> ring

end LevyProbe
