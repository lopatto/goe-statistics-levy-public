module

public import Gaussian.DeformedShiftT2NativeOuterInputs
public import Gaussian.DeformedShiftT2NearAxisCentralArea
public import Gaussian.DeformedShiftT2NearAxisPower
public import Gaussian.DeformedShiftT2OutgoingContour
public import Gaussian.DeformedShiftT2OutgoingPower
public import Gaussian.DeformedShiftT2InnerFullDifference
public import Gaussian.LSYDeformedNativeProfileScales
import Gaussian.GOEConditioning

/-! The exact Appendix C preimage yields negative powers for the near
and outgoing parts of the actual T2 inner area.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Function
open scoped NNReal Interval Topology

namespace LevyProbe

set_option maxHeartbeats 1400000 in
theorem exists_eventually_lsy_deformed_native_T2_height_removal
    {δ A ω₁ ωℓ α ω ξ σ P : ℝ}
    (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) (hP : 1 ≤ P)
    (hω₁ : 0 < ω₁) (hα : 0 ≤ α) (hJump : ω₁ < ωℓ)
    (hGap : ω₁+α < ω) (hω : ω < 1) (hξ : ξ ≤ ω₁) (hFloor : 4*δ < ξ)
    (hNear : ξ+σ+δ+ω/2 < ω₁) (hFar : δ+σ < (1-ω)/2)
    {density : ℝ≥0} (hρ : 0 < density) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let κ := N/M
      let time := Real.toNNReal (M^(ω₁-1)/κ)
      let cutoff := Real.toNNReal (M^ωℓ/(N*(density:ℝ)))
      let r := M^(ω₁+α-1)/κ
      let R := N^P
      let t := N^(ω-1)
      let ε := N^(ξ-1)
      let h := 1/(32*A^2)
      let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
      let χ := scaledShiftCutoff R
      let T := uncurry (helfferDbarTwice f χ)
      let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
      ∀ (u : UpperEntries n) (r₀ η₀ : ℝ), 0 < r₀ → r₀ ≤ 1 →
        N^(δ-1) ≤ η₀ → N^(2*δ)*η₀ < r₀ → RegularAt u 0 r₀ η₀ 10 A →
        N^δ*η₀ ≤ t → t ≤ N^(-δ)*r₀^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ s : ℝ, |s| ≤ N^σ →
          let S' := deformedShiftVarianceContourCentralRegion (r₀/4) ε h
          let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
          let a := ((s:ℂ)*Complex.I/(Complex.ofReal (2*Real.pi)))
          ‖a*(∫ p in S', T p*deformedShiftT2NearAxisSolved u t f χ ε s (z p))‖ ≤ C*N^(-c) ∧
          ‖a*(∫ p in S', T p*deformedShiftT2OffRealSolved u t f s T (S \ S') (z p))‖ ≤ N^(-c) ∧
          ‖∫ p in S', T p*(deformedShiftT2SolvedFullArea u t f χ s (z p)-
              a*deformedShiftT2OffRealSolved u t f s T S' (z p))‖ ≤ (C+1)*N^(-c) := by
  let h := 1/(32*A^2)
  let b := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
  let c₀ := b/2
  have hA₀ := zero_lt_one.trans hA
  have hh : 0 < h := by unfold h; positivity
  have hh₁ : h < 1 := by
    unfold h
    exact (div_lt_one (by positivity)).2 (by nlinarith only [one_le_pow₀ hA.le (n:=2)])
  have hc₀ : 0 < c₀ := by unfold c₀ b; exact half_pos (lt_min zero_lt_one (by positivity))
  have hρ₀ : 0 < (density:ℝ) := hρ
  let β := (ω₁-ξ-(σ+δ)-ω/2)/2
  have hβ : 0 < β := by unfold β; linarith only [hNear]
  obtain ⟨B,hB,hTest⟩ := exists_deformedShiftGrowingRawHeatProfileTest_norms hρ
  obtain ⟨M₀,hM₀,hOuter⟩ := eventually_exists_deformedShift_native_T2_outer_inputs hδ hδ₄ hA
  obtain ⟨D,hD,hOut⟩ := eventually_norm_integral_deformedShiftT2_inner_outgoing_contour_le hρ hh
  obtain ⟨γ,hγ,hOutPow⟩ := exists_eventually_deformedShiftT2_outgoing_power
    (κ:=P) (δ:=δ) (σ:=σ) (A:=A) (h:=h) (C:=D*(4*A/c₀)/(2*Real.pi)) (D:=M₀)
    hω (zero_lt_one.trans_le hP) hA₀.le hh (by positivity) hM₀.le hFar
  let C := (16*(4*A)*M₀/c₀)*B^2/(2*Real.pi)*((10*A+4)*(2+(1-ω)/β))
  let c := min β γ
  have hC : 0 < C := by unfold C; have := sub_pos.mpr hω; positivity
  have hc : 0 < c := lt_min hβ hγ
  have hScales := eventually_lsy_nativePreimage_profile_scales hω₁ hα hJump hGap hω hξ hρ h hh
  have hRelative := eventually_lsy_deformedContour_relative_width hδ
  have hClock : Tendsto (fun n : ℕ => (n:ℝ)^(ω-1)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-(1-ω))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hω)).comp tendsto_natCast_atTop_atTop
    simpa only [neg_sub] using ht
  let hMin := min h (min 1 (min (h/4) ((h/4)^2/4)))
  have hMin₀ : 0 < hMin := by unfold hMin; positivity
  refine ⟨C,hC,c,hc,?_⟩
  filter_upwards [hOuter,hOut,hOutPow,hScales,hRelative,hClock.eventually (Iio_mem_nhds hMin₀),
    eventually_shortRangeConstant_le_nat_rpow 2 (sub_pos.mpr hFloor),
    eventually_shortRangeConstant_le_nat_rpow ((2:ℝ)^ω₁) (by linarith only [hGap,hα] : 0 < ω-ω₁),
    eventually_shortRangeConstant_le_nat_rpow (1/(density:ℝ)) (show 0 < (1:ℝ) by norm_num)]
    with n hOuter hOut hOutPow hScale hRel hClock hLowN hTimeN hRρ
  intro N M κ time cutoff r R t ε h' f χ T S u r₀ η₀ hr₀ hr₁ hLo hWin hReg htLo htHi hu s hs S' z a
  obtain ⟨hn,hOuter⟩ := hOuter
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have htH : t ≤ h := hClock.le.trans (min_le_left _ _)
  have htHi' : t ≤ min 1 (min (h/4) ((h/4)^2/4)) := hClock.le.trans (min_le_right _ _)
  have ht₁ : t ≤ 1 := htH.trans hh₁.le
  obtain ⟨hTime,hTime₁,hCut,htr,hTimeLo,hTimeHi,_,_,hε,hεtime,_,hSep⟩ := hScale
  have hTimeT : (time:ℝ) ≤ t := calc
    _ ≤ (2:ℝ)^ω₁*N^(ω₁-1) := hTimeHi
    _ ≤ N^(ω-ω₁)*N^(ω₁-1) := mul_le_mul_of_nonneg_right hTimeN (by positivity)
    _ = _ := by unfold t; rw [← Real.rpow_add hN,show ω-ω₁+(ω₁-1)=ω-1 by ring]
  have hεt : ε ≤ t := hεtime.trans hTimeT
  have hεh : ε ≤ h := hεt.trans htH
  have hLowε : 2*N^(4*δ-1) ≤ ε := by
    calc
      _ ≤ N^(ξ-4*δ)*N^(4*δ-1) := mul_le_mul_of_nonneg_right hLowN (by positivity)
      _ = _ := by unfold ε; rw [← Real.rpow_add hN,show ξ-4*δ+(4*δ-1)=ξ-1 by ring]
  have hNR : N ≤ R := by
    unfold R
    nth_rw 1 [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ hP
  have hR₁ : 1 ≤ R := hN₁.trans hNR
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hhR : h < R := hh₁.trans_le hR₁
  have hRootR : Real.sqrt n ≤ R := by
    refine (show Real.sqrt N ≤ N by
      rw [Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one N]
      exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)).trans hNR
  have hRNorm : 1 ≤ (density:ℝ)*R := by
    have hOne : 1 ≤ N*(density:ℝ) := (div_le_iff₀ hρ₀).mp (by simpa only [Real.rpow_one] using hRρ)
    exact hOne.trans ((mul_le_mul_of_nonneg_right hNR hρ₀.le).trans_eq (mul_comm _ _))
  let q := r₀/4
  have hq : 0 < q := by unfold q; positivity
  have hqR : q < R := by unfold q; linarith only [hr₁,hR₁]
  change 2*r/(density:ℝ) ≤ t at hSep
  obtain ⟨_,hWide⟩ := hRel r₀ t (2*r/(density:ℝ)) hr₀ ht ht₁ hSep htHi
  have hSq : t ≤ Real.sqrt t := by
    have hOne := Real.sqrt_le_one.mpr ht₁
    nlinarith only [hOne,Real.sqrt_nonneg t,Real.sq_sqrt ht.le]
  have hGapQ : 2*r/(density:ℝ) < q := by
    change 2*r/(density:ℝ)+8*Real.sqrt t ≤ r₀/2 at hWide
    unfold q
    linarith only [hSep,hSq,hWide,hr₀]
  have hReg' : RegularAt u 0 r₀ η₀ 1 A := by
    refine ⟨hReg.1,hReg.2.1,?_⟩
    intro E η hη
    exact hReg.2.2 E η ⟨hη.1,hη.2.1,hη.2.2.1,hη.2.2.2.trans (by norm_num)⟩
  obtain ⟨_,hPt⟩ := hOuter u r₀ η₀ t hr₀ hr₁ hLo hWin hReg' htLo htHi hu
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let L := M₀*N^δ
  have hL : 0 ≤ L := by unfold L; positivity
  have hPt' (z : ℂ) (hx : z.re ∈ Icc (-q) q) (hy : |z.im| ∈ Icc ε h) :=
    hPt z hx (hLowε.trans hy.1) hy.2
  have hStab (z : ℂ) (hx : z.re ∈ Icc (-q) q) (hy : |z.im| ∈ Icc ε h) :
      c₀ ≤ ‖1-deformedShiftExpectedSchurResponse u t z‖ := (hPt' z hx hy).1
  have hWard (z : ℂ) (hx : z.re ∈ Icc (-q) q) (hy : |z.im| ∈ Icc ε h) :
      (∑ i : Fin n, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2)/N ≤
        (4*A)/(|z.im|+t/(2*A)) := (hPt' z hx hy).2.1
  have hM₂ (z : ℂ) (hx : z.re ∈ Icc (-q) q) (hy : |z.im| ∈ Icc ε h) (i : Fin n) :
      Real.sqrt (∫ w, ‖deformedShiftSchurDenominator w i z.re z.im-
        deformedShiftMeanSchurDenominator u i t z‖^2 ∂μ) ≤
          L*deformedShiftSchurScale N t |z.im| := (hPt' z hx hy).2.2 i
  have hM₁ (z : ℂ) (hx : z.re ∈ Icc (-q) q) (hy : |z.im| ∈ Icc ε h) (i : Fin n) :
      (∫ w, ‖deformedShiftSchurDenominator w i z.re z.im-
        deformedShiftMeanSchurDenominator u i t z‖ ∂μ) ≤
          L*deformedShiftSchurScale N t |z.im| := by
    have hz : z.im ≠ 0 := abs_pos.mp (hε.trans_le hy.1)
    have hM : MemLp (fun w => deformedShiftSchurDenominator w i z.re z.im-
        deformedShiftMeanSchurDenominator u i t z) 2 μ :=
      (memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht.le hz (by norm_num : 0 < (2:ℕ))).sub (memLp_const _)
    exact (integral_norm_le_rootMoment_of_memLp hM).trans (hM₂ z hx hy i)
  have hWeight (z : ℂ) (hx : z.re ∈ Icc (-q) q) (hy : |z.im| ∈ Icc ε h) (i : Fin n) :
      Real.sqrt (∫ w, ‖deformedShiftT2OuterWeight u t f i s z w‖^2 ∂μ) ≤
        L*(t/Real.sqrt (N*|z.im|)+Real.sqrt (t/N)) := by
    simp_rw [norm_deformedShiftT2OuterWeight_eq_centered_denominator]
    exact hM₂ z hx hy i
  have hScalar : ‖a‖ = |s|/(2*Real.pi) := by
    unfold a
    rw [norm_div,norm_mul,Complex.norm_I,Complex.norm_real,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi),Real.norm_eq_abs]
  have hOO := hOut hn u hu t ht htHi' htH time cutoff r hTime hTime₁ hCut htr
    hR₁ hhR hRNorm hRootR hq hGapQ hqR hε hεt hA₀ hc₀ (by positivity : 0 ≤ 4*A) hL
    s hStab hWard hWeight
  have hOutRate := hOutPow s L hs hL (le_refl _)
  have hMon {d : ℝ} (hd : c ≤ d) : N^(-d) ≤ N^(-c) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hd)
  have hNearRate :
      ‖a*(∫ p in S', T p*deformedShiftT2NearAxisSolved u t f χ ε s (z p))‖ ≤ C*N^(-c) := by
    obtain ⟨hf,hfs,_,_,_,hLf,hLf₂,hGapf,_,_⟩ := hTest time cutoff r R hTime hTime₁ hCut htr hR hRNorm
    have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
    have hχ : ContDiff ℝ 1 χ := (contDiff_scaledShiftCutoff R).of_le (by simp)
    have hF₁ : Integrable (deriv f) :=
      (contDiff_infty_iff_deriv.mp hf).2.continuous.integrable_of_hasCompactSupport hfs.deriv
    have hF₂ : Integrable (deriv (deriv f)) :=
      (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2.continuous.integrable_of_hasCompactSupport hfs.deriv.deriv
    have hL₁ : (∫ x in (-q)..q, |deriv f x|) ≤ B := by
      rw [intervalIntegral.integral_of_le (by linarith only [hq])]
      exact (setIntegral_le_integral hF₁.abs (ae_of_all _ fun _ => abs_nonneg _)).trans hLf
    have hD (x : ℝ) (hx : |x|=q) : deriv f x=0 := hGapf x (by rwa [hx]) (by
      rw [hx,mul_comm (density:ℝ) q]
      exact (div_lt_iff₀ hρ₀).mp hGapQ)
    have hFlat (y : ℝ) (hy : |y| ≤ h) : χ y=1 ∧ deriv χ y=0 :=
      ⟨scaledShiftCutoff_eq_one hR (hy.trans hhR.le),
        (eventuallyEq_one_scaledShiftCutoff hR (hy.trans_lt hhR)).deriv_eq.trans (deriv_const _ _)⟩
    have hY (y : ℝ) (hy : y ∈ Icc ε h) : |y| ≤ h := by
      rw [abs_of_nonneg (hε.le.trans hy.1)]; exact hy.2
    have hNN := norm_integral_deformedShiftT2NearAxisSolved_central_area_le hn u hu ht hf₂ hχ
      (even_scaledShiftCutoff R) hF₂ s hq.le hε hεt htH hA₀ hB.le hc₀
      (by positivity : 0 ≤ 4*A) hL (hD (-q) (by simp [abs_of_pos hq])) (hD q (abs_of_pos hq))
      (fun y hy => hFlat y (hy.trans hεh)) (fun y hy => (hFlat y (hY y hy)).1)
      (fun y hy => (hFlat y (hY y hy)).2) hL₁ hStab hWard hM₁
    let v := s*N^δ
    have hV : |v| ≤ N^(σ+δ) := by
      unfold v
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ N^δ),Real.rpow_add hN]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    have hRate : ξ+(σ+δ)+ω/2 < ω₁ := by linarith only [hNear]
    have hPow := deformedShiftT2NearAxis_power_le (N:=N) (A:=A) (ω₁:=ω₁) (ω₃:=ω)
      (ξ:=ξ) (σ:=σ+δ) (c:=1) (ell:=ε) (q:=(time:ℝ)) (s:=v) hN₁ hA₀ hω.le zero_le_one
      hε.le htH hh₁.le rfl hTimeLo (by unfold ε; simp) hV hRate
    have hLog : 0 ≤ Real.log (h/t) := Real.log_nonneg ((le_div_iff₀ ht).mpr (by simpa using htH))
    have hK : 0 ≤ 10*A+4+Real.log (h/t) := by positivity
    rw [norm_mul,hScalar]
    refine (mul_le_mul_of_nonneg_left hNN (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLf₂ (by positivity))
        (Real.sqrt_nonneg _)) hK) (by positivity)).trans ?_
    have hEq :
        |s|/(2*Real.pi)*((16*(4*A)*L/c₀)*B*ε*(B/(time:ℝ))*Real.sqrt (N*t)*
          (10*A+4+Real.log (h/t))) =
        ((16*(4*A)*M₀/c₀)*B^2/(2*Real.pi))*
          (|v| *Real.sqrt (N*t)*(ε/(time:ℝ))*(10*A+4+Real.log (h/t))) := by
      unfold L v
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ N^δ)]
      ring
    rw [hEq]
    exact ((mul_le_mul_of_nonneg_left hPow (by positivity)).trans_eq
      (by unfold C β; ring)).trans (mul_le_mul_of_nonneg_left (hMon (min_le_left _ _)) hC.le)
  have hOutRate' :
      ‖a*(∫ p in S', T p*deformedShiftT2OffRealSolved u t f s T (S \ S') (z p))‖ ≤ N^(-c) := by
    rw [norm_mul,hScalar]
    refine (mul_le_mul_of_nonneg_left hOO (by positivity)).trans ?_
    refine (le_of_eq ?_).trans (hOutRate.trans (hMon (min_le_right _ _)))
    ring
  refine ⟨hNearRate,hOutRate',?_⟩
  obtain ⟨hf,hfs,_,_⟩ := hTest time cutoff r R hTime hTime₁ hCut htr hR hRNorm
  have hD (y : ℝ) (hy : |y| < R) : deriv χ y=0 :=
    (eventuallyEq_one_scaledShiftCutoff hR hy).deriv_eq.trans (deriv_const _ _)
  have hFlat (y : ℝ) (hy : |y| ≤ ε) : χ y=1 ∧ deriv χ y=0 :=
    ⟨scaledShiftCutoff_eq_one hR (hy.trans (hεh.trans hhR.le)),hD y (hy.trans_lt (hεh.trans_lt hhR))⟩
  have hSplit := integral_deformedShiftT2SolvedFullArea_sub_central_eq_near_add_outgoing u hu ht.le
    (hf.of_le (by simp)) ((contDiff_scaledShiftCutoff R).of_le (by simp)) hfs (hasCompactSupport_scaledShiftCutoff hR)
    hR hD (q:=q) (h:=h) hε hFlat (fun w hw hy => norm_pos_iff.mp (hc₀.trans_le (hStab w hw hy))) s
  change _ = a*(∫ p in S', T p*deformedShiftT2NearAxisSolved u t f χ ε s (z p))+
    a*(∫ p in S', T p*deformedShiftT2OffRealSolved u t f s T (S \ S') (z p)) at hSplit
  rw [hSplit]
  exact (norm_add_le _ _).trans ((add_le_add hNearRate hOutRate').trans_eq (by ring))

end LevyProbe
