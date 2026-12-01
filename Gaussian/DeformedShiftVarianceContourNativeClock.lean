module

public import Gaussian.DeformedShiftVarianceContourBoundedClock
public import Gaussian.DeformedShiftVarianceContourHeatApproximation
public import Gaussian.PolynomialSpectrumBound

/-! The exact native heat clock and cutoff may change by fixed factors.
The bulk contour follows half the available regularity radius. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace LevyProbe

theorem eventually_log_le_deformedShiftVarianceContourHeatVariance_native_clock
    {δ A ω₀ ω₁ α ξ b κ K : ℝ} (hδ : 0 < δ) (hA : 1 < A)
    (hα : 0 < α) (hGap : ω₁+α < ω₀) (hω₀ : ω₀ < 1)
    (hκ : 0 < κ) (hK : 0 < K) (hHeight : ξ+ω₀ ≤ 2*ω₁)
    {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r R : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(ω₁-1) ≤ (time n:ℝ) ∧
      (time n:ℝ) ≤ b*(n:ℝ)^(ω₁-1) ∧ time n ≤ cutoff n ∧
      κ*(n:ℝ)^(ω₁+α-1) ≤ r n ∧ r n ≤ K*(n:ℝ)^(ω₁+α-1))
    (hR : ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^A ≤ R n) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      let t := (n:ℝ)^(ω₀-1)
      let ε := (n:ℝ)^(ξ-1)
      let f := deformedShiftGrowingRawHeatProfileTest (time n) density (cutoff n) (r n) (R n)
      let χ := scaledShiftCutoff (R n)
      ∀ (u : UpperEntries n) (r₀ η₀ : ℝ),
        0 < r₀ → r₀ ≤ 1 → (n:ℝ)^(δ-1) ≤ η₀ →
        (n:ℝ)^(2*δ)*η₀ < r₀ → RegularAt u 0 r₀ η₀ 1 A →
        (n:ℝ)^δ*η₀ ≤ t → t ≤ (n:ℝ)^(-δ)*r₀^2 →
        (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        c*Real.log (n:ℝ) ≤ deformedShiftVarianceContourVariance u t f χ (-(3*R n)) (3*R n) ε (2*R n) := by
  have hScales := eventually_deformedShiftVarianceContour_bounded_clock_powers hα hGap hω₀ hκ
    hHeight time cutoff r hScale
  obtain ⟨C,hC,n₀,hApprox⟩ := eventually_abs_deformedShiftVarianceContourHeatVariance_sub_Hilbert_le
    hδ hA (by norm_num : (0:ℝ)<2) hρ
  obtain ⟨D,hD,hHilbert⟩ := eventually_log_le_deformedShiftVarianceContourHilbert_of_bounded_clock
    hα hGap hω₀ hκ hK hHeight hρ time cutoff r hScale
  let ρ := (density:ℝ)
  have hρ₀ : 0 < ρ := hρ
  let d := D/(2*Real.pi^2)
  have hd : 0 < d := by unfold d; positivity
  have hLog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hξ : ξ < 1 := by linarith only [hα,hGap,hω₀,hHeight]
  have hεlim : Tendsto (fun n : ℕ => (n:ℝ)^(-(1-ξ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hξ)).comp tendsto_natCast_atTop_atTop
  have hδlim : Tendsto (fun n : ℕ => (n:ℝ)^(-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hSlender : Tendsto (fun n : ℕ => K*(n:ℝ)^(-(ω₀-(ω₁+α)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      Tendsto.const_mul K ((tendsto_rpow_neg_atTop (sub_pos.mpr hGap)).comp tendsto_natCast_atTop_atTop)
  have hRlim : Tendsto (fun n : ℕ => (n:ℝ)^A) atTop atTop :=
    (tendsto_rpow_atTop (zero_lt_one.trans hA)).comp tendsto_natCast_atTop_atTop
  refine ⟨d,hd,?_⟩
  filter_upwards [hScales,hHilbert,hR,eventually_ge_atTop n₀,hLog.eventually (eventually_ge_atTop (C/d)),
    hεlim.eventually (Iio_mem_nhds (by positivity : 0 < 1/(16*A^2))),
    hδlim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/324)),
    hSlender.eventually (Iio_mem_nhds (half_pos hρ₀)),
    hRlim.eventually_ge_atTop ((4*ρ)⁻¹)] with n hS hH hRN hn hBig hεB hδB hSlender' hR'
  intro t ε f χ u r₀ η₀ hr₀ hr₁ hη₀ hScale₀ hReg ht₀ ht₂ hu
  obtain ⟨hn₀,hTime,hTime₁,hCut,hr,_,hratio,hεPos,hεt,_⟩ := hS
  let N := (n:ℝ)
  let q := r₀/2
  have hN : 0 < N := Nat.cast_pos.mpr hn₀
  have hN₁ : 1 ≤ N := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt hn₀)
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have htOne : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by linarith only [hω₀])
  have ht₁ : t ≤ N^(-δ)*r₀ := ht₂.trans
    (mul_le_mul_of_nonneg_left (by nlinarith only [hr₀,hr₁]) (Real.rpow_nonneg hN.le _))
  have hSmall : Real.sqrt t ≤ r₀/18 := by
    have hm := mul_le_mul_of_nonneg_right hδB.le (sq_nonneg r₀)
    have he : t ≤ (r₀/18)^2 := by
      have hh := ht₂.trans hm
      linarith only [hh]
    have hh := Real.sqrt_le_sqrt he
    rwa [Real.sqrt_sq (by positivity : 0 ≤ r₀/18)] at hh
  have htSqrt : t ≤ Real.sqrt t := by
    have hh := Real.sqrt_le_sqrt htOne
    rw [Real.sqrt_one] at hh
    nlinarith only [Real.sq_sqrt ht.le,Real.sqrt_nonneg t,hh]
  have hTq : 2*t ≤ q := by unfold q; linarith only [htSqrt,hSmall,hr₀]
  have hSratio : 2*r n/ρ ≤ t := by
    apply (div_le_iff₀ hρ₀).mpr
    have hBound : r n/t ≤ ρ/2 := hratio.trans (by
      change K*N^(ω₁+α-ω₀) ≤ ρ/2
      rw [show ω₁+α-ω₀ = -(ω₀-(ω₁+α)) by ring]
      exact hSlender'.le)
    have h := (div_le_iff₀ ht).mp hBound
    linarith only [h]
  have hGap' : 2*r n/ρ+8*Real.sqrt t ≤ q := by
    unfold q
    linarith only [hSratio,htSqrt,hSmall]
  have h4R : 4 ≤ R n := by
    have h := mul_le_mul_of_nonneg_left (Real.one_le_rpow hN₁ (zero_lt_one.trans hA).le)
      (by norm_num : (0:ℝ)≤4)
    simpa only [mul_one] using h.trans hRN
  have hR₁ : 1 ≤ R n := by linarith only [h4R]
  have hρR : 1 ≤ ρ*R n := by
    have hInv := mul_le_mul_of_nonneg_left hR' (by positivity : 0 ≤ 4*ρ)
    rw [mul_inv_cancel₀ (by positivity : 4*ρ≠0)] at hInv
    calc
      _ ≤ (4*ρ)*N^A := hInv
      _ = ρ*(4*N^A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRN hρ₀.le
  have hε₀ : ε ≤ 1/(16*A^2) := by
    change N^(-(1-ξ)) < 1/(16*A^2) at hεB
    rw [neg_sub] at hεB
    exact hεB.le
  have hWindow : Icc (-q) q ⊆ Icc (0-r₀/2) (0+r₀/2) := by simp only [q,zero_sub,zero_add,Subset.rfl]
  have hSpec (j : Fin n) : |eigenvalue u j| ≤ R n/4 := by
    refine ((abs_eigenvalue_le_symmetricFill_opNorm u j).trans hReg.2.1).trans ?_
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    rwa [mul_comm]
  have hV := hApprox n hn hn₀ u 0 r₀ η₀ t hr₀ hr₁ hη₀ hScale₀ hReg ht₀ ht₁ hu
    (time n) (cutoff n) hTime hTime₁ hCut
    (r:=r n) (R:=R n) (q:=q) (ε:=ε) (T:=2*t)
    hr hR₁ hρR hεPos hεt hε₀ (by linarith only [hSratio]) le_rfl hTq
    (by unfold q; linarith only [h4R,hr₁]) hGap' (by linarith only [hSmall,hr₁,h4R]) hWindow hSpec
  let g := goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)
  let T := 2*t
  let H := deformedShiftVarianceContourHilbertKernel (2*ε)
  let Q := ∫ x in Icc (-T) T, g x*(∫ y in Icc (-T) T, deriv g y*H (x-y))
  let V := deformedShiftVarianceContourVariance u t f χ (-(3*R n)) (3*R n) ε (2*R n)
  change D*Real.log N ≤ Q at hH
  change |V-(1/Real.pi^2)*Q| ≤ C at hV
  have hBig' : C ≤ d*Real.log N := by
    rw [mul_comm d]
    exact (div_le_iff₀ hd).mp hBig
  have hH' := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 1/Real.pi^2)
  have hCoeff : (1/Real.pi^2)*(D*Real.log N) = 2*(d*Real.log N) := by
    unfold d
    ring
  rw [hCoeff] at hH'
  have hV' := (abs_le.mp hV).1
  change d*Real.log N ≤ V
  linarith only [hH',hV',hBig']

end LevyProbe
