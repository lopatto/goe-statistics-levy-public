module

public import Gaussian.DeformedShiftNativeLoopEvents
public import Gaussian.DeformedShiftSmallHeightCovariance
public import Gaussian.ShiftHelfferPairedSmallStrip
public import Gaussian.GOESpectralPhase
import Gaussian.GOEConditioning
import Gaussian.GOEStart

/-! The native thin strip is charged to the single Poisson count at its
upper height, with a separate reciprocal-radius exterior test tail. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace LevyProbe

/-- Removing the two-sided near-axis strip at the native local-law
height uses the original diagonal regularity on the central physical
window and the global inverse-height cap elsewhere. -/
theorem eventually_norm_integral_deformedShift_covariance_nearAxis_le
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
      RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
      (∀ j k, j ≠ k → symmetricFill u j k = 0) →
      ∀ {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
        (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
        (hfI : Integrable (fun x => |deriv (deriv f) x|))
        {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
        (heven : ∀ y, χ (-y) = χ y) (s ℓ : ℝ),
      2*(n : ℝ)^(4*δ-1) ≤ ℓ → ℓ ≤ (1/(16*A^2))/2 →
      let μ := gaussianFrom u t
      let C := Icc (E₀-r/4) (E₀+r/4)
      let W := shiftSpectralPhase μ f s
      ℓ < e →
      ‖∫ p in {p : ℝ × ℝ | |p.2| ≤ ℓ},
        helfferDbarTwice f χ p.1 p.2*shiftResolventCovariance μ W p.1 p.2‖ ≤
        4*(n : ℝ)*ℓ^2*(A+4)*(∫ x, |deriv (deriv f) x|)+
          4*(n : ℝ)*ℓ*(∫ x in Cᶜ, |deriv (deriv f) x|) := by
  let H := 1/(16*A^2)
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨K₀,hK₀,D₀,hD₀,hEvent⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  filter_upwards [hEvent] with n hEvent
  obtain ⟨hn,hEvent⟩ := hEvent
  intro u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu f χ hf hχ hfS hχS hfI e he hflat heven s ℓ hℓLo hℓH μ C W hℓe
  obtain ⟨ht,G,hG,hPG,hLoop⟩ := hEvent u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₁ ht₂ hu
  let N := (n : ℝ)
  let K := K₀*N^δ+2
  let i : Fin n := ⟨0,hn⟩
  let c₀ := 4*N*ℓ*(A+4)
  let c₁ := (4*N:ℝ)
  let B (x : ℝ) := c₀+Cᶜ.indicator (fun _ => c₁) x
  let F (p : ℝ × ℝ) := shiftResolventCovariance μ W p.1 p.2
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by change 1 ≤ (n : ℝ); exact_mod_cast (Nat.succ_le_of_lt hn)
  have hℓ : 0 < ℓ := (mul_pos (by norm_num) (Real.rpow_pos_of_pos hN _)).trans_le hℓLo
  have hA₀ : 0 ≤ A := zero_le_one.trans hA.le
  have hWm : Measurable W := measurable_shiftSpectralPhase μ hf.continuous.measurable s
  have hWb (w : UpperEntries n) : ‖W w‖ ≤ 1 := (norm_shiftSpectralPhase μ f s w).le
  have hC : MeasurableSet C := measurableSet_Icc
  have hB : Measurable B := measurable_const.add (measurable_const.indicator hC.compl)
  have hc₁ : 0 ≤ c₁ := by unfold c₁; positivity
  have hB₀ (x : ℝ) : 0 ≤ B x := add_nonneg (by unfold c₀; positivity)
    (indicator_nonneg (fun _ _ => hc₁) x)
  have hS := hfI.mul_const c₀
  have hT' := (hfI.mul_const c₁).indicator hC.compl
  have hIeq : (fun x => |deriv (deriv f) x| *B x) =
      fun x => |deriv (deriv f) x| *c₀+Cᶜ.indicator (fun y => |deriv (deriv f) y| *c₁) x := by
    funext x
    by_cases hx : x ∈ Cᶜ
    · simp only [B,indicator_of_mem hx,mul_add]
    · simp only [B,indicator_of_notMem hx,add_zero]
  have hL : Integrable (fun x => |deriv (deriv f) x| *B x) := by
    rw [hIeq]
    exact hS.add hT'
  have hZI := (integral_helfferDbarTwice_mul_shiftResolventCovariance (μ := μ)
    hf hχ hfS hχS he hflat heven hWm zero_le_one hWb).1
  have hPoisson (x : ℝ) (hx : x ∈ C) : (∫ w, (traceResolvent w x ℓ).im ∂μ) ≤ A+4 := by
    let z := (x : ℂ)+(ℓ : ℂ)*Complex.I
    have hzRe : z.re = x := by simp [z,Complex.mul_re]
    have hzIm : z.im = ℓ := by simp [z,Complex.mul_im]
    have hzAbs : |z.im| = ℓ := by rw [hzIm,abs_of_pos hℓ]
    have hz := ne_of_eq_of_ne hzIm hℓ.ne'
    obtain ⟨ha,ha₁,hNa,hKN,hR,hRη,hClip,hWard,hFreeLo,hFreeHi,hResp,hStab,hP16,hMean,hLocal,hRest⟩ :=
      hLoop z (by simpa only [hzRe] using hx) (by simpa only [hzAbs] using hℓLo)
        (by simpa only [hzAbs,H] using hℓH)
    have ha₁' : ℓ ≤ 1 := by simpa only [hzAbs] using ha₁
    have hNa' : 1 ≤ N*ℓ := by simpa only [hzAbs] using hNa
    have hKN' : K ≤ N*ℓ := by simpa only [hzAbs] using hKN
    have hP : μ.real Gᶜ ≤ ℓ := by
      refine hP16.trans ?_
      rw [hzAbs]
      have hFr : ℓ/N ≤ 1 := (div_le_one hN).2 (ha₁'.trans hN₁)
      calc
        _ ≤ (ℓ/N)^1 := pow_le_pow_of_le_one (by positivity) hFr (by decide : (1:ℕ) ≤ 16)
        _ = ℓ/N := pow_one _
        _ ≤ ℓ := div_le_self hℓ.le hN₁
    have hLo (w : UpperEntries n) (hw : w ∈ G) : (traceResolvent w x ℓ).im ≤ A+3 := by
      let m := traceResolvent w x ℓ
      let c := normalizedMinorResolventTrace w i x ℓ
      let d := deformedFreeStieltjesComplex u t z
      have hRank : ‖m-c‖ ≤ 2/(N*ℓ) := by
        simpa only [abs_of_pos hℓ] using norm_traceResolvent_sub_normalizedMinor_le_inv_abs_height w i x hℓ.ne'
      have hMinor : ‖c-d‖ ≤ K/(N*ℓ) := by
        simpa only [c,d,hzRe,hzIm,hzAbs,abs_of_pos hℓ] using hLocal w hw i z (mem_insert _ _)
      have hRank' : ‖m-c‖ ≤ 2 := hRank.trans (div_le_self (by norm_num) hNa')
      have hMinor' : ‖c-d‖ ≤ 1 := hMinor.trans ((div_le_one (by positivity)).2 hKN')
      have hFree : d.im ≤ A := (le_abs_self _).trans hFreeHi
      have hI₁ : m.im-c.im ≤ 2 := (Complex.im_le_norm (m-c)).trans hRank'
      have hI₂ : c.im-d.im ≤ 1 := (Complex.im_le_norm (c-d)).trans hMinor'
      change m.im ≤ A+3
      linarith only [hI₁,hI₂,hFree]
    have h := integral_im_traceResolvent_le_of_good_event (μ := μ) hn x hℓ (by positivity : 0 ≤ A+3) hG hLo
    refine h.trans ?_
    calc
      _ ≤ A+3+ℓ⁻¹*ℓ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hP (by positivity))
      _ = _ := by rw [inv_mul_cancel₀ hℓ.ne']; ring
  have hBF (x y : ℝ) (hy : 0 < y) (hyℓ : y ≤ ℓ) :
      ‖(y : ℂ)*(F (x,y)-F (x,-y))‖ ≤ B x := by
    refine (norm_height_mul_shiftResolventCovariance_sub_reflect_le hn hWm hWb x hy hyℓ).trans ?_
    by_cases hx : x ∈ C
    · simpa only [B,indicator_of_notMem (show x ∉ Cᶜ from fun hh => hh hx),add_zero,c₀]
        using mul_le_mul_of_nonneg_left (hPoisson x hx) (by positivity : 0 ≤ 4*N*ℓ)
    · have hG₀ := integral_im_traceResolvent_le_of_good_event (μ := μ) hn x hℓ
        (show 0 ≤ (0:ℝ) from le_rfl) (G := ∅) MeasurableSet.empty (by simp)
      simp only [compl_empty,probReal_univ,zero_add,mul_one] at hG₀
      unfold B
      rw [indicator_of_mem hx]
      refine (mul_le_mul_of_nonneg_left hG₀ (by positivity : 0 ≤ 4*N*ℓ)).trans ?_
      have heq : 4*N*ℓ*ℓ⁻¹ = c₁ := by unfold c₁; field_simp
      rw [heq]
      exact le_add_of_nonneg_left (by unfold c₀; positivity)
  have h := norm_integral_helfferDbarTwice_mul_pairedSmallStrip_le hf hℓ.le hℓe hflat hB hB₀ hL
    (F := F) hZI.integrableOn hBF
  refine h.trans_eq ?_
  rw [hIeq,integral_add hS hT',integral_indicator hC.compl,integral_mul_const,integral_mul_const]
  unfold c₀ c₁
  ring

end LevyProbe
