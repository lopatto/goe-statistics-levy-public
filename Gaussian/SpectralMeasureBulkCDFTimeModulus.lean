module

public import Gaussian.SpectralMeasureCDFTimeZero
public import Gaussian.SpectralMeasureFreeCDFTime
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Small-time motion of the actual mixed bulk cumulative. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- A function continuous through positive time and with its correct
initial limit is continuous on the full closed time interval. -/
theorem continuousOn_Icc_zero_of_initial_limit {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (h : ContinuousOn f (Ioc 0 T)) (h₀ : Tendsto f (𝓝[Ioc 0 T] 0) (𝓝 (f 0))) :
    ContinuousOn f (Icc 0 T) := by
  have hI : insert 0 (Ioc 0 T) = Icc 0 T := by
    ext t
    constructor
    · rintro (he|ht)
      · rw [he]
        exact ⟨le_rfl,hT⟩
      · exact ⟨ht.1.le,ht.2⟩
    · intro ht
      exact (lt_or_eq_of_le ht.1).elim (fun hlt => Or.inr ⟨hlt,ht.2⟩) (fun he => Or.inl he.symm)
  rw [← hI]
  intro t ht
  rcases ht with he|ht
  · subst t
    exact continuousWithinAt_insert_self.mpr h₀
  · exact continuousWithinAt_insert.mpr (h t ht)

/-- The bulk cumulative at a fixed atom-free energy moves by at most
twice the density cap times the square root of the variance increment
from initial time. This controls the starting rank bracket uniformly. -/
theorem abs_spectralMeasureFreeCDFAt_time_sub_initial_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {T B E : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hAtom : μ {E} = 0) {m : ℝ → ℂ} (hC : ContinuousOn m (Ioc 0 T))
    (hM : ∀ t ∈ Ioc 0 T, 0 < (m t).im ∧ (m t).im/Real.pi ≤ B ∧
      spectralMeasureStieltjes μ ((E : ℂ)+(t : ℂ)*m t) = m t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |spectralMeasureFreeCDFAt μ t (E : ℂ) (m t)-μ.real (Iic E)| ≤ 2*B*Real.sqrt t := by
  let F := fun a : ℝ => spectralMeasureFreeCDFAt μ a (E : ℂ) (m a)
  have hF₀ : F 0 = μ.real (Iic E) := spectralMeasureFreeCDFAt_zero_real_eq_measureReal_Iic μ E (m 0)
  have hF (a : ℝ) (ha : a ∈ Ioc 0 T) :
      HasDerivWithinAt F ((m a).re*(m a).im/Real.pi) (Ioc 0 T) a := by
    have hHeight : 0 < ((E : ℂ)+(a : ℂ)*m a).im := by
      rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
      exact mul_pos ha.1 (hM a ha).1
    simpa only [zero_add,F] using hasDerivWithinAt_spectralMeasureFreeCDFAt_time_real μ ha ha.1
      (hasDerivWithinAt_const a (Ioc 0 T) E) (hC a ha) hHeight (fun b hb => (hM b hb).2.2.symm)
  have hStart : Tendsto F (𝓝[Ioc 0 T] 0) (𝓝 (F 0)) := by
    rw [hF₀]
    have hTime : Tendsto (fun a : ℝ => a) (𝓝[Ioc 0 T] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hSpec : ∀ᶠ a in 𝓝[Ioc 0 T] 0, 0 < a ∧ 0 < (m a).im ∧
        (m a).im ≤ Real.pi*B ∧ spectralMeasureStieltjes μ ((E : ℂ)+(a : ℂ)*m a) = m a := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have h := (div_le_iff₀ Real.pi_pos).mp (hM a ha).2.1
      exact ⟨ha.1,(hM a ha).1,by simpa only [mul_comm] using h,(hM a ha).2.2⟩
    exact tendsto_spectralMeasureFreeCDFAt_time_zero μ hTime tendsto_const_nhds
      (mul_nonneg Real.pi_pos.le hB) hSpec hAtom
  have hFC : ContinuousOn F (Icc 0 T) :=
    continuousOn_Icc_zero_of_initial_limit hT (fun a ha => (hF a ha).continuousWithinAt) hStart
  let G := fun v : ℝ => F (v^2)
  let U := Real.sqrt T
  have hMap (v : ℝ) (hv : v ∈ Icc 0 U) : v^2 ∈ Icc 0 T :=
    ⟨sq_nonneg _,(pow_le_pow_left₀ hv.1 hv.2 2).trans_eq (Real.sq_sqrt hT)⟩
  have hGC : ContinuousOn G (Icc 0 U) := hFC.comp (by fun_prop) hMap
  have hDer (v : ℝ) (hv : v ∈ Ioo 0 U) : HasDerivAt G
      (((m (v^2)).re*(m (v^2)).im/Real.pi)*(2*v)) v := by
    have hI : v^2 < T := (pow_lt_pow_left₀ hv.2 hv.1.le (by decide : (2 : ℕ) ≠ 0)).trans_eq
      (Real.sq_sqrt hT)
    have hNear : Ioc 0 T ∈ 𝓝 (v^2) :=
      Filter.mem_of_superset (Ioo_mem_nhds (sq_pos_of_pos hv.1) hI) Ioo_subset_Ioc_self
    have hFder := (hF (v^2) ⟨sq_pos_of_pos hv.1,hI.le⟩).hasDerivAt hNear
    have hSq : HasDerivAt (fun x : ℝ => x^2) (2*v) v := by
      simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using hasDerivAt_pow 2 v
    exact hFder.comp (h := fun x : ℝ => x^2) v hSq
  have hD (v : ℝ) (hv : v ∈ Ioo 0 U) : |deriv G v| ≤ 2*B := by
    have hV := hMap v (Ioo_subset_Icc_self hv)
    have hMv := hM (v^2) ⟨sq_pos_of_pos hv.1,hV.2⟩
    have hShift := norm_subordination_shift_le_sqrt μ (sq_pos_of_pos hv.1)
      (z := (E : ℂ)) (by rw [Complex.ofReal_im]) hMv.1 hMv.2.2
    rw [norm_mul,Complex.norm_of_nonneg (sq_nonneg v),Real.sqrt_sq hv.1.le] at hShift
    have hNorm : v*‖m (v^2)‖ ≤ 1 := by
      apply (mul_le_mul_iff_left₀ hv.1).mp
      calc
        v*‖m (v^2)‖*v = v^2*‖m (v^2)‖ := by ring
        _ ≤ v := hShift
        _ = 1*v := (one_mul v).symm
    have hRe : v*|(m (v^2)).re| ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hv.1.le).trans hNorm
    have hP : 0 ≤ (m (v^2)).im/Real.pi := div_nonneg hMv.1.le Real.pi_pos.le
    rw [(hDer v hv).deriv,mul_div_assoc,abs_mul,abs_mul,abs_of_nonneg hP,
      abs_of_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hv.1.le)]
    calc
      _ = 2*((v*|(m (v^2)).re|)*((m (v^2)).im/Real.pi)) := by ring
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_left (mul_le_mul hRe hMv.2.1 hP zero_le_one)
          (by norm_num : 0 ≤ (2 : ℝ))
  have hDiff : DifferentiableOn ℝ G (interior (Icc 0 U)) := by
    rw [interior_Icc]
    exact fun v hv => (hDer v hv).differentiableAt.differentiableWithinAt
  have hU : Real.sqrt t ∈ Icc 0 U := ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt ht.2⟩
  have hZero : 0 ∈ Icc 0 U := left_mem_Icc.mpr (Real.sqrt_nonneg _)
  have hUpper := (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hGC hDiff
    (fun v hv => (abs_le.mp (hD v (by simpa only [interior_Icc] using hv))).2)
    0 hZero (Real.sqrt t) hU hU.1
  have hLower := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hGC hDiff
    (fun v hv => (abs_le.mp (hD v (by simpa only [interior_Icc] using hv))).1)
    0 hZero (Real.sqrt t) hU hU.1
  have hAbs : |G (Real.sqrt t)-G 0| ≤ 2*B*Real.sqrt t := by
    rw [abs_le]
    exact ⟨by simpa only [sub_zero,neg_mul] using hLower,by simpa only [sub_zero] using hUpper⟩
  simpa only [G,Real.sq_sqrt ht.1,zero_pow (by decide : (2 : ℕ) ≠ 0),hF₀,F] using hAbs

end LevyProbe
