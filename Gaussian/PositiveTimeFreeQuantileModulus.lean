module

public import Gaussian.NativeInitialRankBracketing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A deterministic time modulus for the free classical locations. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

private theorem hasDerivAt_shifted_energy_sqrt (E a : ℝ) {t : ℝ} (ht : a < t) :
    HasDerivAt (fun u => E+2*Real.sqrt (u-a)) (Real.sqrt (t-a))⁻¹ t := by
  have hp := sub_pos.mpr ht
  have h := ((Real.hasDerivAt_sqrt hp.ne').comp t ((hasDerivAt_id t).sub_const a)).const_mul 2
  convert h.const_add E using 1
  · rfl
  · simp only [mul_one]
    field_simp [(Real.sqrt_pos.2 hp).ne']

private theorem hasDerivAt_shifted_energy_sub_sqrt (E a : ℝ) {t : ℝ} (ht : a < t) :
    HasDerivAt (fun u => E-2*Real.sqrt (u-a)) (-(Real.sqrt (t-a))⁻¹) t := by
  convert (hasDerivAt_shifted_energy_sqrt (-E) a ht).neg using 1
  ext u
  simp only [Pi.neg_apply]
  ring

/-- The free CDFs at two positive times bracket each other under
energy shifts of twice the square root of elapsed variance. -/
theorem freeBranchCDF_displacement_between_positive_times {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (E : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    freeBranchCDF v (ha.trans_le hab) ((E-2*Real.sqrt (b-a) : ℝ) : ℂ) ≤
      freeBranchCDF v ha (E : ℂ) ∧
    freeBranchCDF v ha (E : ℂ) ≤
      freeBranchCDF v (ha.trans_le hab) ((E+2*Real.sqrt (b-a) : ℝ) : ℂ) := by
  have hb := ha.trans_le hab
  let Eplus := fun t : ℝ => E+2*Real.sqrt (t-a)
  let Eminus := fun t : ℝ => E-2*Real.sqrt (t-a)
  have hH (η : ℝ) (hη : 0 < η) :
      freeBranchCDF v hb ((Eminus b : ℂ)+(η : ℂ)*Complex.I) ≤
        freeBranchCDF v ha ((E : ℂ)+(η : ℂ)*Complex.I) ∧
      freeBranchCDF v ha ((E : ℂ)+(η : ℂ)*Complex.I) ≤
        freeBranchCDF v hb ((Eplus b : ℂ)+(η : ℂ)*Complex.I) := by
    let P := fun f : ℝ → ℝ => fun t => (f t : ℂ)+(η : ℂ)*Complex.I
    have hZ (f : ℝ → ℝ) (t : ℝ) : (P f t).im = η := by simp [P,Complex.mul_im]
    have hPos (f : ℝ → ℝ) (t : ℝ) : 0 < (P f t).im := by rw [hZ]; exact hη
    have hCont (f : ℝ → ℝ) (hf : Continuous f) :
        ContinuousOn (timeFreeCDF v (P f)) (Icc a b) := by
      intro t ht
      exact (continuousAt_timeFreeCDF_fixedHeight v _ (ha.le.trans ht.1) hη (hZ f)
        ((Complex.continuous_ofReal.comp hf).add continuous_const).continuousAt).continuousWithinAt
    have hSqrt : Continuous (fun t : ℝ => Real.sqrt (t-a)) :=
      Real.continuous_sqrt.comp (continuous_id.sub continuous_const)
    have hpC : ContinuousOn (timeFreeCDF v (P Eplus)) (Icc a b) :=
      hCont Eplus (continuous_const.add (hSqrt.const_mul 2))
    have hmC : ContinuousOn (timeFreeCDF v (P Eminus)) (Icc a b) :=
      hCont Eminus (continuous_const.sub (hSqrt.const_mul 2))
    have hD (f : ℝ → ℝ) {t : ℝ} (ht : a < t) :
        |(timeFreeStieltjes v (P f) t).re| ≤ (Real.sqrt (t-a))⁻¹ := by
      have ht₀ := ha.trans ht
      have h := (Complex.abs_re_le_norm (timeFreeStieltjes v (P f) t)).trans
        (norm_timeFreeStieltjes_le_inv_sqrt v (P f) ht₀ (hPos f t).le)
      exact h.trans (inv_anti₀ (Real.sqrt_pos.2 (sub_pos.mpr ht))
        (Real.sqrt_le_sqrt (sub_le_self _ ha.le)))
    have hpD (t : ℝ) (ht : a < t) :
        HasDerivAt (timeFreeCDF v (P Eplus))
          (((Real.sqrt (t-a))⁻¹+(timeFreeStieltjes v (P Eplus) t).re) *
             (timeFreeStieltjes v (P Eplus) t).im/Real.pi) t :=
      hasDerivAt_timeFreeCDF_energyPath v Eplus (ha.trans ht) hη (hasDerivAt_shifted_energy_sqrt E a ht)
    have hmD (t : ℝ) (ht : a < t) :
        HasDerivAt (timeFreeCDF v (P Eminus))
          ((-(Real.sqrt (t-a))⁻¹+(timeFreeStieltjes v (P Eminus) t).re) *
             (timeFreeStieltjes v (P Eminus) t).im/Real.pi) t :=
      hasDerivAt_timeFreeCDF_energyPath v Eminus (ha.trans ht) hη
        (hasDerivAt_shifted_energy_sub_sqrt E a ht)
    have hp : MonotoneOn (timeFreeCDF v (P Eplus)) (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hpC
      · intro t ht
        rw [interior_Icc] at ht
        exact (hpD t ht.1).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hpD t ht.1).deriv]
        exact div_nonneg (mul_nonneg (by linarith only [(abs_le.mp (hD Eplus ht.1)).1])
          (timeFreeStieltjes_im_nonneg v (P Eplus) (hPos Eplus t))) Real.pi_pos.le
    have hm : AntitoneOn (timeFreeCDF v (P Eminus)) (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hmC
      · intro t ht
        rw [interior_Icc] at ht
        exact (hmD t ht.1).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hmD t ht.1).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith only [(abs_le.mp (hD Eminus ht.1)).2])
            (timeFreeStieltjes_im_nonneg v (P Eminus) (hPos Eminus t))) Real.pi_pos.le
    have h₀ : a ∈ Icc a b := ⟨le_rfl,hab⟩
    have h₁ : b ∈ Icc a b := ⟨hab,le_rfl⟩
    have hL := hm h₀ h₁ hab
    have hU := hp h₀ h₁ hab
    rw [timeFreeCDF_eq_freeBranchCDF v _ hb, timeFreeCDF_eq_freeBranchCDF v _ ha] at hL
    rw [timeFreeCDF_eq_freeBranchCDF v _ ha, timeFreeCDF_eq_freeBranchCDF v _ hb] at hU
    exact ⟨by simpa [P,Eminus] using hL,by simpa [P,Eplus] using hU⟩
  have hFree (t y : ℝ) (ht : 0 < t) : Tendsto
      (fun η : ℝ => freeBranchCDF v ht ((y : ℂ)+(η : ℂ)*Complex.I))
      (𝓝[>] 0) (𝓝 (freeBranchCDF v ht (y : ℂ))) := by
    have hC : Continuous (fun η : ℝ => (y : ℂ)+(η : ℂ)*Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hL := (hC.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    change Tendsto (fun η : ℝ => (y : ℂ)+(η : ℂ)*Complex.I) (𝓝[>] (0 : ℝ))
      (𝓝 ((y : ℂ)+((0 : ℝ) : ℂ)*Complex.I)) at hL
    simp only [Complex.ofReal_zero,zero_mul,add_zero] at hL
    exact ((continuous_freeBranchCDF v ht).continuousAt (x := (y : ℂ))).tendsto.comp hL
  refine ⟨le_of_tendsto_of_tendsto (hFree b (Eminus b) hb) (hFree a E ha) ?_,
    le_of_tendsto_of_tendsto (hFree a E ha) (hFree b (Eplus b) hb) ?_⟩
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with η hη
    exact (hH η hη).1
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with η hη
    exact (hH η hη).2

/-- A free classical location is one-half Hölder in positive variance time. -/
theorem abs_freeClassicalLocation_sub_le_two_sqrt_time {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (i : Fin n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |freeClassicalLocation u b i-freeClassicalLocation u a i| ≤ 2*Real.sqrt |b-a| := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let p := ((i : ℝ)+(if Even n then 1 else 1/2))/(n : ℝ)
  let F (t : ℝ) (ht : 0 < t) := fun E : ℝ => freeBranchCDF (eigenvalue u) ht (E : ℂ)
  have hγ (t : ℝ) (ht : 0 < t) : freeClassicalLocation u t i = classicalSpectralLocation (F t ht) p := by
    have he : F t ht = fun E => ∫ s in Iic E, freeDensity u t s :=
      funext (freeBranchCDF_eq_integral_Iic_freeDensity hn u ht)
    rw [he]
    rfl
  have hp : 0 < p := by
    unfold p
    split <;> positivity
  have hInf (t : ℝ) (ht : 0 < t) : BddBelow {E : ℝ | p ≤ F t ht E} := by
    obtain ⟨L,hL⟩ := (Set.finite_range (eigenvalue u)).bddBelow
    refine ⟨L-2*Real.sqrt t-1,fun E hE => ?_⟩
    by_contra! hlt
    have hzero : F t ht E = 0 := freeBranchCDF_eq_zero_of_far_left _ ht E fun j => by
      have h := hL (Set.mem_range_self j)
      change L ≤ eigenvalue u j at h
      linarith only [hlt,h]
    exact hp.not_ge (hzero ▸ hE)
  have hMem (t : ℝ) (ht : 0 < t) :
      freeClassicalLocation u t i ∈ {E : ℝ | p ≤ F t ht E} :=
    (freeBranchCDF_freeClassicalLocation hn u ht i).ge
  have hLe (t : ℝ) (ht : 0 < t) {y : ℝ} (hy : p ≤ F t ht y) : freeClassicalLocation u t i ≤ y := by
    rw [hγ t ht]
    exact csInf_le (hInf t ht) hy
  have hOrdered (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      |freeClassicalLocation u t i-freeClassicalLocation u s i| ≤ 2*Real.sqrt (t-s) := by
    let Δ := 2*Real.sqrt (t-s)
    let x := freeClassicalLocation u s i
    let y := freeClassicalLocation u t i
    let ht := hs.trans_le hst
    have h₂ := (freeBranchCDF_displacement_between_positive_times (eigenvalue u) x hs hst).2
    have hB : y ≤ x+Δ := hLe t ht ((hMem s hs).trans h₂)
    have h₁ := (freeBranchCDF_displacement_between_positive_times (eigenvalue u) (y+Δ) hs hst).1
    have hsub : y+Δ-2*Real.sqrt (t-s) = y := by unfold Δ; ring
    rw [hsub] at h₁
    have hA : x ≤ y+Δ := hLe s hs ((hMem t ht).trans h₁)
    exact abs_le.mpr ⟨by linarith only [hA],by linarith only [hB]⟩
  rcases le_total a b with hab|hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hOrdered a b ha hab
  · rw [abs_sub_comm (freeClassicalLocation u b i), abs_sub_comm b a,
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hOrdered b a hb hba

end LevyProbe
