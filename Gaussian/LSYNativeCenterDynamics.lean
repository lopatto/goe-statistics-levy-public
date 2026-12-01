module

public import Gaussian.FiniteNativeQuantileTime
public import Gaussian.LSYNativeEndpointTraceScale
public import Gaussian.NativeBoundaryTraceModulus
public import Gaussian.PositiveTimeFreeQuantileModulus
public import Gaussian.EntryApplication

/-! Exact original native center velocity with the regularity needed for A.9.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- Across the actual short elapsed-time window, the native fixed-rank
center stays in the bulk, has its exact characteristic velocity, and
its physical transform has the (C/t_0) space and height moduli. -/
theorem exists_eventually_lsy_nativeCenter_dynamics
    {δ κ A : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hκ' : 4*κ ≤ δ) (hA : 1 < A) :
    let H := 1/(16*A^2)
    ∃ K > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (G g t₀ T : ℝ)
    (i₀ : Fin n),
      0 < G → G ≤ 1 → (n : ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      (n : ℝ)^δ*g ≤ t₀ → t₀ ≤ (n : ℝ)^(-δ)*G^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) → freeClassicalLocation u t₀ i₀ = 0 →
      0 ≤ T → T ≤ t₀ →
      let γ := fun t => freeClassicalLocation u (t₀+t) i₀
      let _ : Nonempty (Fin n) := ⟨i₀⟩
      let m := fun t E => finiteFreeRealStieltjes (eigenvalue u) (t₀+t) E
      γ 0 = 0 ∧ ContinuousOn γ (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, γ t ∈ Ioo (-(G/2)) (G/2)) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt γ (-(m t (γ t)).re) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ E ∈ Icc (-(G/2)) (G/2), ∀ η ∈ Ioc (0 : ℝ) H,
        ‖freeStieltjes u (t₀+t) E η-m t E‖ ≤ (K/t₀)*η) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ E ∈ Icc (-(G/2)) (G/2), ∀ E' ∈ Icc (-(G/2)) (G/2),
        ‖m t E'-m t E‖ ≤ (K/t₀)*|E'-E| := by
  intro H
  let c := 1/A
  let b := min 1 (c/(A*(1+(4*A^2)^2)))
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hb : 0 < b := lt_min (by norm_num) (by unfold c; positivity)
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨n₀,hSlope⟩ := eventually_diagonalCharacteristic_regular_native hκ
    (by norm_num : 0 < (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1) hA
  refine ⟨b⁻¹+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n₀,
    eventually_lsy_nativeEndpoint_trace_scale hδ hκ hκ' hH,
    eventually_lsy_interpolation_initial_separation hδ (β := 0) (L := 0) le_rfl (by norm_num)
      le_rfl (by norm_num : 0 < (1/4 : ℝ))]
    with n hn hScale hMargin
  intro u G g t₀ T i₀ hG hG₁ hg hReg ht₀ ht₁ hDiag hInit hT hTime γ hN m
  let _ : Nonempty (Fin n) := hN
  have hn₀ : 0 < n := Nat.zero_lt_of_lt i₀.isLt
  have hGsq : G^2 ≤ G := by nlinarith only [mul_nonneg hG.le (sub_nonneg.mpr hG₁)]
  obtain ⟨ht₀pos,hg',hGap,_,hSource⟩ := hScale G g t₀ T hG hG₁ hg ht₀ ht₁ hTime
  obtain ⟨_,_,_,_,_,hMargin,_⟩ := hMargin G g t₀ hG hG₁ hg ht₀ ht₁
  have hH₁ : H ≤ 1/2 := by
    unfold H
    have hA₂ : 1 ≤ A^2 := one_le_pow₀ hA.le
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [hA₂])
  let J := Icc (-(G/2)) (G/2)
  let I := Icc (0 : ℝ) T
  have hStable (t : ℝ) (ht : t ∈ I) (E : ℝ) (hE : E ∈ J) (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) H) :
      c ≤ (freeStieltjes u (t₀+t) E η).im ∧
      b ≤ (characteristicSlope (fun i => symmetricFill u i i) (t₀+t) (subordinatePoint u (t₀+t) E η)).re := by
    have hUp : t₀+t ≤ (n : ℝ)^(-κ)*G :=
      (hSource t ht).2.trans (mul_le_mul_of_nonneg_left hGsq (by positivity))
    have hRect : InRectangle (Icc (0-(1-(1/2 : ℝ))*G) (0+(1-(1/2 : ℝ))*G))
        0 (1-(1/2 : ℝ)*G) E η := by
      refine ⟨?_,hη.1,hη.1.le,?_⟩
      · convert hE using 1 <;> (unfold J; congr 1 <;> ring)
      · exact hη.2.trans (hH₁.trans (by linarith only [hG₁]))
    have h := (hSlope n hn hn₀ u 0 G g (t₀+t) hG hG₁ hg' hGap
      (regularAt_height_one_of_ten hReg) (hSource t ht).1 hUp hDiag).2.2 E η hRect
    exact ⟨h.1,h.2.2.2⟩
  have hPos (t : ℝ) (ht : t ∈ I) : 0 < t₀+t := add_pos_of_pos_of_nonneg ht₀pos ht.1
  have hWindow (t : ℝ) (ht : t ∈ I) : γ t ∈ Ioo (-(G/2)) (G/2) := by
    have h := abs_freeClassicalLocation_sub_le_two_sqrt_time hn₀ u i₀ ht₀pos (hPos t ht)
    rw [hInit,sub_zero,add_sub_cancel_left,abs_of_nonneg ht.1] at h
    have hS := Real.sqrt_le_sqrt (ht.2.trans hTime)
    have hLt : |γ t| < G/2 := by
      change |freeClassicalLocation u (t₀+t) i₀| < G/2
      linarith only [h,hS,hMargin,hG]
    exact abs_lt.mp hLt
  have hDensity (t : ℝ) (ht : t ∈ I) (E : ℝ) (hE : E ∈ Ioo (-(G/2)) (G/2)) :
      0 < freeDensity u (t₀+t) E := by
    have hLim := (Complex.continuous_im.tendsto _).comp
      (tendsto_freeStieltjes_native_complex_boundary hn₀ u (hPos t ht) E)
    let _ : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    have hLower : c ≤ (m t E).im := by
      apply ge_of_tendsto hLim
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ)),
        nhdsWithin_le_nhds (Iio_mem_nhds hH)] with η hη hηH
      exact (hStable t ht E (Ioo_subset_Icc_self hE) η ⟨hη,hηH.le⟩).1
    rw [← im_finiteFreeRealStieltjes_div_pi_eq_freeDensity hn₀ u (hPos t ht)]
    exact div_pos ((by unfold c; positivity : 0 < c).trans_le hLower) Real.pi_pos
  have hD (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt γ (-(m t (γ t)).re) I t := by
    let S := Icc t₀ (t₀+T)
    have hMap : MapsTo (fun t : ℝ => t₀+t) I S :=
      fun h hI => ⟨le_add_of_nonneg_right hI.1,add_le_add_right hI.2 _⟩
    have hBack (b : ℝ) (hb : b ∈ S) : b-t₀ ∈ I := ⟨sub_nonneg.mpr hb.1,by linarith only [hb.2]⟩
    have hNative := hasDerivWithinAt_freeClassicalLocation_time hn₀ u i₀ (hMap ht)
      (fun b hb => ht₀pos.trans_le hb.1)
      (fun b hb => by simpa only [γ,add_sub_cancel] using hWindow (b-t₀) (hBack b hb))
      (fun b hb E hE => by simpa only [add_sub_cancel] using hDensity (b-t₀) (hBack b hb) E hE)
    have hInner : HasDerivAt (fun t : ℝ => t₀+t) 1 t := (hasDerivAt_id t).const_add t₀
    have hComp := hNative.comp t hInner.hasDerivWithinAt hMap
    rw [mul_one] at hComp
    exact hComp
  have hC : ContinuousOn γ I := fun t ht => (hD t ht).continuousWithinAt
  have hMod (t : ℝ) (ht : t ∈ I) := nativeBoundaryTrace_spatial_and_height_modulus hn₀ u hDiag
    (hPos t ht) hH hb (fun e he η hη => (hStable t ht e he η hη).2)
  have hCoef (t : ℝ) (ht : t ∈ I) : (b⁻¹+1)/(t₀+t) ≤ (b⁻¹+1)/t₀ :=
    div_le_div_of_nonneg_left (by positivity) ht₀pos (le_add_of_nonneg_right ht.1)
  refine ⟨by simpa only [γ,add_zero] using hInit,hC,hWindow,?_,?_,?_⟩
  · intro t ht
    exact (hD t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · intro t ht E hE η hη
    exact ((hMod t ht).1 E hE η hη).trans (mul_le_mul_of_nonneg_right (hCoef t ht) hη.1.le)
  · intro t ht E hE E' hE'
    exact ((hMod t ht).2 E hE E' hE').trans (mul_le_mul_of_nonneg_right (hCoef t ht) (abs_nonneg _))

end LevyProbe
