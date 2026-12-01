module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact

/-! A common microscopic trace compares the two central quantile velocities. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The two physical center rates differ by the two local-law errors,
the two height-removal errors, and the spatial displacement of the center. -/
theorem abs_centerRate_sub_le_of_common_trace
    {u uη v₀ vη v₁ empirical : ℂ} {e₀ e₁ K B η : ℝ}
    (hU : ‖u-uη‖ ≤ K*η) (hV : ‖vη-v₀‖ ≤ K*η)
    (hTraceU : ‖empirical-uη‖ ≤ B/η) (hTraceV : ‖empirical-vη‖ ≤ B/η)
    (hSpatial : ‖v₀-v₁‖ ≤ K*|e₀-e₁|) :
    |(-u.re)-(-v₁.re)| ≤ K*|e₀-e₁|+2*(B/η+K*η) := by
  have hTU : ‖uη-empirical‖ ≤ B/η := by rwa [norm_sub_rev]
  have hEq : u-v₁ = ((u-uη)+(uη-empirical))+((empirical-vη)+(vη-v₀))+(v₀-v₁) := by ring
  have hNorm : ‖u-v₁‖ ≤ K*|e₀-e₁|+2*(B/η+K*η) := by
    rw [hEq]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hU hTU)) ((norm_add_le _ _).trans (add_le_add hTraceV hV)))) hSpatial)).trans_eq ?_
    ring
  have hRe := (Complex.abs_re_le_norm (u-v₁)).trans hNorm
  rw [Complex.sub_re] at hRe
  simpa only [neg_sub_neg,abs_sub_comm v₁.re u.re] using hRe

/-- A continuous center difference whose derivative is controlled by its
own displacement and a uniform error obeys the exact short-time bound.
Only positive interior times require a derivative. -/
theorem abs_centerDifference_le_of_short_time
    {T K B A : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hSmall : K*T ≤ 1/2) {f df : ℝ → ℝ} (hC : ContinuousOn f (Icc (0 : ℝ) T))
    (hInit : |f 0| ≤ A)
    (hD : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt f (df t) t)
    (hBound : ∀ t ∈ Ioo (0 : ℝ) T, |df t| ≤ K*|f t|+B) :
    ∀ t ∈ Icc (0 : ℝ) T, |f t| ≤ 2*(A+T*B) := by
  have hZero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  obtain ⟨v,hv,hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hZero⟩ hC.abs
  have hUniform (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : |f t| ≤ A+T*(K*|f v|+B) := by
    rcases eq_or_lt_of_le ht.1 with hEq | hPos
    · rw [← hEq]
      exact hInit.trans (le_add_of_nonneg_right (by positivity))
    have hSubset : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
    have hDer (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) t) : HasDerivAt f (df x) x :=
      hD x ⟨hx.1,hx.2.trans_le ht.2⟩
    obtain ⟨c,hc,hMVT⟩ := exists_hasDerivAt_eq_slope f df hPos (hC.mono hSubset) hDer
    rw [sub_zero] at hMVT
    have hBnd := (hBound c ⟨hc.1,hc.2.trans_le ht.2⟩).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hMax (hSubset (Ioo_subset_Icc_self hc))) hK) le_rfl)
    rw [hMVT,abs_div,abs_of_pos hPos,div_le_iff₀ hPos] at hBnd
    have hTri := abs_sub_le (f t) (f 0) 0
    simp only [sub_zero] at hTri
    exact (hTri.trans (add_le_add (hBnd.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))) hInit)).trans_eq
      (by ring)
  have hV := hUniform v hv
  have hRecur : |f v| ≤ A+T*B+(K*T)*|f v| := hV.trans_eq (by ring)
  have hHalf := mul_le_mul_of_nonneg_right hSmall (abs_nonneg (f v))
  intro t ht
  exact (hMax ht).trans (by linarith only [hRecur,hHalf])

/-- Combining the center speed comparison with a short variance window gives
the endpoint drift estimate without assuming differentiability at time zero. -/
theorem abs_centerPath_sub_le_of_common_trace
    {T K B η : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : 0 ≤ B) (hη : 0 < η)
    (hSmall : K*T ≤ 1/2) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) T)) (hg : ContinuousOn g (Icc (0 : ℝ) T)) (hInit : f 0 = g 0)
    (u uη v₀ vη v₁ empirical : ℝ → ℂ)
    (hDer : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt f (-(u t).re) t ∧ HasDerivAt g (-(v₁ t).re) t)
    (hLocal : ∀ t ∈ Ioo (0 : ℝ) T,
      ‖u t-uη t‖ ≤ K*η ∧ ‖vη t-v₀ t‖ ≤ K*η ∧
      ‖empirical t-uη t‖ ≤ B/η ∧ ‖empirical t-vη t‖ ≤ B/η ∧
      ‖v₀ t-v₁ t‖ ≤ K*|f t-g t|) :
    ∀ t ∈ Icc (0 : ℝ) T, |f t-g t| ≤ 4*T*(B/η+K*η) := by
  have h := abs_centerDifference_le_of_short_time hT hK (by positivity : 0 ≤ 2*(B/η+K*η))
    (A := 0) le_rfl hSmall (hf.sub hg) (by simp [hInit])
    (df := fun t => -(u t).re-(-(v₁ t).re))
    (fun t ht => (hDer t ht).1.sub (hDer t ht).2) (fun t ht => by
      obtain ⟨hU,hV,hTU,hTV,hSp⟩ := hLocal t ht
      exact abs_centerRate_sub_le_of_common_trace hU hV hTU hTV hSp)
  intro t ht
  exact (h t ht).trans_eq (by ring)

end LevyProbe
