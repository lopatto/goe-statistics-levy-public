module

public import Gaussian.DeformedShiftNativeMinorLaw
public import Gaussian.DeformedShiftNativeDerivativeBounds

/-! A horizontally admissible Cauchy circle gives the same Ward variance
through the middle strip under the original condition `t ≪ r^2`. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- Both signs of the physical spectrum use the same clipped circle. -/
theorem closedBall_clip_cavityRadius_subset_nativeRectangle
    {n : ℕ} {E₀ r δ H : ℝ} {z : ℂ}
    (hE : z.re ∈ Icc (E₀-r/4) (E₀+r/4))
    (hLo : 2*(n : ℝ)^(4*δ-1) ≤ |z.im|) (hHi : |z.im| ≤ H/2) :
    Metric.closedBall z (min (|z.im|/2) (r/4)) ⊆ deformedShiftNativeRectangle n E₀ r δ H := by
  intro v hv
  let R := min (|z.im|/2) (r/4)
  have hNorm : ‖v-z‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hv
  have hRe : |v.re-z.re| ≤ r/4 := by
    have h := (Complex.abs_re_le_norm (v-z)).trans (hNorm.trans (min_le_right _ _))
    rwa [Complex.sub_re] at h
  have hIm : |v.im-z.im| ≤ |z.im|/2 := by
    have h := (Complex.abs_im_le_norm (v-z)).trans (hNorm.trans (min_le_left _ _))
    rwa [Complex.sub_im] at h
  have hV : |v.im| ≤ |v.im-z.im|+|z.im| := by
    simpa only [sub_add_cancel] using abs_add_le (v.im-z.im) z.im
  have hVz := half_abs_im_le_of_mem_closedBall
    ((Metric.closedBall_subset_closedBall (min_le_left _ _)) hv)
  obtain ⟨hEL,hEH⟩ := hE
  have hRe' := abs_le.mp hRe
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [hEL,hRe'.1]
  · linarith only [hEH,hRe'.2]
  · linarith only [hLo,hVz]
  · linarith only [hV,hIm,hHi,abs_nonneg z.im]

/-- The apparent loss from the clipped radius is absorbed by the
horizontal width and the original variance-time scale. -/
theorem deformedShift_cavityRadius_square_le_ward
    {N a r K : ℝ} (hN : 0 < N) (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 < r)
    (hV : 4*K^2 ≤ N*a) (hH : 16*K^2 ≤ N*r^2) :
    let R := min (a/2) (r/4)
    (2*K/(N*a*R))^2 ≤ 4/(N*a^3) := by
  intro R
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hKR : K^2*a ≤ N*R^2 := by
    by_cases h : a/2 ≤ r/4
    · dsimp only [R]
      rw [min_eq_left h]
      have h := mul_le_mul_of_nonneg_right hV ha.le
      nlinarith only [h]
    · dsimp only [R]
      rw [min_eq_right (le_of_not_ge h)]
      have h := mul_le_mul_of_nonneg_left ha₁ (sq_nonneg K)
      nlinarith only [hH,h]
  have hInv : 0 < N^2*a^3*R^2 := by positivity
  calc
    _ = (4*(K^2*a))/(N^2*a^3*R^2) := by
      field_simp [hN.ne',ha.ne',hR.ne']
      ring
    _ ≤ (4*(N*R^2))/(N^2*a^3*R^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKR (by norm_num)) hInv.le
    _ = _ := by field_simp [hN.ne',ha.ne',hR.ne']

/-- The original conditions `t ≤ r^2/N^δ` and `t ≥ N^(2δ-1)`
height budget is sufficient for both radius regimes. -/
theorem deformedShift_cavityRadius_native_powers
    {N a t r power W : ℝ} (hN : 0 < N) (hW : 0 ≤ W) (hPower : 1 ≤ power)
    (hLarge : 16*(W+2)^2 ≤ power)
    (hV : power^4 ≤ N*a) (hTime : power^2 ≤ N*t) (hWindow : power*t ≤ r^2) :
    let K := W*power+2
    4*K^2 ≤ N*a ∧ 16*K^2 ≤ N*r^2 := by
  intro K
  have hK₀ : 0 ≤ K := by unfold K; positivity
  have hK : K ≤ (W+2)*power := by
    dsimp only [K]
    nlinarith only [hPower]
  have hK₂ := pow_le_pow_left₀ hK₀ hK 2
  rw [mul_pow] at hK₂
  have hPow : 0 ≤ power := zero_le_one.trans hPower
  have hK₁₆ : 16*K^2 ≤ power^3 := by
    have h := (mul_le_mul_of_nonneg_left hK₂ (by norm_num : (0:ℝ) ≤ 16)).trans
      (show 16*((W+2)^2*power^2) ≤ power^3 by
        calc
          _ = (16*(W+2)^2)*power^2 := by ring
          _ ≤ power*power^2 := mul_le_mul_of_nonneg_right hLarge (sq_nonneg _)
          _ = _ := by ring)
    exact h
  have hPowR : power^3 ≤ N*r^2 := by
    calc
      _ = power*power^2 := by ring
      _ ≤ power*(N*t) := mul_le_mul_of_nonneg_left hTime hPow
      _ = N*(power*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWindow hN.le
  exact ⟨(by nlinarith only [sq_nonneg K] : 4*K^2 ≤ 16*K^2).trans
      (hK₁₆.trans ((pow_le_pow_right₀ hPower (by decide : (3:ℕ) ≤ 4)).trans hV)),
    hK₁₆.trans hPowR⟩

end LevyProbe
