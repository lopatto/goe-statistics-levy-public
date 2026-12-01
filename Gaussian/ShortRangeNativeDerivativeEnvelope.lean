module

public import Gaussian.SecondDerivativeTaylorBound
public import Gaussian.LSYMixedInterpolationChartData

/-! The polynomial exterior response and the matched initial displacement. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The actual omitted-pair floor and the observed center derivative give
a deterministic polynomial force envelope with one extra inverse gap squared. -/
theorem shortRange_native_derivativeEnvelope_le
    {N Cgap k A rough M D₀ K : ℝ} (hN : 1 ≤ N) (hCgap : 0 < Cgap) (hk : 1 ≤ k)
    (hD₀ : 0 ≤ D₀) (hK : 0 ≤ K) (hRough : rough ≤ D₀*N^A)
    (hM : M ≤ K*N^(A+1)) :
    let δ := (1/(N*Cgap))*k/2
    (2*N⁻¹*N*(δ*δ)⁻¹)*rough+M ≤ (8*Cgap^2*D₀+K)*N^(A+2) := by
  intro δ
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hD : 0 < N*Cgap := mul_pos hNp hCgap
  have hTwo : 0 < 2*N*Cgap := by positivity
  have hLower : (2*N*Cgap)⁻¹ ≤ δ := by
    unfold δ
    calc
      _ = (1/(N*Cgap))*1/2 := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) (by norm_num)
  have hInv : δ⁻¹ ≤ 2*N*Cgap := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hTwo) hLower
  have hδ : 0 < δ := (inv_pos.mpr hTwo).trans_le hLower
  have hSq : (δ*δ)⁻¹ ≤ (2*N*Cgap)^2 := by
    rw [← pow_two,← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hInv 2
  have hTot : (2*N⁻¹*N*(δ*δ)⁻¹)*rough ≤ 8*Cgap^2*D₀*N^(A+2) := calc
    _ ≤ (2*N⁻¹*N*(δ*δ)⁻¹)*(D₀*N^A) := mul_le_mul_of_nonneg_left hRough (by positivity)
    _ = 2*(δ*δ)⁻¹*(D₀*N^A) := by field_simp <;> ring
    _ ≤ 2*(2*N*Cgap)^2*(D₀*N^A) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by norm_num)) (by positivity)
    _ = _ := by rw [Real.rpow_add hNp,Real.rpow_two]; ring
  calc
    _ ≤ 8*Cgap^2*D₀*N^(A+2)+K*N^(A+1) := add_le_add hTot hM
    _ ≤ 8*Cgap^2*D₀*N^(A+2)+K*N^(A+2) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) hK)
    _ = _ := by ring

/-- The two actual initial charts have the same center and slope. With the
source second derivative bound their difference is quadratic in rank. -/
theorem abs_lsyMatchedChart_endpoints_sub_le {n : ℕ} {lo hi i₀ : Fin n}
    {ψ : ℝ → ℝ → ℝ} {t₀ l L B₁ B₂ ρ₀ : ℝ}
    (hChart : LSYMixedInterpolationChartData lo hi i₀ ψ t₀ l L B₁ B₂ ρ₀)
    (ht₀ : 0 < t₀) (hB₁ : 0 ≤ B₁)
    (hCenter : (i₀:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ)) {x : ℝ}
    (hx : x ∈ Ioo (lo:ℝ) (hi:ℝ)) :
    |ψ 1 x-ψ 0 x| ≤ (2*B₁/((n:ℝ)^2*t₀))*|x-(i₀:ℝ)|^2 := by
  let E := (i₀:ℝ)
  let C := B₁/((n:ℝ)^2*t₀)
  let s := ((n:ℝ)*ρ₀)⁻¹
  have hE : E ∈ Icc (min E x) (max E x) := ⟨min_le_left _ _,le_max_left _ _⟩
  have hx' : x ∈ Icc (min E x) (max E x) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hWithin (y : ℝ) (hy : y ∈ Icc (min E x) (max E x)) : y ∈ Ioo (lo:ℝ) (hi:ℝ) :=
    ⟨(lt_min hCenter.1 hx.1).trans_le hy.1,hy.2.trans_lt (max_lt hCenter.2 hx.2)⟩
  have hOne (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : |ψ a x-s*(x-E)| ≤ C*|x-E|^2 := by
    have hD (y : ℝ) (hy : y ∈ Icc (min E x) (max E x)) :=
      (hChart.chart a ha).2.2 y (hWithin y hy)
    have hTaylor := abs_sub_linear_le_mul_sq_of_second_derivative hE hx'
      (show 0 ≤ C by unfold C; positivity) (fun y hy => (hD y hy).1.hasDerivAt)
      (fun y hy => (hD y hy).2.1.hasDerivAt) (fun y hy => (hD y hy).2.2.2.2.1)
    have hZero : ψ a E = 0 := (hChart.center a ha).1
    have hSlope : deriv (ψ a) E = s := (hChart.center a ha).2.deriv
    simpa only [hZero,sub_zero,hSlope] using hTaylor
  have h0 := hOne 0 ⟨le_rfl,zero_le_one⟩
  have h1 := hOne 1 ⟨zero_le_one,le_rfl⟩
  have hTri := abs_sub_le (ψ 1 x) (s*(x-E)) (ψ 0 x)
  rw [abs_sub_comm (s*(x-E))] at hTri
  exact (hTri.trans (add_le_add h1 h0)).trans_eq (by unfold C E; ring)

end LevyProbe
