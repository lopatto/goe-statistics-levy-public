module

public import Gaussian.DysonPaddedChartGeometry

/-! Local derivative and Lipschitz bounds of the native chart in padded coordinates. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- All three derivative bounds, the local Lipschitz constant, and exact
matched center density survive the simultaneous count and time compression. -/
theorem dysonPaddedChart_profile {n : ℕ} (center : Fin (n+1)) {lo hi : Fin (n+1)}
    {f : ℝ → ℝ} {E t₀ c C B₁ B₂ L ρ : ℝ} (ht₀ : 0 < t₀)
    (hMatch : HasDerivAt f ((((n+1:ℕ):ℝ)*ρ)⁻¹) (center:ℝ)) :
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    let a := dysonPaddedEnergyScale n
    let regular (F : ℝ → ℝ) (m t l : ℝ) :=
      DifferentiableAt ℝ F l ∧ DifferentiableAt ℝ (deriv F) l ∧
      DifferentiableAt ℝ (deriv (deriv F)) l ∧
      deriv F l ∈ Icc (c/m) (C/m) ∧
      |deriv (deriv F) l| ≤ B₁/(m^2*t) ∧
      |deriv (deriv (deriv F)) l| ≤ B₂/(m^3*t^2)
    let low := (dysonPaddedRank center lo:ℝ)
    let high := (dysonPaddedRank center hi:ℝ)
    let g (u : ℝ) := u-((n-center.val:ℕ):ℝ)
    let ψ (u : ℝ) := a*(f (g u)-E)
    (∀ l ∈ Ioo (lo:ℝ) (hi:ℝ), regular f N t₀ l) →
    (∀ u ∈ Icc (lo:ℝ) (hi:ℝ), ∀ v ∈ Icc (lo:ℝ) (hi:ℝ),
      |f u-f v| ≤ (L/N)*|u-v|) →
    (∀ l ∈ Ioo low high, regular ψ M (a*t₀) l) ∧
    (∀ u ∈ Icc low high, ∀ v ∈ Icc low high, |ψ u-ψ v| ≤ (L/M)*|u-v|) ∧
    deriv ψ (dysonPaddedRank center center:ℝ) = (M*ρ)⁻¹ := by
  intro N M a regular low high g ψ hRegular hLip
  let f₀ (v : ℝ) := f v-E
  have ha : 0 < a := dysonPaddedEnergyScale_pos n
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hA : a = N/M := rfl
  have hA₁ (B : ℝ) : a*(B/N) = B/M := by rw [hA]; field_simp
  have hA₂ (B : ℝ) : a*(B/(N^2*t₀)) = B/(M^2*(a*t₀)) := by
    rw [hA]
    field_simp
  have hA₃ (B : ℝ) : a*(B/(N^3*t₀^2)) = B/(M^3*(a*t₀)^2) := by
    rw [hA]
    field_simp
  have hLow : g low = lo := dysonPaddedRank_real_sub center lo
  have hHigh : g high = hi := dysonPaddedRank_real_sub center hi
  have hGO : MapsTo g (Ioo low high) (Ioo (lo:ℝ) (hi:ℝ)) := by
    intro v hv
    rw [← hLow,← hHigh]
    exact ⟨sub_lt_sub_right hv.1 _,sub_lt_sub_right hv.2 _⟩
  have hGC : MapsTo g (Icc low high) (Icc (lo:ℝ) (hi:ℝ)) := by
    intro v hv
    rw [← hLow,← hHigh]
    exact ⟨sub_le_sub_right hv.1 _,sub_le_sub_right hv.2 _⟩
  have hDr : deriv f₀ = deriv f := deriv_sub_const_fun E
  have hReg₀ (v : ℝ) (hv : v ∈ Ioo (lo:ℝ) (hi:ℝ)) : regular f₀ N t₀ v := by
    have h := hRegular v hv
    unfold regular at *
    rw [hDr]
    exact ⟨h.1.sub_const E,h.2⟩
  refine ⟨?_,?_,?_⟩
  · intro v hv
    have h := scaledTranslatedLabel_derivative_bounds isOpen_Ioo ha hReg₀ v (hGO hv)
    change DifferentiableAt ℝ ψ v ∧ DifferentiableAt ℝ (deriv ψ) v ∧
      DifferentiableAt ℝ (deriv (deriv ψ)) v ∧ deriv ψ v ∈ Icc (a*(c/N)) (a*(C/N)) ∧
      |deriv (deriv ψ) v| ≤ a*(B₁/(N^2*t₀)) ∧ |deriv (deriv (deriv ψ)) v| ≤ a*(B₂/(N^3*t₀^2)) at h
    rw [hA₁,hA₁,hA₂,hA₃] at h
    exact h
  · intro u hu v hv
    change |a*(f (g u)-E)-a*(f (g v)-E)| ≤ (L/M)*|u-v|
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos ha]
    have hG : g u-g v = u-v := by dsimp [g]; ring
    calc
      _ ≤ a*((L/N)*|g u-g v|) := mul_le_mul_of_nonneg_left (hLip _ (hGC hu) _ (hGC hv)) ha.le
      _ = _ := by rw [← mul_assoc,hA₁,hG]
  · let l := (dysonPaddedRank center center:ℝ)
    have hl : HasDerivAt g 1 l := (hasDerivAt_id' l).sub_const _
    have hArg : g l = center := dysonPaddedRank_real_sub center center
    have hMatch' : HasDerivAt f (N*ρ)⁻¹ (g l) := by rwa [hArg]
    have hD : HasDerivAt ψ (a*(N*ρ)⁻¹) l := by
      simpa only [mul_one,Function.comp_def] using (((hMatch'.comp l hl).sub_const E).const_mul a)
    rw [hD.deriv,hA]
    by_cases hρ : ρ = 0
    · simp [hρ]
    · field_simp

end LevyProbe
