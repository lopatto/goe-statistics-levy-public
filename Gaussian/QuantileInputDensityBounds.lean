module

public import Gaussian.InverseTransportDensityBounds

/-! Higher derivative bounds for the initial rank paths. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

theorem classicalSpectralLabel_mem_Ioo_of_rank_window
    {F : ℝ → ℝ} (hF : Continuous F) (hM : Monotone F) {L R e₀ e₁ N p x : ℝ}
    (hS : StrictMonoOn F (Ioo L R)) (he₀ : e₀ ∈ Ioo L R) (he₁ : e₁ ∈ Ioo L R)
    (hRank : (x+p)/N ∈ Ioo (F e₀) (F e₁)) :
    classicalSpectralLabel F N p x ∈ Ioo e₀ e₁ ∧
      F (classicalSpectralLabel F N p x) = (x+p)/N := by
  have hE : e₀ ≤ e₁ := le_of_not_gt fun h => (not_lt_of_ge (hM h.le)) (hRank.1.trans hRank.2)
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc hE hF.continuousOn ⟨hRank.1.le,hRank.2.le⟩
  have hInside : a ∈ Ioo L R := ⟨he₀.1.trans_le ha.1,ha.2.trans_lt he₁.2⟩
  have hQ : classicalSpectralLabel F N p x = a := by
    unfold classicalSpectralLabel
    rw [← ha',classicalSpectralLocation_cdf_of_strictMonoOn hM hS hInside]
  rw [hQ]
  have ha₀ : F e₀ < F a := by rw [ha']; exact hRank.1
  have ha₁ : F a < F e₁ := by rw [ha']; exact hRank.2
  exact ⟨⟨(hS.lt_iff_lt he₀ hInside).mp ha₀,
    (hS.lt_iff_lt hInside he₁).mp ha₁⟩,ha'⟩

/-- An input cumulative with controlled density derivatives gives the
exact label scales `N^(-1)`, `N^(-2) t₀^(-1)` and `N^(-3) t₀^(-2)`. -/
theorem classicalSpectralLabel_derivative_bounds_of_density
    {F ρ : ℝ → ℝ} (hF : Continuous F) (hM : Monotone F) {L R : ℝ}
    (hS : StrictMonoOn F (Ioo L R)) {N p t c C B₁ B₂ : ℝ}
    (hN : 0 < N) (ht : 0 < t) (hc : 0 < c)
    (hD : ∀ e ∈ Ioo L R, HasDerivAt F (ρ e) e)
    (hBounds : ∀ e ∈ Ioo L R, ρ e ∈ Icc c C ∧ DifferentiableAt ℝ ρ e ∧
      DifferentiableAt ℝ (deriv ρ) e ∧ |deriv ρ e| ≤ B₁/t ∧
      |deriv (deriv ρ) e| ≤ B₂/t^2)
    {J : Set ℝ} (hJ : IsOpen J)
    (hQ : ∀ x ∈ J, classicalSpectralLabel F N p x ∈ Ioo L R ∧
      F (classicalSpectralLabel F N p x) = (x+p)/N) :
    let q := classicalSpectralLabel F N p
    ∀ x ∈ J, DifferentiableAt ℝ q x ∧ DifferentiableAt ℝ (deriv q) x ∧
      DifferentiableAt ℝ (deriv (deriv q)) x ∧ deriv q x ∈ Icc (1/(N*C)) (1/(N*c)) ∧
      |deriv (deriv q) x| ≤ B₁/(N^2*c^3*t) ∧
      |deriv (deriv (deriv q)) x| ≤ (3*B₁^2+C*B₂)/(N^3*c^5*t^2) := by
  intro q x hx
  have hρ (y : ℝ) (hy : y ∈ J) : ρ (q y) ≠ 0 :=
    (hc.trans_le (hBounds (q y) (hQ y hy).1).1.1).ne'
  have hIn (y : ℝ) (hy : y ∈ J) :
      HasDerivAt q (inverseTransportDensity N⁻¹ ρ q y) y := by
    have h := hasDerivAt_classicalSpectralLocation_label hF hM hS (hQ y hy).1 (hρ y hy)
      (hD (q y) (hQ y hy).1) (hQ y hy).2
    have he : ((N*ρ (q y))⁻¹) = inverseTransportDensity N⁻¹ ρ q y := by
      unfold inverseTransportDensity
      ring
    exact he ▸ h
  have hρD (y : ℝ) (hy : y ∈ J) :
      HasDerivAt ρ (deriv ρ (q y)) (q y) :=
    (hBounds (q y) (hQ y hy).1).2.1.hasDerivAt
  have hh := hBounds (q x) (hQ x hx).1
  have h₂ := hasDerivAt_deriv_inverseTransport hJ hx (hρ x hx) hIn (hρD x hx)
  have h₃ := hasDerivAt_deriv_deriv_inverseTransport hJ hx hρ hIn hρD
    hh.2.2.1.hasDerivAt
  have hBound := inverseInputLabel_derivative_scales hN ht hc hh.1 hh.2.2.2.1 hh.2.2.2.2
  refine ⟨(hIn x hx).differentiableAt,h₂.differentiableAt,h₃.differentiableAt,?_,?_,?_⟩
  · rw [(hIn x hx).deriv]
    exact hBound.1
  · rw [h₂.deriv]
    exact hBound.2.1
  · rw [h₃.deriv]
    exact hBound.2.2

end LevyProbe
