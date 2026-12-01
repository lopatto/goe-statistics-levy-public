module

public import Gaussian.DysonPaddedDilation
public import Gaussian.AffineLabelDerivativeBounds

/-! The compressed common label chart retains the exact original derivative scales. -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace LevyProbe

/-- Translation of the label and positive rescaling of energies preserve
the three derivative bounds locally on the translated open chart. -/
theorem scaledTranslatedLabel_derivative_bounds {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    {a k l L B₂ B₃ : ℝ} (ha : 0 < a)
    (hf : ∀ x ∈ J, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
      DifferentiableAt ℝ (deriv (deriv f)) x ∧ deriv f x ∈ Icc l L ∧
      |deriv (deriv f) x| ≤ B₂ ∧ |deriv (deriv (deriv f)) x| ≤ B₃) :
    let φ (u : ℝ) := a*f (u-k)
    ∀ u : ℝ, u-k ∈ J → DifferentiableAt ℝ φ u ∧ DifferentiableAt ℝ (deriv φ) u ∧
      DifferentiableAt ℝ (deriv (deriv φ)) u ∧ deriv φ u ∈ Icc (a*l) (a*L) ∧
      |deriv (deriv φ) u| ≤ a*B₂ ∧ |deriv (deriv (deriv φ)) u| ≤ a*B₃ := by
  intro φ u hu
  let τ (v : ℝ) := v-k
  let K := τ ⁻¹' J
  have hτ (v : ℝ) : HasDerivAt τ 1 v := (hasDerivAt_id v).sub_const k
  have hK : IsOpen K := hJ.preimage (continuous_iff_continuousAt.2 fun v => (hτ v).continuousAt)
  have h1 (v : ℝ) (hv : v ∈ K) : HasDerivAt φ (a*deriv f (τ v)) v := by
    have h := ((hf _ hv).1.hasDerivAt.comp v (hτ v)).const_mul a
    simpa only [mul_one,Function.comp_def] using h
  have h2 (v : ℝ) (hv : v ∈ K) : HasDerivAt (deriv φ) (a*deriv (deriv f) (τ v)) v := by
    have h : HasDerivAt (fun y => a*deriv f (τ y)) (a*deriv (deriv f) (τ v)) v := by
      have h' := ((hf _ hv).2.1.hasDerivAt.comp v (hτ v)).const_mul a
      simpa only [mul_one,Function.comp_def] using h'
    exact h.congr_of_eventuallyEq (Filter.mem_of_superset (hK.mem_nhds hv) fun y hy => (h1 y hy).deriv)
  have h3 : HasDerivAt (deriv (deriv φ)) (a*deriv (deriv (deriv f)) (τ u)) u := by
    have h : HasDerivAt (fun y => a*deriv (deriv f) (τ y)) (a*deriv (deriv (deriv f)) (τ u)) u := by
      have h' := ((hf _ hu).2.2.1.hasDerivAt.comp u (hτ u)).const_mul a
      simpa only [mul_one,Function.comp_def] using h'
    exact h.congr_of_eventuallyEq (Filter.mem_of_superset (hK.mem_nhds (show u ∈ K from hu))
      fun y hy => (h2 y hy).deriv)
  have hF := hf _ hu
  refine ⟨(h1 u hu).differentiableAt,(h2 u hu).differentiableAt,h3.differentiableAt,?_,?_,?_⟩
  · rw [(h1 u hu).deriv]
    exact ⟨mul_le_mul_of_nonneg_left hF.2.2.2.1.1 ha.le,
      mul_le_mul_of_nonneg_left hF.2.2.2.1.2 ha.le⟩
  · rw [(h2 u hu).deriv,abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hF.2.2.2.2.1 ha.le
  · rw [h3.deriv,abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hF.2.2.2.2.2 ha.le

/-- In the common padded chart the first three energy derivatives
are normalized by the enlarged count and the compressed smoothing time.
No small- or large-parameter loss is needed in these identities. -/
theorem dysonPaddedLabelProfile_derivative_bounds {n : ℕ} {f g : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) {α t₀ c C B₁ B₂ : ℝ} (hα : α ∈ Icc (0:ℝ) 1) (ht : 0 < t₀) :
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    let a := dysonPaddedEnergyScale n
    let regular (F : ℝ → ℝ) (m T : ℝ) (v : ℝ) :=
      DifferentiableAt ℝ F v ∧ DifferentiableAt ℝ (deriv F) v ∧
      DifferentiableAt ℝ (deriv (deriv F)) v ∧
      deriv F v ∈ Icc (c/m) (C/m) ∧
      |deriv (deriv F) v| ≤ B₁/(m^2*T) ∧
      |deriv (deriv (deriv F)) v| ≤ B₂/(m^3*T^2)
    (∀ v ∈ J, regular f N t₀ v) →
    (∀ v ∈ J, regular g N t₀ v) →
    let ψ (u : ℝ) := a*affineSpectralPosition f (fun v => g v-f v) α (u-(n:ℝ))
    ∀ u : ℝ, u-(n:ℝ) ∈ J → regular ψ M (a*t₀) u := by
  intro N M a regular hf hg ψ u hu
  have ha := dysonPaddedEnergyScale_pos n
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
  have hAffine := affineSpectralPosition_derivative_bounds hJ hα.1 hα.2 hf hg
  have hScaled := scaledTranslatedLabel_derivative_bounds
    (k:=(n:ℝ)) hJ ha hAffine u hu
  change DifferentiableAt ℝ ψ u ∧ DifferentiableAt ℝ (deriv ψ) u ∧
    DifferentiableAt ℝ (deriv (deriv ψ)) u ∧ deriv ψ u ∈ Icc (a*(c/N)) (a*(C/N)) ∧
    |deriv (deriv ψ) u| ≤ a*(B₁/(N^2*t₀)) ∧
    |deriv (deriv (deriv ψ)) u| ≤ a*(B₂/(N^3*t₀^2)) at hScaled
  rw [hA₁,hA₁,hA₂,hA₃] at hScaled
  exact hScaled

end LevyProbe
