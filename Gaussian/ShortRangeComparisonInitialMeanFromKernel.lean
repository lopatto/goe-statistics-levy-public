module

public import Gaussian.ShortRangeComparisonInitialScale
public import Gaussian.ShortRangeComparisonActualBlockMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The actual initial comparison of the selected normalized kernel and its smoothing. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped NNReal BigOperators

namespace LevyProbe

/-- The initial auxiliary-start mean for the actual shortened flow,
with the exact selected kernel and the original (s₁)-length window. -/
theorem shortRangeComparison_actual_initial_mean_le_of_kernel_peak
    {Ω : Type*} {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last)
    (position force : ℝ → Ω → Fin n → ℝ) (left right radius : ℕ) (hRadius : 0 < radius)
    (source : Fin n) (origin : ℝ) {mesh : ℝ} (hMesh : 0 < mesh)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (hNormalize : (n:ℝ)⁻¹ = (density:ℝ)*mesh)
    {s₀ s₁ R E K peak : ℝ} (h₀ : 0 < s₀) (h₀₁ : s₀ ≤ s₁) (hLast : 2*s₁ ≤ last)
    (hSize : 1 ≤ (n:ℝ)*s₀) (hRadiusSize : (n:ℝ)*s₁ ≤ (radius:ℝ))
    (hE : 0 ≤ E) (hK : 1 ≤ K) (hPeak : peak ≤ K)
    (ω : Ω) (core : Finset (Fin n))
    (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n 0 last)
    (hPosition : ∀ t : Icc (0:ℝ) last, position t.val ω = path ω t)
    (hOrder : ∀ s ∈ Icc s₁ (2*s₁), StrictMono (position s ω))
    (hRigid : ∀ s ∈ Icc s₁ (2*s₁), ∀ i ∈ core, ∀ j : Fin n, Nat.dist i.val j.val ≤ radius →
      |position s ω j-flatParticleGrid origin mesh j| ≤ Real.pi*(density:ℝ)*s₀)
    (hLeft : ∀ s ∈ Icc s₁ (2*s₁), ∀ i ∈ core, R < position s ω i-origin)
    (hRight : ∀ s ∈ Icc s₁ (2*s₁), ∀ i ∈ core, R < origin+(n:ℝ)*mesh-position s ω i) :
    let p (s : ℝ) := shortRangeKernelCauchyComparisonPaths path position force left right radius (n:ℝ)⁻¹ (n:ℝ)
      source origin mesh density cutoff s₀ s
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right radius (n:ℝ)⁻¹ (path ω))
    let u := 2*s₀*(density:ℝ)/(cutoff:ℝ)
    let γ := Real.pi*(density:ℝ)*s₀
    let rowError := mesh*(3*Real.exp (u*(Real.pi+1))/γ)+2*Real.exp ((2*s₀*(density:ℝ)-R)/(cutoff:ℝ))
    let tailMass := (2*(density:ℝ)*s₀*Real.exp u/mesh)*(2/(radius:ℝ))
    (∀ s ∈ Icc s₁ (2*s₁), ∀ i ∉ core, |(p s).diff s ω i| ≤ E) →
    (∀ i, U 0 s₁ i source ≤ peak/((n:ℝ)*s₁)) →
    rowError ≤ K/((n:ℝ)*s₀) → tailMass ≤ K*((n:ℝ)*s₀/(radius:ℝ)) → Real.exp u ≤ K →
    (∫ s in s₁..(2*s₁), (n:ℝ)⁻¹*(∑ i, ((p s).diff s ω i)^2))/(2*s₁-s₁) ≤
      (34*K^3/s₁)*((Real.sqrt ((n:ℝ)*s₀))⁻¹+s₀/s₁)+E^2 := by
  intro p U u γ rowError tailMass hExterior hU hRow hTail hExp
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt source.isLt)
  have hScale : 0 < (n:ℝ)⁻¹ := inv_pos.mpr hn
  have hNr : (n:ℝ)⁻¹*(n:ℝ)=1 := inv_mul_cancel₀ hn.ne'
  have hs₁ : 0 < s₁ := h₀.trans_le h₀₁
  have hWin : s₁ < 2*s₁ := by linarith only [hs₁]
  have h₁ : s₁ ∈ Icc (0:ℝ) last := ⟨hs₁.le,hWin.le.trans hLast⟩
  have hRaw := integral_shortRangeKernelCauchyComparisonPaths_initial_energy_mean_le
    path position force left right radius hRadius hScale hNr.le source origin hMesh hDensity hCutoff hNormalize
    h₀ hs₁.le hWin hLast hE ω core hDistinct hPosition hOrder hRigid hLeft hRight hExterior
  let norm := (n:ℝ)⁻¹*(∑ i, ((p s₁).weight s₁ ω i)^2)
  have hW : ∀ i, (p s₁).weight s₁ ω i ≤ K/s₁ := by
    intro i
    change shortRangeComparisonKernelWeight path left right radius (n:ℝ)⁻¹ (n:ℝ) source s₁ ω i ≤ _
    rw [shortRangeComparisonKernelWeight_eq_scaled_column path left right radius hScale.le (n:ℝ) source h₁ ω]
    change (n:ℝ)*U 0 s₁ i source ≤ _
    calc
      _ ≤ (n:ℝ)*(peak/((n:ℝ)*s₁)) := mul_le_mul_of_nonneg_left (hU i) hn.le
      _ = peak/s₁ := by field_simp [hn.ne',hs₁.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hPeak hs₁.le
  have hNorm : norm ≤ K/s₁ :=
    shortRangeComparisonKernelWeight_scaled_normSq_le path left right radius hScale.le hn.le hNr source h₁ ω hW
  have hNorm₀ : 0 ≤ norm := by unfold norm; positivity
  have hErr := shortRangeComparison_initial_mean_error_le hn h₀ h₀₁ hSize hRadiusSize hK
    (show 0 ≤ rowError by unfold rowError γ; positivity)
    (show 0 ≤ tailMass by unfold tailMass; positivity) (Real.exp_pos u).le hNorm₀
    hRow hTail hExp hNorm
  refine hRaw.trans ?_
  rw [show 2*s₁-s₁=s₁ by ring]
  exact add_le_add hErr le_rfl

end LevyProbe
