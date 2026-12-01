module

public import Gaussian.ShortRangeComparisonInitialMeanFromKernel
public import Gaussian.ShortRangeComparisonMassClockBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual native-clock initial mean with a uniform coefficient. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped NNReal BigOperators

namespace LevyProbe

universe u

/-- The original initial energy mean follows from the actual selected
kernel's initial peak, microscopic flat rigidity, and the negligible
exterior profile. The coefficient is uniform in the start label and
the bounded positive density chart. -/
theorem exists_shortRangeComparison_actual_native_initial_mean
    {ρlo ρhi peakConstant : ℝ} (hρlo : 0 < ρlo) (hPeakC : 0 ≤ peakConstant) :
    ∃ Kmean > 0, ∀ {Ω : Type u} {n : ℕ} {last : ℝ}
      (path : Ω → ShortRangeParticlePath n 0 last) (position particle : ℝ → Ω → Fin n → ℝ)
      (left right radius : ℕ) (_hRadius : 0 < radius) (source : Fin n) (origin : ℝ)
      {mesh : ℝ} {density cutoff : ℝ≥0} (_hDensity : 0 < density) (_hCutoff : 0 < cutoff)
      (_hLo : ρlo ≤ (density:ℝ)) (_hHi : (density:ℝ) ≤ ρhi)
      (_hMesh : mesh = ((n:ℝ)*(density:ℝ))⁻¹)
      {s₀ s₁ R E growth : ℝ} (_h₀ : 0 < s₀) (_h₀₁ : s₀ ≤ s₁)
      (_h₀U : s₀ ≤ 1) (_hLast : 2*s₁ ≤ last) (_hSize : 1 ≤ (n:ℝ)*s₀)
      (_hRadiusSize : (n:ℝ)*s₁ ≤ (radius:ℝ)) (_hE : 0 ≤ E) (_hGrowth : 1 ≤ growth)
      (_hClock : (density:ℝ)*s₀ ≤ (cutoff:ℝ))
      (_hTailExp : Real.exp ((2*s₀*(density:ℝ)-R)/(cutoff:ℝ)) ≤ (n:ℝ)⁻¹)
      (ω : Ω) (core : Finset (Fin n))
      (_hDistinct : path ω ∈ shortRangeDistinctParticlePaths n 0 last)
      (_hPosition : ∀ t : Icc (0:ℝ) last, position t.val ω = path ω t)
      (_hOrder : ∀ s ∈ Icc s₁ (2*s₁), StrictMono (position s ω))
      (_hRigid : ∀ s ∈ Icc s₁ (2*s₁), ∀ i ∈ core, ∀ j : Fin n, Nat.dist i.val j.val ≤ radius →
        |position s ω j-flatParticleGrid origin mesh j| ≤ Real.pi*(density:ℝ)*s₀)
      (_hLeft : ∀ s ∈ Icc s₁ (2*s₁), ∀ i ∈ core, R < position s ω i-origin)
      (_hRight : ∀ s ∈ Icc s₁ (2*s₁), ∀ i ∈ core, R < origin+(n:ℝ)*mesh-position s ω i),
      let p (s : ℝ) := shortRangeKernelCauchyComparisonPaths path position particle left right radius (n:ℝ)⁻¹ (n:ℝ)
        source origin mesh density cutoff s₀ s
      let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right radius (n:ℝ)⁻¹ (path ω))
      (∀ s ∈ Icc s₁ (2*s₁), ∀ i ∉ core, |(p s).diff s ω i| ≤ E) →
      (∀ i, U 0 s₁ i source ≤ peakConstant*growth^2/((n:ℝ)*s₁)) →
      (∫ s in s₁..(2*s₁), (n:ℝ)⁻¹*(∑ i, ((p s).diff s ω i)^2))/(2*s₁-s₁) ≤
        (Kmean*growth^6/s₁)*((Real.sqrt ((n:ℝ)*s₀))⁻¹+s₀/s₁)+E^2 := by
  let Cmesh := 4/(Real.pi*ρlo^2)
  let Cage := 2*ρhi^2
  let Exp := Real.exp (2*(Real.pi+1))
  let K₀ := 1+peakConstant+(3*Exp*Cmesh+2)+4*Cage*Real.exp 2+Real.exp 2
  have hCmesh₀ : 0 ≤ Cmesh := by unfold Cmesh; positivity
  have hCage₀ : 0 ≤ Cage := by unfold Cage; positivity
  have hExp₀ : 0 ≤ Exp := Real.exp_nonneg _
  have hProd₁ : 0 ≤ 3*Exp*Cmesh := by positivity
  have hProd₂ : 0 ≤ 4*Cage*Real.exp 2 := by positivity
  have hK₀ : 1 ≤ K₀ := by unfold K₀; linarith only [hPeakC,hProd₁,hProd₂,Real.exp_pos 2]
  have hKpos := zero_lt_one.trans_le hK₀
  refine ⟨34*K₀^3,by positivity,?_⟩
  intro Ω n last path position particle left right radius hRadius source origin mesh density cutoff hDensity
    hCutoff hLo hHi hMesh s₀ s₁ R E growth h₀ h₀₁ h₀U hLast hSize hRadiusSize hE hGrowth hClock hTailExp
    ω core hDistinct hPosition hOrder hRigid hLeft hRight p U hExterior hPeak
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt source.isLt)
  have hρ : 0 < (density:ℝ) := hDensity
  have hMesh₀ : 0 < mesh := by rw [hMesh]; positivity
  have hNorm : (n:ℝ)⁻¹ = (density:ℝ)*mesh := by
    rw [hMesh,mul_inv,mul_left_comm,mul_inv_cancel₀ hρ.ne',mul_one]
  have hG : 1 ≤ growth^2 := one_le_pow₀ hGrowth
  let K := K₀*growth^2
  have hK : 1 ≤ K := hK₀.trans (le_mul_of_one_le_right hKpos.le hG)
  have hLK : K₀ ≤ K := le_mul_of_one_le_right hKpos.le hG
  have hKP : peakConstant ≤ K₀ := by unfold K₀; linarith only [hProd₁,hProd₂,Real.exp_pos 2]
  have hPeakK : peakConstant*growth^2 ≤ K := mul_le_mul_of_nonneg_right hKP (by positivity)
  let u := 2*s₀*(density:ℝ)/(cutoff:ℝ)
  let γ := Real.pi*(density:ℝ)*s₀
  let X := (n:ℝ)*s₀
  have hX : 0 < X := mul_pos hn h₀
  have hRadius₀ : 0 < (radius:ℝ) := Nat.cast_pos.mpr hRadius
  have hBounds := shortRangeComparison_mass_clock_bounds (rigidity := 0) (rigidConstant := 0)
    (growth := 1) hn h₀ (by linarith only [h₀] : s₀/4 ≤ s₀) (by linarith only [h₀] : s₀ ≤ 2*s₀)
    hρlo hLo hHi (show 0 < (cutoff:ℝ) from hCutoff) hClock le_rfl hMesh (by simp)
  have hTailBound : Real.exp ((2*s₀*(density:ℝ)-R)/(cutoff:ℝ)) ≤ 1/X := by
    refine hTailExp.trans ?_
    rw [one_div]
    exact (inv_le_inv₀ hn hX).mpr (mul_le_of_le_one_right hn.le h₀U)
  have hRow : mesh*(3*Real.exp (u*(Real.pi+1))/γ)+2*Real.exp ((2*s₀*(density:ℝ)-R)/(cutoff:ℝ)) ≤ K/X := by
    have hE' : Real.exp (u*(Real.pi+1)) ≤ Exp := hBounds.2.2.2.2.2
    have hR : mesh/γ ≤ Cmesh/X := hBounds.2.1
    have hQ : 3*Exp*Cmesh+2 ≤ K₀ := by unfold K₀; linarith only [hPeakC,hProd₂,Real.exp_pos 2]
    calc
      _ = (3*Real.exp (u*(Real.pi+1)))*(mesh/γ)+2*Real.exp ((2*s₀*(density:ℝ)-R)/(cutoff:ℝ)) := by ring
      _ ≤ (3*Exp)*(Cmesh/X)+2*(1/X) := add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hE' (by norm_num)) hR (by unfold γ; positivity) (by positivity))
        (mul_le_mul_of_nonneg_left hTailBound (by norm_num))
      _ = (3*Exp*Cmesh+2)/X := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hQ.trans hLK) hX.le
  have hTail : (2*(density:ℝ)*s₀*Real.exp u/mesh)*(2/(radius:ℝ)) ≤ K*(X/(radius:ℝ)) := by
    have hAge : ((density:ℝ)*s₀)/mesh ≤ Cage*X := hBounds.2.2.2.1
    have hE' : Real.exp u ≤ Real.exp 2 := hBounds.2.2.2.2.1
    have hQ : 4*Cage*Real.exp 2 ≤ K₀ := by unfold K₀; linarith only [hPeakC,hProd₁,Real.exp_pos 2]
    calc
      _ = (4*Real.exp u*(((density:ℝ)*s₀)/mesh))/(radius:ℝ) := by ring
      _ ≤ (4*Real.exp 2*(Cage*X))/(radius:ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hE' (by norm_num)) hAge (by positivity) (by positivity))
          hRadius₀.le
      _ = (4*Cage*Real.exp 2)*(X/(radius:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hQ.trans hLK) (by positivity)
  have hEL : Real.exp u ≤ K := hBounds.2.2.2.2.1.trans
    ((show Real.exp 2 ≤ K₀ by unfold K₀; linarith only [hPeakC,hProd₁,hProd₂]).trans hLK)
  have hRaw := shortRangeComparison_actual_initial_mean_le_of_kernel_peak path position particle left right radius
    hRadius source origin hMesh₀ hDensity hCutoff hNorm h₀ h₀₁ hLast hSize hRadiusSize hE hK hPeakK
    ω core hDistinct hPosition hOrder hRigid hLeft hRight hExterior hPeak hRow hTail hEL
  refine hRaw.trans_eq ?_
  unfold K
  ring

end LevyProbe
