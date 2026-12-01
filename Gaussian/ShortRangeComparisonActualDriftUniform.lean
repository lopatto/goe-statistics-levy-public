module

public import Gaussian.ShortRangeComparisonActualDrift
public import Gaussian.ShortRangeComparisonActualNormProfiles
public import Gaussian.ShortRangeComparisonExteriorErrorScale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original drift estimate from uniform primitive path and heat-kernel inputs. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The actual shortened comparison drift has a constant uniform over
the allowed density interval and source labels. The core extra force
vanishes, and the exterior remainder uses only the prescribed
amplitude, the outer classical mesh, and the global force bound. -/
theorem abs_shortRangeKernelCauchyComparisonPaths_drift_add_energy_uniform_le
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) {left right large outerLeft outerRight : ℕ}
    {scale amplitude σ : ℝ} (hScale : 0 < scale) (hScale₁ : scale ≤ 1) (hAmp : 0 ≤ amplitude)
    (hNormalizeAmp : scale * amplitude = 1) (hσ : σ^2 = 2 * scale) (hCount : scale * (n : ℝ) ≤ 1)
    (source : Fin n) (origin : ℝ) {mesh outerMesh : ℝ} (hMesh : 0 < mesh) (hOuterMesh : 0 < outerMesh)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff) (hCutoff₁ : cutoff ≤ 1)
    {ρlo ρhi mass peak : ℝ} (hρlo : 0 < ρlo) (hDensityLo : ρlo ≤ (density : ℝ)) (hDensityHi : (density : ℝ) ≤ ρhi)
    (hMass : mesh * amplitude ≤ mass) (hPeak : 0 ≤ peak) (hNormalize : scale = (density : ℝ) * mesh)
    (hCutoffLower : (large : ℝ) * mesh ≤ (cutoff : ℝ))
    (hCutoffUpper : (cutoff : ℝ) ≤ (large : ℝ) * mesh + mesh)
    {s₀ s₁ t δ E J : ℝ} (h₀ : 0 < s₀) (h₀₁ : s₀ ≤ s₁)
    (hs₁ : s₁ ∈ Icc start last) (ht : t ∈ Icc s₁ last)
    (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hE₁ : E ≤ 1) (hJ : 0 ≤ J)
    (ω : Ω) (core : Finset (Fin n)) (extra reference : Fin n → ℝ)
    (hCore : ∀ i ∈ core, i.val ∈ Icc left right)
    (hBuffer : ∀ i ∈ core, large ≤ i.val ∧ i.val + large < n)
    (hMiddle : left ≤ right) (hOuterLeft : outerLeft + large ≤ left) (hOuterRight : right + large ≤ outerRight)
    (hOrder : StrictMono (position t ω))
    (hRigid : ∀ i ∈ core, ∀ j : Fin n, Nat.dist i.val j.val ≤ large →
      |position t ω j - flatParticleGrid origin mesh j| ≤ δ)
    (hOuterRigid : ∀ j : Fin n, j.val ∈ Icc outerLeft outerRight →
      |position t ω j - reference j| ≤ δ * (outerMesh / mesh))
    (hOuterSpacing : ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
      outerMesh * (Nat.dist i.val j.val : ℝ) ≤ |reference i - reference j|)
    (hParticle : ∀ i, r t ω i =
      scale * (∑ j ∈ shortRangeIndexNeighbors left right large i, (position t ω i - position t ω j)⁻¹) + extra i)
    (hForceCore : ∀ i ∈ core, extra i = 0) (hForceExterior : ∀ i ∉ core, |extra i| ≤ J)
    (hSmall : 16 * (δ + mesh) ≤ min 1 (density : ℝ) * (t - s₁ + s₀))
    (hClock : (density : ℝ) * (t - s₁ + s₀) ≤ (cutoff : ℝ)) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right large scale amplitude source origin mesh
      density cutoff s₀ s₁
    let rate := shortRangeIndexRate left right large scale (position t ω)
    let age := t - s₁ + s₀
    let smoothing := min 1 (density : ℝ) * age
    let height := (t + s₁)⁻¹
    let L := 2 * (Real.pi + 1)
    let base := Real.pi * ρlo
    let K (k : ℕ) := 4 * (3 * Real.exp L * ((k.factorial : ℝ) / base^k)) *
      max (2 * peak) (mass / (Real.pi * base))
    let J₀ := 18 * Real.exp L * mass
    let J₂ := 108 * Real.exp L * mass
    let B := 1 + 2 * peak + K 0 + K 1 + K 2 + 1 + ρhi * (J₀ + J₀ / base + J₂ / base^2)
    let C := 1 + B + 48 * ρhi * B + 8 * ρhi
    let gapInv := (outerMesh / 2)⁻¹
    let exteriorGen := 2 * (B / s₀) * gapInv^2 +
      2 * ρhi * (B * (s₀⁻¹ / (min 1 ρlo * s₀)^2))
    (∀ i, p.weight s₁ ω i ≤ peak / s₁) → (∀ i, p.weight t ω i ≤ peak / t) →
    (∀ i ∉ core, |p.diff t ω i| ≤ E ∧ |p.grad t ω i| ≤ E ∧ |p.hess t ω i| ≤ E) →
    (∀ i ∉ core, ∀ j, shortRangeIndexAdjacent left right large i j →
      ∀ v ∈ uIcc (position t ω i) (position t ω j), |p.profile.hess t ω v| ≤ E) →
    |p.drift scale σ t ω + scale * shortRangeDirichletEnergy rate (p.diff t ω)| ≤
      (1/5 : ℝ) * (scale * shortRangeDirichletEnergy rate (p.diff t ω)) +
      (29 * C^3) * Real.sqrt ((δ + mesh) / smoothing) * (height / smoothing) +
      E * (13 + 2 * exteriorGen + 2 * gapInv + 2 * J) := by
  intro p rate age smoothing height L base K J₀ J₂ B C gapInv exteriorGen hPeakStart hPeakNow hExterior hSegments
  have hρ : 0 < (density : ℝ) := hDensity
  have hρhi : 0 < ρhi := hρ.trans_le hDensityHi
  have h₁ : 0 < s₁ := h₀.trans_le h₀₁
  have hAge₀ : s₀ ≤ age := le_add_of_nonneg_left (sub_nonneg.mpr ht.1)
  have hAge : 0 < age := h₀.trans_le hAge₀
  have hFloor : 0 < min 1 ρlo * s₀ := mul_pos (lt_min zero_lt_one hρlo) h₀
  have hSmoothFloor : min 1 ρlo * s₀ ≤ smoothing :=
    mul_le_mul (min_le_min le_rfl hDensityLo) hAge₀ h₀.le (by positivity)
  have hρAge : smoothing ≤ Real.pi * (density : ℝ) * age := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hAge.le).trans ?_
    rw [mul_assoc Real.pi]
    exact le_mul_of_one_le_left (by positivity) (by linarith only [Real.pi_gt_three])
  have hGrid : mesh ≤ Real.pi * (density : ℝ) * age := by linarith only [hSmall,hρAge,hδ,hMesh]
  have hClock' : 2 * age * (density : ℝ) / (cutoff : ℝ) * (Real.pi + 1) ≤ L := by
    have hU := (div_le_iff₀ (show 0 < (cutoff : ℝ) from hCutoff)).mpr
      (show 2 * age * (density : ℝ) ≤ 2 * (cutoff : ℝ) by nlinarith only [hClock])
    exact mul_le_mul_of_nonneg_right hU (by positivity)
  have hNorm := shortRangeKernelCauchyComparisonPaths_uniform_norm_profiles path position r left right large
    hScale.le hAmp source origin hMesh.le hDensity hCutoff hρlo hDensityLo hDensityHi hNormalize h₀ h₁ hs₁ ht hPeak hMass
    (le_of_eq hNormalizeAmp) hClock' hGrid ω core
    (fun i hi => (hRigid i hi i (by simp)).trans (by linarith only [hSmall,hρAge,hδ,hMesh])) hPeakStart hPeakNow
  have hB : 1 ≤ B := hNorm.1
  have hB₀ := zero_le_one.trans hB
  have hC : 1 ≤ C := by unfold C; nlinarith only [hB₀,hρhi.le,mul_nonneg hρhi.le hB₀]
  have hCB : B ≤ C := by unfold C; nlinarith only [hρhi.le,mul_nonneg hρhi.le hB₀]
  have hRC := mul_le_mul_of_nonneg_right hDensityHi hB₀
  have h48 : 48 * (density : ℝ) * B ≤ C := by unfold C; nlinarith only [hRC,hB₀,hρhi.le]
  have h6 : 6 * (density : ℝ) * B ≤ C := by
    refine (show 6 * (density : ℝ) * B ≤ 48 * (density : ℝ) * B by nlinarith only [mul_nonneg hρ.le hB₀]).trans h48
  have h8 : 8 * (density : ℝ) ≤ C := by unfold C; nlinarith only [hDensityHi,hB₀,mul_nonneg hρhi.le hB₀]
  have h := abs_shortRangeKernelCauchyComparisonPaths_drift_add_energy_le path position r hScale hAmp hσ hCount source
    origin hMesh hOuterMesh hDensity hCutoff hNormalize hCutoffLower hCutoffUpper h₀ h₁ hs₁ ht.1 hδ hB₀
    hC hCB h48 h6 h8 hE (le_refl 0) hJ ω core extra reference hCore hBuffer hMiddle hOuterLeft hOuterRight
    hOrder hRigid hOuterRigid hOuterSpacing hParticle (fun i hi => by rw [hForceCore i hi,abs_zero]) hForceExterior
    hSmall hClock hNorm.2.1 hNorm.2.2.1 hNorm.2.2.2.1 (fun i _ => hNorm.2.2.2.2.1 i)
    hNorm.2.2.2.2.2.1 hNorm.2.2.2.2.2.2.1 hNorm.2.2.2.2.2.2.2 hExterior hSegments
  have hTime : 0 < t + s₁ := add_pos (h₁.trans_le ht.1) h₁
  have hHeight₀ : 0 ≤ height := inv_nonneg.mpr hTime.le
  have hHeight : height ≤ s₀⁻¹ := (inv_le_inv₀ hTime h₀).mpr (by linarith only [h₀₁,ht.1,h₁])
  have hG : 2 * (B * height) * gapInv^2 +
      2 * (density : ℝ) * (cutoff : ℝ) * (B * (height / smoothing^2)) ≤ exteriorGen := by
    have hPhase : (density : ℝ) * (cutoff : ℝ) ≤ ρhi :=
      (mul_le_mul_of_nonneg_left (show (cutoff : ℝ) ≤ 1 from hCutoff₁) hρ.le).trans_eq (mul_one _)
        |>.trans hDensityHi
    have hDiv : height / smoothing^2 ≤ s₀⁻¹ / (min 1 ρlo * s₀)^2 :=
      (div_le_div_of_nonneg_right hHeight (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (inv_nonneg.mpr h₀.le) (sq_pos_of_pos hFloor)
          (pow_le_pow_left₀ hFloor.le hSmoothFloor 2))
    unfold exteriorGen
    apply add_le_add
    · rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hHeight hB₀) (by norm_num)) (sq_nonneg _)
    · have q : 2 * (density : ℝ) * (cutoff : ℝ) ≤ 2 * ρhi := by nlinarith only [hPhase]
      exact mul_le_mul q (mul_le_mul_of_nonneg_left hDiv hB₀)
        (mul_nonneg hB₀ (div_nonneg hHeight₀ (sq_nonneg _))) (by positivity)
  let G := 2 * (B * height) * gapInv^2 + 2 * (density : ℝ) * (cutoff : ℝ) * (B * (height / smoothing^2))
  have hExt := shortRangeComparison_exterior_drift_error_le
    (gen := G) (gapInv := gapInv) hScale₁ hCount hE hE₁ (by unfold gapInv; positivity) hJ
  have hEnv : 13 + 2 * G + 2 * gapInv + 2 * J ≤ 13 + 2 * exteriorGen + 2 * gapInv + 2 * J := by
    change G ≤ exteriorGen at hG
    calc
      _ = (13 + 2 * gapInv + 2 * J) + 2 * G := by ring
      _ ≤ (13 + 2 * gapInv + 2 * J) + 2 * exteriorGen :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hG (by norm_num))
      _ = _ := by ring
  have hExt' := hExt.trans (mul_le_mul_of_nonneg_left hEnv hE)
  simp only [mul_zero,add_zero] at h
  exact (h.trans_eq (add_assoc _ _ _)).trans (add_le_add (le_refl _) hExt')

end LevyProbe
