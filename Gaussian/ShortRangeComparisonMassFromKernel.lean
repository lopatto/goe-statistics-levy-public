module

public import Gaussian.ShortRangeComparisonActualBlockMass
public import Gaussian.ShortRangeComparisonMassScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual selected source and observation tails supply the block mass. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal BigOperators

namespace LevyProbe

/-- The normalized block-mass bound uses the same selected kernel,
with its inverse-square estimates on the two original clocks. The
cutoff geometry keeps both thresholds inside the corresponding
discarded label margin. -/
theorem shortRangeComparison_actual_block_mass_le_of_kernel_profile
    {Ω : Type*} {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last)
    (position force : ℝ → Ω → Fin n → ℝ) (left right cutoffRadius : ℕ)
    (center source : Fin n) {radius initialRadius margin : ℕ}
    (hInitial : 0 < initialRadius) (hMargin : 0 < margin)
    (hBuffer : Nat.dist center.val source.val+initialRadius+margin ≤ radius)
    (origin : ℝ) {mesh rigidity : ℝ} (hMesh : 0 < mesh) (hRigid₀ : 0 ≤ rigidity)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ t t₁ : ℝ} (h₀ : 0 < s₀) (hs₁ : s₁ ∈ Icc (0:ℝ) last) (ht : t ∈ Icc s₁ last)
    (ω : Ω) (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n 0 last)
    (hPosition : ∀ q : Icc (0:ℝ) last, position q.val ω = path ω q)
    (hSmall : rigidity ≤ Real.pi*(density:ℝ)*(t-s₁+s₀))
    (hRigid : ∀ i ∈ shortRangeIndexBlock center radius,
      |position t ω i-flatParticleGrid origin mesh i| ≤ rigidity)
    {R : ℝ} (hEndpoint : ∀ j ∈ shortRangeIndexBlock source initialRadius,
      R < flatParticleGrid origin mesh j-origin ∧
      R < origin+(n:ℝ)*mesh-flatParticleGrid origin mesh j)
    {earlyTail lateTail earlyThreshold lateThreshold ell growth K : ℝ}
    (hEarlyTail₀ : 0 ≤ earlyTail) (hLateTail₀ : 0 ≤ lateTail)
    (hEarlyThreshold : earlyThreshold*((n:ℝ)*s₁) ≤ (initialRadius:ℝ))
    (hLateThreshold : lateThreshold*((n:ℝ)*t) ≤ (margin:ℝ))
    (hX : 1 ≤ (n:ℝ)*t₁) (hEll : 0 < ell) (hGrowth : 1 ≤ growth) (hK : 1 ≤ K)
    (hEarlySize : earlyTail*((n:ℝ)*s₁) ≤ K*growth*((n:ℝ)*t₁))
    (hLateSize : lateTail*((n:ℝ)*t) ≤ K*growth*((n:ℝ)*t₁))
    (hEllInitial : ell ≤ K*(initialRadius:ℝ)) (hEllMargin : ell ≤ K*(margin:ℝ)) :
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right cutoffRadius (n:ℝ)⁻¹ (path ω))
    let p := shortRangeKernelCauchyComparisonPaths path position force left right cutoffRadius (n:ℝ)⁻¹ (n:ℝ)
      source origin mesh density cutoff s₀ s₁
    let age := t-s₁+s₀
    let γ := Real.pi*(density:ℝ)*age
    let u := 2*age*(density:ℝ)/(cutoff:ℝ)
    let block := shortRangeIndexBlock center radius
    let x := (n:ℝ)*t₁
    let Ctail := 2*K^2+4*K^3+2*K^2*(1+3*K*(1+K))
    let Cnear := 9*K^2*(1+K)+3*K^2+2*K
    (∀ i, earlyThreshold*((n:ℝ)*s₁) < (Nat.dist i.val source.val:ℝ) →
      U 0 s₁ i source ≤ earlyTail*((n:ℝ)*s₁)/(Nat.dist i.val source.val:ℝ)^2) →
    (∀ i, lateThreshold*((n:ℝ)*t) < (Nat.dist i.val source.val:ℝ) →
      U 0 t i source ≤ lateTail*((n:ℝ)*t)/(Nat.dist i.val source.val:ℝ)^2) →
    rigidity/γ ≤ K*growth/x → mesh/γ ≤ K/x → ((density:ℝ)*age)/mesh ≤ K*x →
    Real.exp u ≤ K → Real.exp (u*(Real.pi+1)) ≤ K →
    Real.exp ((2*age*(density:ℝ)-R)/(cutoff:ℝ)) ≤ K/x →
    |(n:ℝ)⁻¹*((∑ i ∈ block, p.weight t ω i)-(∑ i ∈ block, p.value t ω i))| ≤
      ((Ctail+Cnear)*growth)*(x/ell+x⁻¹) := by
  intro U p age γ u block x Ctail Cnear hEarly hLate hRG hMG hAge hU hPi hExp
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt source.isLt)
  have hPos : 0 < age := by unfold age; exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.1) h₀
  have hTail₁ : 0 ≤ earlyTail*((n:ℝ)*s₁) := mul_nonneg hEarlyTail₀ (mul_nonneg hn.le hs₁.1)
  have hTail₂ : 0 ≤ lateTail*((n:ℝ)*t) := mul_nonneg hLateTail₀ (mul_nonneg hn.le (hs₁.1.trans ht.1))
  have hRaw := shortRangeKernelCauchyComparisonPaths_abs_block_mass_le path position force
    left right cutoffRadius (inv_nonneg.mpr hn.le) hn rfl center source hInitial hMargin hBuffer
    origin hMesh hRigid₀ hDensity hCutoff h₀ hs₁ ht ω hDistinct hPosition hSmall hRigid hEndpoint hTail₁ hTail₂
    (fun i hi => by
      have hd : (initialRadius:ℝ) < (Nat.dist i.val source.val:ℝ) := by
        rw [Nat.dist_comm]; exact_mod_cast hi
      simpa only [div_eq_mul_inv,Nat.dist_comm] using hEarly i (hEarlyThreshold.trans_lt hd))
    (fun i hi => by
      have hd : (margin:ℝ) < (Nat.dist i.val source.val:ℝ) := by
        rw [Nat.dist_comm]; exact_mod_cast hi
      simpa only [div_eq_mul_inv,Nat.dist_comm] using hLate i (hLateThreshold.trans_lt hd))
  have hScale := shortRangeComparison_block_mass_from_scale hX hEll hGrowth hK
    (Nat.cast_pos.mpr hInitial) (Nat.cast_pos.mpr hMargin)
    (show 0 < γ by unfold γ; positivity) hMesh hRigid₀ (show 0 ≤ (density:ℝ)*age by positivity) hTail₁ hTail₂
    (Real.exp_pos u).le (Real.exp_pos (u*(Real.pi+1))).le hEarlySize hLateSize hEllInitial hEllMargin
    hRG hMG hAge hU hPi hExp
  refine hRaw.trans ?_
  dsimp only [age,γ,u,x,Ctail,Cnear] at hScale ⊢
  simpa only [mul_assoc] using hScale

end LevyProbe
