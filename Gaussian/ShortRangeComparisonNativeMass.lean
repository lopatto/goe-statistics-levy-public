module

public import Gaussian.ShortRangeComparisonMassFromKernel
public import Gaussian.ShortRangeComparisonMassClockBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual physical block-mass estimate on the native long averaging interval. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set
open scoped NNReal BigOperators

namespace LevyProbe

universe u

/-- On the original half-cutoff block, the actual early and late
kernel tails give the normalized mass error with a fixed uniform
constant. The other inputs are the physical mesh, its age, and the
rigid sample locations. -/
theorem exists_shortRangeComparison_actual_native_mass_bound
    {ρlo ρhi rigidConstant tailConstant : ℝ}
    (hρlo : 0 < ρlo) (hRigidC : 0 ≤ rigidConstant) (hTailC : 0 ≤ tailConstant) :
    ∃ Kmass > 0, ∀ {Ω : Type u} {n : ℕ} {last : ℝ}
      (path : Ω → ShortRangeParticlePath n 0 last) (position r : ℝ → Ω → Fin n → ℝ)
      (left right ell : ℕ) (_hEll : 16 ≤ ell) (center source : Fin n)
      (_hNear : Nat.dist center.val source.val ≤ ell/5)
      (origin : ℝ) {mesh rigidity growth : ℝ} (_hRigid : 0 ≤ rigidity) (_hG : 1 ≤ growth)
      (_hRigidSize : rigidity ≤ rigidConstant*growth/(n:ℝ))
      {density cutoff : ℝ≥0} (_hDensity : 0 < density) (_hCutoff : 0 < cutoff)
      (_hLo : ρlo ≤ (density:ℝ)) (_hHi : (density:ℝ) ≤ ρhi)
      (_hMesh : mesh = ((n:ℝ)*(density:ℝ))⁻¹)
      {s₀ s₁ t t₁ R earlyThreshold lateThreshold : ℝ}
      (_h₀ : 0 < s₀) (_hs₁ : s₁ ∈ Icc (0:ℝ) last) (_ht : t ∈ Icc s₁ last)
      (_hTime : 0 < t₁) (_hTime₁ : t₁ ≤ 1) (_hClockSize : 1 ≤ (n:ℝ)*t₁)
      (_hAgeLower : t₁/4 ≤ t-s₁+s₀) (_hAgeUpper : t-s₁+s₀ ≤ 2*t₁)
      (_hEarlyTime : s₁ ≤ 2*t₁) (_hLateTime : t ≤ 2*t₁)
      (_hClock : (density:ℝ)*(t-s₁+s₀) ≤ (cutoff:ℝ))
      (_hExponent : Real.exp ((2*(t-s₁+s₀)*(density:ℝ)-R)/(cutoff:ℝ)) ≤ (n:ℝ)⁻¹)
      (_hSmall : rigidity ≤ Real.pi*(density:ℝ)*(t-s₁+s₀))
      (ω : Ω) (_hDistinct : path ω ∈ shortRangeDistinctParticlePaths n 0 last)
      (_hPosition : ∀ t : Icc (0:ℝ) last, position t.val ω = path ω t),
      let radius := ell/2
      let tailRadius := ell/8
      let block := shortRangeIndexBlock center radius
      let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right ell (n:ℝ)⁻¹ (path ω))
      let p := shortRangeKernelCauchyComparisonPaths path position r left right ell (n:ℝ)⁻¹ (n:ℝ)
        source origin mesh density cutoff s₀ s₁
      (∀ i ∈ block, |position t ω i-flatParticleGrid origin mesh i| ≤ rigidity) →
      (∀ i ∈ shortRangeIndexBlock source tailRadius, R < flatParticleGrid origin mesh i-origin ∧
        R < origin+(n:ℝ)*mesh-flatParticleGrid origin mesh i) →
      earlyThreshold*((n:ℝ)*s₁) ≤ (tailRadius:ℝ) → lateThreshold*((n:ℝ)*t) ≤ (tailRadius:ℝ) →
      (∀ i, earlyThreshold*((n:ℝ)*s₁) < (Nat.dist i.val source.val:ℝ) →
        U 0 s₁ i source ≤ tailConstant*((n:ℝ)*s₁)/(Nat.dist i.val source.val:ℝ)^2) →
      (∀ i, lateThreshold*((n:ℝ)*t) < (Nat.dist i.val source.val:ℝ) →
        U 0 t i source ≤ tailConstant*((n:ℝ)*t)/(Nat.dist i.val source.val:ℝ)^2) →
      |(n:ℝ)⁻¹*((∑ i ∈ block, p.weight t ω i)-(∑ i ∈ block, p.value t ω i))| ≤
        Kmass*growth*(((n:ℝ)*t₁)/(ell:ℝ)+((n:ℝ)*t₁)⁻¹) := by
  let Cmesh := 4/(Real.pi*ρlo^2)
  let Crigid := 4*rigidConstant/(Real.pi*ρlo)
  let Cage := 2*ρhi^2
  let K := 16+2*tailConstant+Cmesh+Crigid+Cage+Real.exp 2+Real.exp (2*(Real.pi+1))
  let Kmass := (2*K^2+4*K^3+2*K^2*(1+3*K*(1+K)))+(9*K^2*(1+K)+3*K^2+2*K)
  have hCmesh₀ : 0 ≤ Cmesh := by unfold Cmesh; positivity
  have hCrigid₀ : 0 ≤ Crigid := by unfold Crigid; positivity
  have hCage₀ : 0 ≤ Cage := by unfold Cage; positivity
  have hParts : 16 ≤ K ∧ 2*tailConstant ≤ K ∧ Cmesh ≤ K ∧ Crigid ≤ K ∧ Cage ≤ K ∧
      Real.exp 2 ≤ K ∧ Real.exp (2*(Real.pi+1)) ≤ K := by
    unfold K
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [hCmesh₀,hCrigid₀,hCage₀,hTailC,Real.exp_pos 2,Real.exp_pos (2*(Real.pi+1))]
  obtain ⟨hK₁,hKtail,hCmesh,hCrigid,hCage,hEU,hEPi⟩ := hParts
  have hK : 1 ≤ K := (by norm_num : (1:ℝ) ≤ 16).trans hK₁
  refine ⟨Kmass,by unfold Kmass; positivity,?_⟩
  intro Ω n last path position r left right ell hEll center source hNear origin mesh rigidity growth
    hRigid hGrowth hRigidSize density cutoff hDensity hCutoff hLo hHi hMesh s₀ s₁ t t₁ R earlyThreshold lateThreshold
    h₀ hs₁ ht hTime hTime₁ hClockSize hAgeLower hAgeUpper hEarlyTime hLateTime hClock hExponent hSmall
    ω hDistinct hPosition radius tailRadius block U p hGrid hGridEdges hEarlyThreshold hLateThreshold hEarly hLate
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt source.isLt)
  have hMesh₀ : 0 < mesh := by rw [hMesh]; positivity
  let age := t-s₁+s₀
  let γ := Real.pi*(density:ℝ)*age
  let u := 2*age*(density:ℝ)/(cutoff:ℝ)
  let X := (n:ℝ)*t₁
  have hAge := shortRangeComparison_mass_clock_bounds hn hTime hAgeLower hAgeUpper hρlo hLo hHi
    (show 0 < (cutoff:ℝ) from hCutoff) hClock hRigid hMesh hRigidSize
  have hTr : 0 < tailRadius := by unfold tailRadius; omega
  have hBuf : Nat.dist center.val source.val+tailRadius+tailRadius ≤ radius := by
    unfold tailRadius radius
    omega
  have hSize : (ell:ℝ) ≤ K*(tailRadius:ℝ) := by
    have hℓ₁ : ell ≤ 16*tailRadius := by unfold tailRadius; omega
    exact (show (ell:ℝ) ≤ 16*(tailRadius:ℝ) by exact_mod_cast hℓ₁).trans (mul_le_mul_of_nonneg_right hK₁ (by positivity))
  have hTailSize (v : ℝ) (hv : v ≤ 2*t₁) : tailConstant*((n:ℝ)*v) ≤ K*growth*X := by
    calc
      _ ≤ tailConstant*((n:ℝ)*(2*t₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hn.le) hTailC
      _ = 2*tailConstant*X := by unfold X; ring
      _ ≤ K*X := mul_le_mul_of_nonneg_right hKtail (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hK) hGrowth) (by positivity)
  have hX : 0 < X := mul_pos hn hTime
  have hEndpoint : Real.exp ((2*age*(density:ℝ)-R)/(cutoff:ℝ)) ≤ K/X := by
    refine hExponent.trans ?_
    calc
      _ ≤ X⁻¹ := (inv_le_inv₀ hn hX).mpr (mul_le_of_le_one_right hn.le hTime₁)
      _ = 1/X := (one_div X).symm
      _ ≤ _ := div_le_div_of_nonneg_right hK hX.le
  exact shortRangeComparison_actual_block_mass_le_of_kernel_profile path position r left right ell center source
    hTr hTr hBuf origin hMesh₀ hRigid hDensity hCutoff h₀ hs₁ ht ω hDistinct hPosition hSmall hGrid hGridEdges
    hTailC hTailC hEarlyThreshold hLateThreshold hClockSize (by exact_mod_cast (show 0<ell by omega)) hGrowth hK
    (hTailSize _ hEarlyTime) (hTailSize _ hLateTime) hSize hSize hEarly hLate
    (hAge.2.2.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCrigid (by positivity)) hX.le))
    (hAge.2.1.trans (div_le_div_of_nonneg_right hCmesh hX.le))
    (hAge.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCage hX.le))
    (hAge.2.2.2.2.1.trans hEU) (hAge.2.2.2.2.2.trans hEPi) hEndpoint

end LevyProbe
