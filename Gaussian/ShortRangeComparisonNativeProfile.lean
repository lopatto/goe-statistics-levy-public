module

public import Gaussian.ShortRangeComparisonProfileFromKernel
public import Gaussian.ShortRangeComparisonProfileClockBounds
public import Gaussian.ShortRangeEndpointCoefficientScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform actual profile replacement on the positive native comparison window. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set
open scoped NNReal

namespace LevyProbe

universe u

/-- The point-source replacement has one uniform coefficient on
the physical density chart. The only growing coefficient is the
ninth power accounting for the true early kernel and clipped log. -/
theorem exists_shortRangeComparison_actual_native_profile_bound
    {ρlo ρhi peakConstant tailConstant rigidConstant η : ℝ}
    (hρlo : 0 < ρlo) (hρhi : 0 ≤ ρhi) (hPeak₀ : 0 ≤ peakConstant)
    (hTail₀ : 0 ≤ tailConstant) (hRigid₀ : 0 ≤ rigidConstant) (hη : 0 < η) :
    ∃ Kprofile > 0, ∀ {Ω : Type u} {n : ℕ} {last : ℝ}
      (path : Ω → ShortRangeParticlePath n 0 last) (position r : ℝ → Ω → Fin n → ℝ)
      (left right ell : ℕ) (source observer : Fin n) (origin : ℝ)
      {mesh rigidity : ℝ} (_hRigid : 0 ≤ rigidity)
      {density cutoff : ℝ≥0} (_hDensity : 0 < density) (_hCutoff : 0 < cutoff)
      (_hLow : ρlo ≤ (density:ℝ)) (_hHigh : (density:ℝ) ≤ ρhi)
      (_hMesh : mesh = ((n:ℝ)*(density:ℝ))⁻¹)
      {s₀ s₁ t t₁ threshold : ℝ}
      (_hN : 1 ≤ (n:ℝ)) (_hSize : 2*Real.pi*ρhi ≤ (n:ℝ))
      (_h₀ : 0 < s₀) (_h₀₁ : s₀ ≤ s₁) (_hs₁ : s₁ ∈ Icc (0:ℝ) last) (_ht : s₁ ≤ t)
      (_hTime : 0 < t₁) (_hTime₁ : t₁ ≤ 1) (_hSize₁ : (n:ℝ)⁻¹ ≤ s₁)
      (_hWidth : s₁ ≤ Real.pi*ρlo*(t₁/4)) (_hAge : t₁/4 ≤ t-s₁+s₀)
      (_hCap : t ≤ 2*t₁) (_hClock : (density:ℝ)*(2*t₁) ≤ (cutoff:ℝ))
      (_hThreshold : 0 ≤ threshold) (ω : Ω),
      let N := (n:ℝ)
      let G := N^η
      let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right ell N⁻¹ (path ω))
      let p := shortRangeKernelCauchyComparisonPaths path position r left right ell N⁻¹ N
        source origin mesh density cutoff s₀ s₁
      let ζ := mesh*truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff
        (flatParticleGrid origin mesh observer-flatParticleGrid origin mesh source)
      threshold ≤ G^3 →
      rigidity ≤ rigidConstant*G/N →
      |position t ω observer-flatParticleGrid origin mesh observer| ≤ rigidity →
      (∀ j, U 0 s₁ j source ≤ (peakConstant*G^2)/(N*s₁)) →
      (∀ j, threshold*(N*s₁) < (Nat.dist j.val source.val:ℝ) →
        U 0 s₁ j source ≤ tailConstant*(N*s₁)/(Nat.dist j.val source.val:ℝ)^2) →
      |N⁻¹*p.value t ω observer-ζ| ≤ Kprofile*G^9*(s₁/t₁)/(N*t₁) := by
  let Kshape := 1+ρhi+ρlo⁻¹+peakConstant+tailConstant
  let base := Real.pi*ρlo/4
  let BF₀ := 3*Real.exp (2*(Real.pi+1))*(Real.pi⁻¹*base⁻¹)
  let space₀ := 6*Real.exp (2*(Real.pi+1))/(Real.pi*base^2)
  let time₀ := (ρhi/Real.pi)*(36*Real.exp (2*(Real.pi+1))+(8*Real.pi+2)*Real.exp 2)/base^2
  let Kclip := 2*Kshape^4*(2+2/η)
  let K := 1+ρlo⁻¹+rigidConstant+base⁻¹+BF₀+space₀+time₀+Kclip
  have hInv := inv_nonneg.mpr hρlo.le
  have hShape : 1 ≤ Kshape := by unfold Kshape; linarith only [hInv,hρhi,hPeak₀,hTail₀]
  have hBase : 0 < base := by unfold base; positivity
  have hBaseInv := inv_nonneg.mpr hBase.le
  have hBF : 0 ≤ BF₀ := by unfold BF₀; positivity
  have hSpace : 0 ≤ space₀ := by unfold space₀; positivity
  have hTime : 0 ≤ time₀ := by unfold time₀; positivity
  have hPlatform : 0 ≤ Kclip := by unfold Kclip; positivity
  have hK : 1 ≤ K := by unfold K; linarith only [hInv,hRigid₀,hBaseInv,hBF,hSpace,hTime,hPlatform]
  refine ⟨16*K^4+K^3+K^2,by positivity,?_⟩
  intro Ω n last path position r left right ell source observer origin mesh rigidity hRigid density cutoff hDensity
    hCutoff hLow hHigh hMesh s₀ s₁ t t₁ threshold hN hSize h₀ h₀₁ hs₁ ht hT hT₁ hSize₁ hWidth hAge hCap hClock
    hR₀ ω N G U p ζ hR hδ hRigidPath hEarly hFar
  let ρ := (density:ℝ)
  let C := max ((peakConstant*G^2)*ρ*(1+(max 1 (threshold/ρ))^2)) (2*tailConstant/ρ)
  let γCap := Real.pi*ρ*(2*t₁)
  have hn := zero_lt_one.trans_le hN
  have hρ := hρlo.trans_le hLow
  have hG : 1 ≤ G := Real.one_le_rpow hN hη.le
  have hs₁₀ := h₀.trans_le h₀₁
  have hWidth' : s₁ ≤ Real.pi*ρ*(t₁/4) :=
    hWidth.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLow Real.pi_pos.le) (by positivity))
  have hCap₁ : s₁ ≤ γCap := hWidth'.trans (mul_le_mul_of_nonneg_left (by linarith only [hT]) (by positivity))
  have hCapUpper : γCap ≤ N := by
    calc
      _ ≤ Real.pi*ρhi*(2*1) := mul_le_mul (mul_le_mul_of_nonneg_left hHigh Real.pi_pos.le)
        (mul_le_mul_of_nonneg_left hT₁ (by norm_num)) (by positivity) (by positivity)
      _ = 2*Real.pi*ρhi := by ring
      _ ≤ _ := hSize
  have hRatio : γCap/s₁ ≤ N^2 := by
    have hInv' := (inv_le_inv₀ hs₁₀ (inv_pos.mpr hn)).mpr hSize₁
    rw [inv_inv] at hInv'
    rw [div_eq_mul_inv,pow_two]
    exact mul_le_mul hCapUpper hInv' (inv_nonneg.mpr hs₁₀.le) hn.le
  have hPeakK : peakConstant*G^2 ≤ Kshape*G^2 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold Kshape
    linarith only [hρhi,hInv,hTail₀]
  have hCoef : C ≤ 2*Kshape^4*G^8 :=
    shortRange_physical_cauchy_coefficient_le hG hShape hρ
      (hHigh.trans (by unfold Kshape; linarith only [hInv,hPeak₀,hTail₀]))
      (((inv_le_inv₀ hρ hρlo).mpr hLow).trans (by unfold Kshape; linarith only [hρhi,hPeak₀,hTail₀]))
      hR₀ hR hPeakK (by unfold Kshape; linarith only [hρhi,hInv,hPeak₀])
  have hClipped := shortRangeComparison_clipped_shape_le_growth hN hη hs₁₀ hCap₁ hRatio hCoef (by positivity)
  have hBounds := shortRangeComparison_profile_clock_bounds hρlo hLow hHigh hT hs₁₀.le
  have hMesh' : mesh ≤ K/N := by
    rw [hMesh,mul_inv,mul_comm N⁻¹,← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ hn.le
    exact ((inv_le_inv₀ hρ hρlo).mpr hLow).trans (by unfold K; linarith only [hRigid₀,hBaseInv,hBF,hSpace,hTime,hPlatform])
  have hGScale : G ≤ G^9 := by
    have q := le_mul_of_one_le_right (show 0 ≤ G by positivity) (one_le_pow₀ hG (n := 8))
    exact q.trans_eq (by ring)
  have hδ' : rigidity ≤ K*G^9*s₁ := by
    have hK' : rigidConstant ≤ K := by unfold K; linarith only [hInv,hBaseInv,hBF,hSpace,hTime,hPlatform]
    rw [div_eq_mul_inv] at hδ
    exact hδ.trans (mul_le_mul (mul_le_mul hK' hGScale (by positivity) (zero_le_one.trans hK))
      hSize₁ (by positivity) (by positivity))
  exact shortRangeComparison_actual_profile_error_le_of_kernel_profile path position r left right ell source observer
    origin hRigid hDensity hCutoff hMesh h₀ h₀₁ hs₁ ht hT (by positivity) hWidth' hAge hCap hClock ω hRigidPath
    (by positivity : 0 ≤ peakConstant*G^2) hTail₀ (one_le_pow₀ hG) hK hMesh' hδ' hEarly hFar
    (hBounds.1.trans (div_le_div_of_nonneg_right (by unfold K; linarith only [hInv,hRigid₀,hBaseInv,hSpace,hTime,hPlatform]) hT.le))
    (hClipped.trans (mul_le_mul_of_nonneg_right
      (by change Kclip ≤ K; unfold K; linarith only [hInv,hRigid₀,hBaseInv,hBF,hSpace,hTime]) (by positivity)))
    (hBounds.2.1.trans (mul_le_mul_of_nonneg_right
      (by unfold K; linarith only [hInv,hRigid₀,hBF,hSpace,hTime,hPlatform]) (by positivity)))
    (hBounds.2.2.1.trans (div_le_div_of_nonneg_right
      (by unfold K; linarith only [hInv,hRigid₀,hBaseInv,hBF,hTime,hPlatform]) (sq_nonneg _)))
    (hBounds.2.2.2.trans (div_le_div_of_nonneg_right
      (by unfold K; linarith only [hInv,hRigid₀,hBaseInv,hBF,hSpace,hPlatform]) (sq_nonneg _)))

end LevyProbe
