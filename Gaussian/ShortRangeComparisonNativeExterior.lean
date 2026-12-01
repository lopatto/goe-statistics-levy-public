module

public import Gaussian.ShortRangeComparisonExteriorFromKernel
public import Gaussian.ShortRangeComparisonNativeExteriorTail
public import Gaussian.ShortRangeComparisonExteriorScaleGeometry
public import Gaussian.ShortRangeComparisonNativeMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The original directed cutoff event controls the entire exterior profile. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

open Set Filter
open scoped NNReal

namespace LevyProbe

universe u

/-- The first and current source-column tails are applied to the same
finite kernel. On the exterior of the force-free core their amplitudes
control the comparison value and its first two spatial derivatives. -/
theorem exists_eventually_shortRangeComparison_native_exterior
    {ρlo η exponent : ℝ} (hρlo : 0 < ρlo) (hη : 0 < η) (hExp : 4 ≤ exponent) :
    ∃ Ktail > 0, ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let G := N^η
      let D := 1+exponent
      let q := N^(-(D+8))
      let E := Ktail*N^(-D)
      0 ≤ E ∧ E ≤ 1 ∧ E^2 ≤ Ktail/N ∧
      ∀ {Ω : Type u} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last)
        (position r : ℝ → Ω → Fin n → ℝ) (left right ell core half sourceWidth nearby separation speed : ℕ)
        (center source : Fin n) (origin : ℝ) {mesh δ : ℝ}
        (_hMesh : 0 ≤ mesh) (_hMeshN : mesh ≤ ρlo⁻¹/N)
        {density cutoff : ℝ≥0} (_hDensity : 0 < density) (_hMicroDensity : N⁻¹ ≤ (density:ℝ))
        (_hCutoff : 0 < cutoff) (_hCutoff₁ : cutoff ≤ 1)
        {s₀ s t : ℝ} (_h₀ : 0 < s₀) (_hMicro : N⁻¹ ≤ s₀) (_hs : s ∈ Icc (0:ℝ) last)
        (_ht : t ∈ Icc s last) (_hEarly : N*s ≤ (ell:ℝ)) (_hLate : N*t ≤ (ell:ℝ)) (ω : Ω),
        let low := center.val-core
        let high := center.val+core
        let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right ell N⁻¹ (path ω))
        let p := shortRangeKernelCauchyComparisonPaths path position r left right ell N⁻¹ N
          source origin mesh density cutoff s₀ s
        ShortRangeDirectedTailOn 0 last ell center.val core speed q U →
        left ≤ low → high ≤ right → core ≤ center.val → high < n →
        half+ell ≤ core → Nat.dist source.val center.val ≤ sourceWidth →
        sourceWidth+nearby+separation ≤ half → sourceWidth ≤ core →
        2*speed ≤ nearby → sourceWidth+2*speed ≤ core →
        Monotone (position t ω) → δ+G*(cutoff:ℝ) ≤ mesh*(separation:ℝ) →
        (∀ i : Fin n, Nat.dist i.val center.val ≤ half → |position t ω i-flatParticleGrid origin mesh i| ≤ δ) →
        (density:ℝ)*(t-s+s₀) ≤ (cutoff:ℝ) →
        (∀ i : Fin n, i.val ∉ Icc low high →
          |p.diff t ω i| ≤ E ∧ |p.grad t ω i| ≤ E ∧ |p.hess t ω i| ≤ E) ∧
        (∀ i : Fin n, i.val ∉ Icc low high → ∀ j, shortRangeIndexAdjacent left right ell i j →
          ∀ x ∈ uIcc (position t ω i) (position t ω j), |p.profile.hess t ω x| ≤ E) := by
  obtain ⟨Ktail,hKtail,hSolve⟩ := exists_shortRangeComparison_actual_exterior_small_of_kernel
    (D₁ := 2) (D := 1+exponent) hη (inv_nonneg.mpr hρlo.le) (by norm_num)
  refine ⟨Ktail,hKtail,?_⟩
  have hD : 1 ≤ 1+exponent := by linarith only [hExp]
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow ρlo⁻¹ (by norm_num : (0:ℝ) < 1),
    eventually_shortRangeConstant_le_nat_rpow Ktail (show 0 < 1+exponent by linarith only [hExp])]
    with n hn hW hSize
  intro N G D q E
  have hN : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hN₀ := zero_lt_one.trans_le hN
  have hq : 0 ≤ q := Real.rpow_nonneg hN₀.le _
  have hE : 0 ≤ E := mul_nonneg hKtail.le (Real.rpow_nonneg hN₀.le _)
  have hE₁ : E ≤ 1 := by
    unfold E
    rw [Real.rpow_neg hN₀.le,← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos hN₀ _)).mpr hSize
  have hESq : E^2 ≤ Ktail/N := by
    calc
      _ ≤ E := by rw [pow_two]; exact mul_le_of_le_one_right hE hE₁
      _ ≤ Ktail*N^(-1:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hD)) hKtail.le
      _ = _ := by rw [Real.rpow_neg_one,div_eq_mul_inv]
  have hPower := shortRangeComparison_native_exterior_power_budget (D₁ := 2) (D := D) hN
    (show ρlo⁻¹ ≤ N by simpa only [Real.rpow_one] using hW) (by norm_num)
  have hqEq : q = N^(-(D+3*(2:ℝ)+2)) := by unfold q; congr 2; ring
  rw [← hqEq] at hPower
  refine ⟨hE,hE₁,hESq,?_⟩
  intro Ω last path position r left right ell core half sourceWidth nearby separation speed center source
    origin mesh δ hMesh hMeshN density cutoff hDensity hMicroDensity hCutoff hCutoff₁ s₀ s t h₀ hMicro hs ht
    hEarly hLate ω low high U p hTails hL hR hRankL hRankR hHalf hSrc hSep hSrcCore hNear hCore
    hOrder hGap hRigid hClock
  have htriS : (0,s) ∈ shortRangeTimeTriangle 0 last := ⟨le_rfl,hs.1,hs.2⟩
  have htriT : (0,t) ∈ shortRangeTimeTriangle 0 last := ⟨le_rfl,hs.1.trans ht.1,ht.2⟩
  have hTail := hTails.comparison_exterior_column source hSrc hSrcCore hNear hCore htriS htriT
    (by simpa only [sub_zero] using hEarly) (by simpa only [sub_zero] using hLate)
  have hAge : s₀ ≤ t-s+s₀ := by linarith only [ht.1]
  have hAge₀ := h₀.le.trans hAge
  have hAgeLower : N^(-(2:ℝ)) ≤ ((density*Real.toNNReal (t-s+s₀):ℝ≥0):ℝ) := by
    rw [NNReal.coe_mul,Real.coe_toNNReal _ hAge₀]
    calc
      _ = N⁻¹*N⁻¹ := by rw [← Real.rpow_neg_one,← Real.rpow_add hN₀]; norm_num
      _ ≤ _ := mul_le_mul hMicroDensity (hMicro.trans hAge) (inv_nonneg.mpr hN₀.le) hDensity.le
  have hAgeClock : density*Real.toNNReal (t-s+s₀) ≤ cutoff := by
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_mul,Real.coe_toNNReal _ hAge₀] using hClock
  have hNoNearby (i : Fin n) (hi : i ∉ shortRangeIndexBlock source nearby) :
      nearby < Nat.dist source.val i.val := by
    refine lt_of_not_ge (fun h => hi ?_)
    simp only [shortRangeIndexBlock,Finset.mem_filter,Finset.mem_univ,true_and]
    exact h
  exact hSolve path position r left right ell core half sourceWidth nearby separation center source origin
    hMesh hMeshN hDensity hCutoff hCutoff₁ hN h₀ hs ht hq hq ω
    hL hR hRankL hRankR hHalf hSrc hSep hOrder hGap hRigid hAgeLower hAgeClock hPower.1 hPower.2
    (fun i hi => hTail.1 i (hNoNearby i hi)) hTail.2

end LevyProbe
