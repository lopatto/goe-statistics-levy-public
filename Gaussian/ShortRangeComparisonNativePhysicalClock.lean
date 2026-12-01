module

public import Gaussian.ShortRangeComparisonNativeMesh
public import Gaussian.ShortRangeComparisonPhysicalCutoffGuards
public import Gaussian.ShortRangeComparisonTimeGeometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The native comparison's physical age and grid-edge estimates. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped NNReal

namespace LevyProbe

/-- Every auxiliary start has age between the microscopic smearing
and the largest comparison time. The mesh, flat rigidity, cutoff
clock, and finite-grid boundary bound hold on that whole interval. -/
theorem eventually_shortRangeComparison_native_physical_clock
    {ω₁ ωℓ η ρlo ρhi rigidConstant : ℝ}
    (hω₁ : 0 < ω₁) (hLt : ω₁ < ωℓ) (hℓ : ωℓ < 1)
    (hη : 0 < η) (hη₀ : η < 3*ω₁/5) (hρlo : 0 < ρlo) (hρhi : 0 < ρhi)
    (hRigid : 0 ≤ rigidConstant) :
    ∀ᶠ n : ℕ in atTop, ∀ {ρ : ℝ≥0}, ρlo ≤ (ρ:ℝ) → (ρ:ℝ) ≤ ρhi →
      let N := (n:ℝ)
      let G := N^η
      let ell := ⌊N^ωℓ⌋₊
      let mesh := (N*(ρ:ℝ))⁻¹
      let cutoff := Real.toNNReal (N^ωℓ*mesh)
      let δ := rigidConstant*G/N
      let s₀ := N^(3*ω₁/5-1)
      let first := N^(9*ω₁/10-1)
      let t₁ := N^(ω₁-1)
      let R := 1/(64*ρhi)
      1 < N ∧ 1 ≤ G ∧ 2*Real.pi*ρhi ≤ N ∧ 0 < mesh ∧ 0 < cutoff ∧ cutoff ≤ 1 ∧
      N⁻¹ ≤ (ρ:ℝ) ∧ ρhi⁻¹/N ≤ mesh ∧ mesh ≤ ρlo⁻¹/N ∧
      (ell:ℝ)*mesh ≤ (cutoff:ℝ) ∧ (cutoff:ℝ) ≤ (ell:ℝ)*mesh+mesh ∧
      0 < s₀ ∧ N⁻¹ ≤ s₀ ∧ 1 ≤ N*s₀ ∧ s₀ ≤ first ∧ 2*first ≤ t₁/4 ∧
      2*t₁ ≤ 1 ∧ 1 ≤ N*t₁ ∧ 2*N*t₁ ≤ (ell:ℝ) ∧
      0 ≤ δ ∧ δ ≤ R ∧ 2*t₁ ≤ (cutoff:ℝ) ∧ (ρ:ℝ)*(2*t₁) ≤ (cutoff:ℝ) ∧
      (ρ:ℝ)*s₀ ≤ (cutoff:ℝ) ∧ Real.exp ((2*s₀*(ρ:ℝ)-R)/(cutoff:ℝ)) ≤ N⁻¹ ∧
      (∀ s ∈ Icc first (2*first), ∀ t ∈ Icc s (2*t₁),
        let age := t-s+s₀
        s₀ ≤ age ∧ age ≤ t ∧ age ≤ 1 ∧
        16*(δ+mesh) ≤ min 1 (ρ:ℝ)*age ∧
        mesh ≤ Real.pi*(ρ:ℝ)*age ∧ δ ≤ Real.pi*(ρ:ℝ)*age ∧
        (ρ:ℝ)*age ≤ (cutoff:ℝ) ∧
        Real.exp ((2*age*(ρ:ℝ)-R)/(cutoff:ℝ)) ≤ N⁻¹) ∧
      ∀ s ∈ Icc first (2*first), ∀ t ∈ Icc (t₁/2) (2*t₁),
        s ≤ t ∧ t₁/4 ≤ t-s+s₀ ∧ t-s+s₀ ≤ t ∧ s ≤ Real.pi*ρlo*(t₁/4) := by
  have hMesh := eventually_shortRangeComparison_native_mesh hω₁ hLt hℓ hη hη₀ hρlo hρhi hRigid
  have hTime := eventually_shortRange_comparison_time_geometry hω₁ (hLt.trans hℓ) hρlo
  have hR : 0 < 1/(64*ρhi) := by positivity
  have hClock := eventually_shortRangeComparison_physical_cutoff_guards (Ctime := 2)
    (densityCap := ρhi) (cutoffLo := ρhi⁻¹) (cutoffHi := ρlo⁻¹) (endpointLo := 1/(64*ρhi))
    hLt hℓ (by norm_num) hρhi.le (inv_pos.mpr hρhi) (inv_pos.mpr hρlo) hR 1
  have hDensityScale := eventually_shortRangeConstant_le_nat_rpow (2*Real.pi*ρhi) (by norm_num : (0:ℝ) < 1)
  filter_upwards [hMesh,hTime,hClock,hDensityScale] with n hMesh hTime hClock hDensityScale
  intro ρ hLo hHi N G ell mesh cutoff δ s₀ first t₁ R
  obtain ⟨hN,hG,hMesh₀,hCut₀,hCut₁,_,hMicroDensity,hLoMesh,hHiMesh,hLCut,hHCut,hLpow,hHpow,_,hCount,
    hδ₀,hδR,hWidth⟩ := hMesh hLo hHi
  obtain ⟨_,h₀,h₀Count,h₀₁,hEarly,h₁Upper,h₁Count,hLong⟩ := hTime
  have hN₀ := zero_lt_one.trans hN
  have hρ : 0 < (ρ:ℝ) := hρlo.trans_le hLo
  have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos hN₀ _
  have hMicro : N⁻¹ ≤ s₀ := by
    apply (inv_le_iff_one_le_mul₀ hN₀).mpr
    rw [mul_comm]
    exact h₀Count
  have hρScale : 2*Real.pi*ρhi ≤ N := by simpa only [Real.rpow_one] using hDensityScale
  have hClock' {x : ℝ} (hx : 0 ≤ x) (hxu : x ≤ 2*t₁) :
      x ≤ (cutoff:ℝ) ∧ (ρ:ℝ)*x ≤ (cutoff:ℝ) ∧
        Real.exp ((2*x*(ρ:ℝ)-R)/(cutoff:ℝ)) ≤ N⁻¹ := by
    obtain ⟨_,hA,hB,hC⟩ := hClock hx hxu hρ.le hHi hLpow hHpow (le_refl R)
    rw [Real.rpow_neg_one] at hC
    exact ⟨hA,hB,by simpa only [mul_right_comm (2:ℝ) (ρ:ℝ) x] using hC⟩
  have hCut := hClock' (by positivity : 0 ≤ 2*t₁) le_rfl
  have hInitial := hClock' h₀.le (by linarith only [h₀₁,hEarly,ht₁])
  refine ⟨hN,hG,hρScale,hMesh₀,hCut₀,hCut₁,hMicroDensity,hLoMesh,hHiMesh,hLCut,hHCut,
    h₀,hMicro,h₀Count,h₀₁,hEarly,h₁Upper,h₁Count,hCount,hδ₀,hδR,hCut.1,hCut.2.1,hInitial.2.1,hInitial.2.2,?_,hLong⟩
  intro s hs t ht age
  have hAge₀ : s₀ ≤ age := by unfold age; linarith only [ht.1]
  have hAgeU : age ≤ t := by unfold age; linarith only [hs.1,h₀₁]
  have hAge₂ := hAgeU.trans ht.2
  have hWidth' : 16*(δ+mesh) ≤ min 1 (ρ:ℝ)*age :=
    hWidth.trans (mul_le_mul (min_le_min le_rfl hLo) hAge₀ h₀.le (by positivity))
  have hLocal : δ+mesh ≤ Real.pi*(ρ:ℝ)*age := by
    have hA : δ+mesh ≤ min 1 (ρ:ℝ)*age := by
      linarith only [hWidth',hδ₀,hMesh₀]
    have hMin := mul_le_mul_of_nonneg_right (min_le_right 1 (ρ:ℝ)) (h₀.le.trans hAge₀)
    have hPi : (ρ:ℝ)*age ≤ Real.pi*(ρ:ℝ)*age := by
      have hV : 1*(ρ:ℝ) ≤ Real.pi*(ρ:ℝ) := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_three]) hρ.le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hV (h₀.le.trans hAge₀)
    exact hA.trans (hMin.trans hPi)
  have hAx := hClock' (h₀.le.trans hAge₀) hAge₂
  exact ⟨hAge₀,hAgeU,hAge₂.trans h₁Upper,hWidth',by linarith only [hLocal,hδ₀],
    by linarith only [hLocal,hMesh₀],hAx.2.1,hAx.2.2⟩

end LevyProbe
