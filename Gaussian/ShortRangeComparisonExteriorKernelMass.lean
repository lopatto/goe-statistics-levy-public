module

public import Gaussian.ShortRangeComparisonActualBlockMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Selected-kernel amplitude and discarded comparison-profile mass from a finite-speed tail. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators

namespace LevyProbe

/-- A uniform entry tail for the actual selected source column gives
both the pointwise scaled weight and the total physical discarded
mass. The latter loses exactly the one count factor not cancelled
by the physical mesh. -/
theorem shortRangeComparison_exterior_weight_mass_le_of_entry_tail
    {Ω : Type*} {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last)
    (left right radius : ℕ) (source : Fin n) (nearby : Finset (Fin n))
    {t mesh meshConstant bound : ℝ} (ht : t ∈ Icc (0:ℝ) last)
    (hMesh : 0 ≤ mesh) (hMeshSize : mesh ≤ meshConstant/(n:ℝ)) (hBound : 0 ≤ bound) (ω : Ω) :
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right radius (n:ℝ)⁻¹ (path ω))
    let w := shortRangeComparisonKernelWeight path left right radius (n:ℝ)⁻¹ (n:ℝ) source t ω
    (∀ i ∉ nearby, U 0 t i source ≤ bound) →
    (∀ i ∉ nearby, w i ≤ (n:ℝ)*bound) ∧
      mesh*(∑ i ∈ Finset.univ \ nearby, w i) ≤ meshConstant*((n:ℝ)*bound) := by
  intro U w hTail
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt source.isLt)
  have hWeight (i : Fin n) (hi : i ∉ nearby) : w i ≤ (n:ℝ)*bound := by
    change shortRangeComparisonKernelWeight path left right radius (n:ℝ)⁻¹ (n:ℝ) source t ω i ≤ _
    rw [shortRangeComparisonKernelWeight_eq_scaled_column path left right radius (inv_nonneg.mpr hn.le)
        (n:ℝ) source ht ω]
    exact mul_le_mul_of_nonneg_left (hTail i hi) hn.le
  refine ⟨hWeight,?_⟩
  have hCard : ((Finset.univ \ nearby).card:ℝ) ≤ (n:ℝ) := by
    have h : (Finset.univ \ nearby).card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ nearby)
    exact_mod_cast h
  have hSum : (∑ i ∈ Finset.univ \ nearby, w i) ≤ (n:ℝ)*((n:ℝ)*bound) := calc
    _ ≤ ∑ _i ∈ Finset.univ \ nearby, (n:ℝ)*bound := Finset.sum_le_sum fun i hi =>
      hWeight i (Finset.mem_sdiff.mp hi).2
    _ = ((Finset.univ \ nearby).card:ℝ)*((n:ℝ)*bound) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (by positivity)
  calc
    _ ≤ mesh*((n:ℝ)*((n:ℝ)*bound)) := mul_le_mul_of_nonneg_left hSum hMesh
    _ ≤ (meshConstant/(n:ℝ))*((n:ℝ)*((n:ℝ)*bound)) :=
      mul_le_mul_of_nonneg_right hMeshSize (by positivity)
    _ = _ := by field_simp [hn.ne']

end LevyProbe
