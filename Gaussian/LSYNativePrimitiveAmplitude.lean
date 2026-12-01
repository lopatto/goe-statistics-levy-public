module

public import Gaussian.ShiftPrimitiveSupportAmplitude
public import Gaussian.LSYPaddedShiftPrimitiveLocalization

/-! The full native cutoff shift is bounded by the displacement in units of label spacing. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The original physical primitive can be estimated on the unfolded unit
rank grid, after both ordered arrays have crossed the support endpoints. -/
theorem exists_abs_native_cutoff_shift_le_of_rank_grid {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) (center lo hi : Fin n)
      {time cutoff : ℝ≥0} (_ht : 0 < time) (_hCut : time ≤ cutoff) {R E : ℝ}
      (_hR : 0 < R) (_hE : 0 ≤ E) (_hMesh : (n:ℝ)⁻¹ ≤ (time:ℝ))
      (x a : Fin n → ℝ) (_hx : Monotone x) (_ha : Monotone a)
      (_hLo : x lo ≤ -(2*R) ∧ a lo ≤ -(2*R)) (_hHi : 2*R ≤ x hi ∧ 2*R ≤ a hi)
      (_hDisp : ∀ i ∈ Finset.Icc lo hi, |x i-a i| ≤ E)
      (_hNear : ∀ i ∈ Finset.Icc lo hi,
        |a i-(((i:ℝ)-(center:ℝ))/(n:ℝ))/(ρ:ℝ)|+|x i-a i| ≤ (time:ℝ)/(ρ:ℝ)),
      let F := cutoffShiftPrimitive (scaledShiftCutoff R)
        (truncatedCauchyLebesgueDensity time ρ cutoff)
      |∑ i : Fin n, (F (x i)-F (a i))| ≤ C*(n:ℝ)*E := by
  obtain ⟨K,hK,hAmp⟩ := exists_abs_sum_cutoffShiftPrimitive_label_le_of_rigidity hρ
  have hρ' : 0 < (ρ:ℝ) := hρ
  refine ⟨K*(ρ:ℝ),mul_pos hK hρ',?_⟩
  intro n hn center lo hi time cutoff ht hCut R E hR hE hMesh x a hx ha hLo hHi hDisp hNear F
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let mesh := (n:ℝ)⁻¹
  let left := -(center:ℝ)*mesh
  let sites := Finset.Icc lo hi
  let χ := scaledShiftCutoff ((ρ:ℝ)*R)
  let U := cutoffShiftPrimitive χ (truncatedCauchyLabelDensity time ρ cutoff)
  have hF (y : ℝ) : U ((ρ:ℝ)*y) = F y := by
    dsimp only [U,χ,F]
    rw [cutoffShiftPrimitive_truncatedCauchyLabelDensity_eq_physical hρ]
    congr 1
    exact funext (scaledShiftCutoff_mul_radius_apply hρ' R)
  have hGrid (i : Fin n) :
      flatParticleGrid left mesh i = (ρ:ℝ)*((((i:ℝ)-(center:ℝ))/(n:ℝ))/(ρ:ℝ)) := by
    rw [mul_div_cancel₀ _ hρ'.ne']
    unfold flatParticleGrid left mesh
    rw [div_eq_mul_inv]
    ring
  have hp := (contDiff_truncatedCauchyLebesgueDensity ht hρ (ht.trans_le hCut)).continuous
  rw [sum_cutoffShiftPrimitive_scaled_sub_eq_rank_interval hR hp hx ha lo hi hLo hHi]
  have hBound := hAmp n time cutoff left mesh ((ρ:ℝ)*E) sites χ
    (fun i => (ρ:ℝ)*x i) (fun i => (ρ:ℝ)*a i) ht hCut
    (inv_pos.mpr hN) hMesh (mul_nonneg hρ'.le hE)
    (contDiff_scaledShiftCutoff ((ρ:ℝ)*R)).continuous
    (fun u => abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (scaledShiftCutoff_mem_Icc _ u).1,
      (scaledShiftCutoff_mem_Icc _ u).2⟩)
    (fun i hi => by
      rw [← mul_sub,abs_mul,abs_of_pos hρ']
      exact mul_le_mul_of_nonneg_left (hDisp i hi) hρ'.le)
    (fun i hi => by
      rw [hGrid,← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos hρ',← mul_add]
      exact (mul_le_mul_of_nonneg_left (hNear i hi) hρ'.le).trans_eq (mul_div_cancel₀ _ hρ'.ne'))
  change |∑ i ∈ sites, (U ((ρ:ℝ)*x i)-U ((ρ:ℝ)*a i))| ≤ _ at hBound
  simp only [hF] at hBound
  refine hBound.trans_eq ?_
  unfold mesh
  rw [div_inv_eq_mul]
  ring

end LevyProbe
