module

public import Gaussian.ShortRangeOmittedNativeScale

/-! Original exterior drift height and retained-gap budgets use one cutoff. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The same rounded cutoff used for omission has an inverse-polynomial
exterior gap. This height lies above the actual trace cutoff and absorbs
the rigidity error in the surrounding classical rows. -/
theorem shortRange_nativeExterior_height_guards
    {N k C R L low err : ℝ} (hN : 0 < N) (hk : 0 < k) (hkN : k ≤ N) (hC : 1 ≤ C)
    (hR : 1 ≤ R) (hL : 0 < L) (hSmall : R/N ≤ L/2) (hCut : 2*L ≤ k/(C*N))
    (hLow : low ≤ R/N) (hError : err ≤ R/N) :
    let mesh := 1/(C*N)
    let h := mesh*k/2
    0 < h ∧ h ≤ 1 ∧ low ≤ h ∧ R ≤ N*h ∧ 4*err ≤ mesh*k ∧ N⁻¹ ≤ h := by
  intro mesh h
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hCN := mul_pos hC₀ hN
  have hh : 0 < h := by dsimp only [h,mesh]; positivity
  have hEq : mesh*k = k/(C*N) := by dsimp only [mesh]; ring
  have hLh : L ≤ h := by
    change L ≤ mesh*k/2
    rw [hEq]
    linarith only [hCut]
  have hRh : R/N ≤ h := hSmall.trans ((by linarith only [hL] : L/2 ≤ L).trans hLh)
  have hCN' : N ≤ C*N := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hN.le
  have hWide : mesh*k ≤ 1 := by
    rw [hEq]
    exact (div_le_one₀ hCN).mpr (hkN.trans hCN')
  refine ⟨hh,?_,hLow.trans hRh,?_,?_,?_⟩
  · change mesh*k/2 ≤ 1
    linarith only [hWide]
  · simpa only [mul_comm h N] using (div_le_iff₀ hN).mp hRh
  · rw [hEq]
    linarith only [hError,hSmall,hCut]
  · rw [← one_div]
    exact (div_le_div_of_nonneg_right hR hN.le).trans hRh

end LevyProbe
