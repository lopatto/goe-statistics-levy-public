module

public import Gaussian.LSYGOEClassicalNearGrid
public import Gaussian.LSYGOEAlignedShiftSupport

/-! The true GOE start and its own quantiles have a common grid under either parity. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The input GOE law has arbitrarily small rigidity power around the
exact native semicircle quantiles and the flat lattice. The pure
classical window and its finite endpoints are deterministic. -/
theorem exists_eventually_lsy_goe_initial_primitive_rank_grid {ξ θ D : ℝ}
    (hξ : 0 < ξ) (hξθ : ξ < θ) (hθ₁ : θ ≤ 1/2) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let center : Fin (n+1) := ⟨n/2,by omega⟩
      let k := ⌊N^θ⌋₊
      ∃ lo hi : Fin (n+1), ∃ good : Set (UpperEntries (n+1)),
        (lo:ℝ) = (center:ℝ)-(k:ℝ) ∧ (hi:ℝ) = (center:ℝ)+(k:ℝ) ∧
        MeasurableSet good ∧ (goe (n+1)).real goodᶜ ≤ N^(-D) ∧
        ∀ w ∈ good, ∀ i ∈ Finset.Icc lo hi,
          |ascendingGOEEigenvalue w i-lsyGOEClassicalLocation i| ≤ C*N^(ξ-1) ∧
          |lsyGOEClassicalLocation i-(((i:ℝ)-(center:ℝ))/N)/semicircleDensity 0| ≤ C*N^(ξ-1) := by
  have hθ := hξ.trans hξθ
  have hξ₁ : ξ < 1 := hξθ.trans_le (hθ₁.trans (by norm_num))
  obtain ⟨Cy,hCy,hYGrid⟩ := exists_eventually_lsyGOEClassicalLocation_flat_grid hθ₁
  obtain ⟨Cz,hCz,hZRig⟩ := exists_eventually_goe_central_rank_grid_le hξ hξ₁
    (hθ₁.trans_lt (by norm_num)) D
  have hYBand := eventually_lsy_goe_endpoint_aligned_shift_support.{0}
    (ω₀ := 2*θ) (ω₁ := 0) (β := 0) (K := 0) (S := 0) hξ hξθ hθ
    (by linarith) (by linarith only [hθ₁]) (by linarith only [hθ]) le_rfl D
  let C := Cy+2*Cz
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have hSucc : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [hSucc.eventually hYGrid,hSucc.eventually hZRig,hYBand] with n hYGrid hZRig hYBand
  intro N center k
  obtain ⟨lo,hi,hLo,hHi,_,_⟩ := hYBand 0 le_rfl (by simp)
  obtain ⟨good,hGood,hMass,hRig⟩ := hZRig
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hOne : 1/N ≤ N^(ξ-1) := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hξ])
  have hMed : (center:ℝ) = (((n+1-1)/2:ℕ):ℝ) := by simp [center]
  refine ⟨lo,hi,good,hLo,hHi,hGood,hMass,?_⟩
  intro w hw i hi'
  let j := (i:ℝ)-(center:ℝ)
  have hRank : |j| ≤ N^θ := by
    obtain ⟨hL,hU⟩ := Finset.mem_Icc.mp hi'
    have hL' : (lo:ℝ) ≤ (i:ℝ) := by exact_mod_cast hL
    have hU' : (i:ℝ) ≤ (hi:ℝ) := by exact_mod_cast hU
    have hk : (k:ℝ) ≤ N^θ := Nat.floor_le (Real.rpow_nonneg hN.le _)
    exact (abs_le.mpr ⟨by unfold j; linarith only [hL',hLo],
      by unfold j; linarith only [hU',hHi]⟩).trans hk
  have hRank' : |(i:ℝ)-(((n+1-1)/2:ℕ):ℝ)| ≤ N^θ := by rw [← hMed]; exact hRank
  have hQuad : (j/N)^2 ≤ 1/N := by
    have hj' : |j/N| ≤ N^(θ-1) := by
      rw [abs_div,abs_of_pos hN,Real.rpow_sub hN,Real.rpow_one]
      exact div_le_div_of_nonneg_right hRank hN.le
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hj' 2).trans ?_
    rw [← Real.rpow_mul_natCast hN.le,one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by push_cast; linarith only [hθ₁])
  have hGrid : |lsyGOEClassicalLocation i-(j/N)/semicircleDensity 0| ≤ Cy*N^(ξ-1) := by
    have h := hYGrid i hRank'
    rw [← hMed] at h
    exact h.trans (by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hOne hCy.le)
  have hActual : |ascendingGOEEigenvalue w i-(j/N)/semicircleDensity 0| ≤ 2*Cz*N^(ξ-1) := by
    have h := hRig w hw i hRank'
    rw [← hMed] at h
    exact h.trans (by
      have h₁ := mul_le_mul_of_nonneg_left
        (add_le_add_left (hQuad.trans hOne) (N^(ξ-1))) hCz.le
      linarith only [h₁])
  refine ⟨?_,hGrid.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*Cz)) (Real.rpow_nonneg hN.le _))⟩
  refine (abs_sub_le _ ((j/N)/semicircleDensity 0) _).trans ?_
  rw [abs_sub_comm _ (lsyGOEClassicalLocation i)]
  unfold C
  linarith only [hGrid,hActual]

end LevyProbe
