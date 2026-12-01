module

public import Gaussian.NativeFreeDensityBounds
public import Gaussian.NearestClassicalRank
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Placing a physical classical quantile close to a fixed native bulk energy. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- `universalityperturbation2`: the first classical center in LSY v4
Section 7.1 can be chosen within `2/(N c)` of the fixed bulk energy from a
local lower bound `c` on the actual free density. -/
theorem exists_freeClassicalRank_near_energy {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    {s c E offset : ℝ} (hs : 0 < s) (hc : 0 < c) (hOff : offset ∈ Icc (0 : ℝ) 1)
    (hFloor : ∀ z ∈ Icc (E-2/((n : ℝ)*c)) (E+2/((n : ℝ)*c)), c ≤ freeDensity x s z) :
    ∃ i : Fin n,
      |sInf {u : ℝ | ((i : ℝ)+offset)/(n : ℝ) ≤ (∫ z in Iic u, freeDensity x s z)}-E| ≤
        2/((n : ℝ)*c) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let F (u : ℝ) := ∫ z in Iic u, freeDensity x s z
  let d := 2/((n : ℝ)*c)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hSlack : (n : ℝ)⁻¹ < c*d := by
    have hEq : c*d = 2/(n : ℝ) := by dsimp only [d]; field_simp [hc.ne', hN.ne']
    rw [hEq, ← one_div]
    exact div_lt_div_of_pos_right (by norm_num) hN
  have hMass := integral_freeDensity_eq_one hn x hs
  have hInt : Integrable (freeDensity x s) := by
    by_contra h
    rw [integral_undef h] at hMass
    exact zero_ne_one hMass
  have hPos (u : ℝ) : 0 ≤ freeDensity x s u := by
    rw [← im_stieltjesVector_freeBranchPoint_div_pi_eq_freeDensity hn x hs u, stieltjesVector_im]
    have hIm : 0 ≤ (freeBranchPoint (eigenvalue x) hs (u : ℂ)).im :=
      (freeBranchPoint_mem (eigenvalue x) hs (u : ℂ)).1.1
    exact div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => div_nonneg hIm (Complex.normSq_nonneg _))) Real.pi_pos.le
  have hRange (u : ℝ) : F u ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg hPos, ?_⟩
    exact (setIntegral_le_integral hInt (ae_of_all _ hPos)).trans_eq hMass
  have hMono : Monotone F := by
    dsimp only [F]
    simp_rw [← freeBranchCDF_eq_integral_Iic_freeDensity hn x hs]
    exact monotone_freeBranchCDF (eigenvalue x) hs
  have hSlope (u : ℝ) (hu : u ∈ Icc (E-d) (E+d)) (v : ℝ) (hv : v ∈ Icc (E-d) (E+d))
      (huv : u ≤ v) : c*(v-u) ≤ F v-F u := by
    have hBounds (z : ℝ) (hz : z ∈ Icc u v) : c ≤ freeDensity x s z :=
      hFloor z ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩
    have h := mul_sub_le_freeBranchCDF_sub_of_freeDensity_le hn x hs huv hBounds
    rw [freeBranchCDF_eq_integral_Iic_freeDensity hn x hs v,
      freeBranchCDF_eq_integral_Iic_freeDensity hn x hs u] at h
    exact h
  exact exists_classical_rank_near_energy_of_local_slope hn hMono hRange hOff hd hSlack hSlope

end LevyProbe
