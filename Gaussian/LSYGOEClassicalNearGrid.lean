module

public import Gaussian.LSYNativeClassicalPair
public import Gaussian.SemicircleCenterSpacing

/-! The exact GOE reference quantiles and native central lattice agree to quadratic order. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace LevyProbe

/-- Both parity conventions give physical GOE reference errors of
order one rank spacing on a central window with rank power at most one half. -/
theorem exists_eventually_lsyGOEClassicalLocation_flat_grid {θ : ℝ} (hθ : θ ≤ 1/2) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      let j := (i:ℝ)-(((n-1)/2:ℕ):ℝ)
      |j| ≤ (n:ℝ)^θ →
      |lsyGOEClassicalLocation i-(j/(n:ℝ))/semicircleDensity 0| ≤ C/(n:ℝ) := by
  let c := 1/(2*Real.pi)
  have hc : 0 < c := by unfold c; positivity
  have hSlope : c ≤ semicircleCumulativeMass 1-1/2 := by
    rw [← semicircleCumulativeMass_zero,semicircleCumulativeMass_sub_eq_intervalIntegral]
    have h := intervalIntegral.integral_mono_on (μ := volume) (show (0:ℝ) ≤ 1 by norm_num)
      (continuous_const.intervalIntegrable 0 1) (continuous_semicircleDensity_native.intervalIntegrable 0 1)
      (fun x (hx : x ∈ Icc 0 1) =>
        semicircleDensity_lower_of_abs_le_one (abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hx.1,hx.2⟩))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] using h
  have hLower : semicircleCumulativeMass (-1) ≤ 1/2-c := by
    rw [semicircleCumulativeMass_neg]
    linarith only [hSlope]
  have hNeg : 0 < 1-θ := by linarith only [hθ]
  have hLim := ((tendsto_rpow_neg_atTop hNeg).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_lt_const hc
  obtain ⟨C,hC,hGrid⟩ := exists_abs_sub_semicircleCenterGrid_le_of_rank_error
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hLim] with n hn hSmall
  intro i j hRange
  let N := (n:ℝ)
  let q := j/N
  let α := if Even n then (1:ℝ) else 1/2
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN := zero_lt_one.trans_le hN₁
  have hq : |q| ≤ N^(θ-1) := by
    dsimp only [q]
    rw [abs_div,abs_of_pos hN,Real.rpow_sub hN,Real.rpow_one]
    exact div_le_div_of_nonneg_right hRange hN.le
  have hq₀ : |q| < c := hq.trans_lt (by
    change N^(-(1-θ)) < c at hSmall
    rwa [show θ-1 = -(1-θ) by ring])
  have hRank : ((i:ℝ)+α)/N = 1/2+q := by
    have hMid : (((n-1)/2:ℕ)+α)/N = 1/2 := central_classical_rank_eq_one_half hn
    rw [← hMid]
    dsimp only [q,j]
    rw [← add_div]
    congr 1
    ring
  have hCDF : semicircleCumulativeMass (lsyGOEClassicalLocation i) = 1/2+q := by
    unfold lsyGOEClassicalLocation
    change semicircleCumulativeMass (classicalSpectralLocation semicircleCumulativeMass (((i:ℝ)+α)/N)) = _
    rw [hRank]
    apply cdf_classicalSpectralLocation continuous_semicircleCumulativeMass monotone_semicircleCumulativeMass
      (a := -1) (b := 1)
    · linarith only [hLower,hq₀,neg_le_abs q]
    · linarith only [hSlope,hq₀,le_abs_self q]
  have hAbs : |lsyGOEClassicalLocation i-q/semicircleDensity 0| ≤ C*(0+q^2) :=
    hGrid (e := 0) le_rfl (by norm_num) (by simpa only [zero_add] using hq₀)
      (by rw [hCDF,sub_self,abs_zero])
  have hSquare : q^2 ≤ 1/N := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hq 2).trans ?_
    rw [← Real.rpow_mul_natCast hN.le,one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by push_cast; linarith only [hθ])
  rw [zero_add] at hAbs
  exact hAbs.trans ((mul_le_mul_of_nonneg_left hSquare hC.le).trans_eq (by rw [mul_one_div]))

end LevyProbe
