module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized energy budget on the actual zero-core-force path.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The perturbation coefficient from the signed drift contributes
the same energy scale `1/(s₁√(N s₀))` as the martingale bound. -/
theorem shortRangeComparison_integrated_drift_coefficient_le
    {N s₀ first clock width C densityFloor meshBudget driftBudget : ℝ}
    (hN : 0 < N) (_h₀ : 0 < s₀) (hFirst : 0 < first)
    (hClock : 0 < clock) (hFloor : 0 < densityFloor) (hLower : densityFloor ≤ clock)
    (hWidth₀ : 0 ≤ width) (hWidth : width ≤ meshBudget/N)
    (hMesh : 0 ≤ meshBudget) (hC : 0 ≤ C) (hDrift : C ≤ driftBudget) :
    (2*(C*(Real.sqrt (width/clock)/clock))*(Real.sqrt s₀)⁻¹)/first ≤
      (2*driftBudget*(Real.sqrt (meshBudget/densityFloor)/densityFloor))/(first*Real.sqrt (N*s₀)) := by
  have hWidthClock : width/clock ≤ (meshBudget/densityFloor)/N := by
    calc
      _ ≤ width/densityFloor := div_le_div_of_nonneg_left hWidth₀ hFloor hLower
      _ ≤ (meshBudget/N)/densityFloor := div_le_div_of_nonneg_right hWidth hFloor.le
      _ = _ := by ring
  have hWidthRoot := Real.sqrt_le_sqrt hWidthClock
  rw [Real.sqrt_div (by positivity : 0 ≤ meshBudget/densityFloor)] at hWidthRoot
  have hCoeff : Real.sqrt (width/clock)/clock ≤
      (Real.sqrt (meshBudget/densityFloor)/densityFloor)/Real.sqrt N := by
    calc
      _ ≤ Real.sqrt (width/clock)/densityFloor :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hFloor hLower
      _ ≤ (Real.sqrt (meshBudget/densityFloor)/Real.sqrt N)/densityFloor :=
        div_le_div_of_nonneg_right hWidthRoot hFloor.le
      _ = _ := by ring
  have hBudget : 0 ≤ driftBudget := hC.trans hDrift
  have hCS := mul_le_mul hDrift hCoeff (by positivity) hBudget
  have hMain := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCS (by norm_num : (0:ℝ) ≤ 2))
      (inv_nonneg.mpr (Real.sqrt_nonneg s₀))) hFirst.le
  refine hMain.trans_eq ?_
  rw [Real.sqrt_mul hN.le]
  simp only [div_eq_mul_inv,mul_inv]
  ring

/-- Combining the initial mean, drift, exterior tail and normalized
martingale thresholds gives the dissipative part of (3.160). -/
theorem shortRangeComparison_actual_dissipation_scale
    {N s₀ first mean drift exterior noise K : ℝ}
    (hN : 0 < N) (h₀ : 0 < s₀) (hFirst : 0 < first) (hK : 0 ≤ K)
    (hMean : mean ≤ (K/first)*((Real.sqrt (N*s₀))⁻¹+s₀/first))
    (hDrift : drift ≤ K/(first*Real.sqrt (N*s₀)))
    (hExterior : exterior ≤ K/(first*Real.sqrt (N*s₀)))
    (hNoise : noise ≤ K/(first*Real.sqrt (N*s₀))) :
    (2*mean+drift+exterior+noise)/(4/5:ℝ) ≤
      (7*K/first)*((Real.sqrt (N*s₀))⁻¹+s₀/first) := by
  let v := (Real.sqrt (N*s₀))⁻¹
  let r := s₀/first
  let C := K/first
  have hScale : K/(first*Real.sqrt (N*s₀)) = C*v := by
    unfold C v
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [hScale] at hDrift hExterior hNoise
  change mean ≤ C*(v+r) at hMean
  have hv : 0 ≤ C*v := by unfold C v; positivity
  have hr : 0 ≤ C*r := by unfold C r; positivity
  change (2*mean+drift+exterior+noise)/(4/5:ℝ) ≤ (7*K/first)*(v+r)
  rw [show 7*K/first = 7*C by unfold C; ring]
  exact (div_le_iff₀ (by norm_num)).mpr (by linarith only [hMean,hDrift,hExterior,hNoise,hv,hr])

end LevyProbe
