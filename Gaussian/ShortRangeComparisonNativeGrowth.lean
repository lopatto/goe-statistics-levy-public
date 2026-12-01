module

public import Gaussian.ShortRangeComparisonUniformConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact comparison constants grow linearly with their Nash input.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The max of the Nash input and a fixed profile coefficient.
This is the common growth step for the signed drift and bracket. -/
private theorem max_peak_le_mul_of_growth
    {P peak L a : ℝ} (hL : 1 ≤ L) (ha : 0 ≤ a) (hPeak : peak ≤ P*L) :
    max (2*peak) a ≤ max (2*P) a*L := by
  rw [max_mul_of_nonneg (2*P) a (zero_le_one.trans hL)]
  exact max_le_max
    ((mul_le_mul_of_nonneg_left hPeak (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
    (le_mul_of_one_le_right ha hL)

/-- The signed drift's exact constants can be bounded by the same
growth factor as the Nash estimate, before taking the cube in (3.114). -/
theorem shortRangeComparison_drift_constants_le_of_peak_growth
    {ρlo ρhi mass P peak G : ℝ} (hρlo : 0 < ρlo) (hρhi : 0 ≤ ρhi)
    (hMass : 0 ≤ mass) (hG : 1 ≤ G) (hPeak : peak ≤ P*G) :
    let L := 2*(Real.pi+1)
    let base := Real.pi*ρlo
    let K (p : ℝ) (k : ℕ) := 4*(3*Real.exp L*((k.factorial:ℝ)/base^k))*
      max (2*p) (mass/(Real.pi*base))
    let J₀ := 18*Real.exp L*mass
    let J₂ := 108*Real.exp L*mass
    let B (p : ℝ) := 1+2*p+K p 0+K p 1+K p 2+1+ρhi*(J₀+J₀/base+J₂/base^2)
    let C (p : ℝ) := 1+B p+48*ρhi*B p+8*ρhi
    B peak ≤ B P*G ∧ C peak ≤ C P*G := by
  intro L base K J₀ J₂ B C
  have hBase : 0 < base := mul_pos Real.pi_pos hρlo
  have hK (k : ℕ) : K peak k ≤ K P k*G := by
    unfold K
    exact (mul_le_mul_of_nonneg_left
      (max_peak_le_mul_of_growth hG (by positivity : 0 ≤ mass/(Real.pi*base)) hPeak)
      (by positivity)).trans_eq (mul_assoc _ _ _).symm
  have hA : ρhi*(J₀+J₀/base+J₂/base^2) ≤ (ρhi*(J₀+J₀/base+J₂/base^2))*G :=
    le_mul_of_one_le_right (by unfold J₀ J₂; positivity) hG
  have h2 := mul_le_mul_of_nonneg_left hPeak (by norm_num : (0:ℝ) ≤ 2)
  have hB : B peak ≤ B P*G := by
    dsimp only [B]
    nlinarith only [hG,hA,h2,hK 0,hK 1,hK 2]
  refine ⟨hB,?_⟩
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 48*ρhi by positivity)
  have h4 := le_mul_of_one_le_right (show 0 ≤ 8*ρhi by positivity) hG
  dsimp only [C]
  nlinarith only [hB,h3,h4,hG]

/-- The exact shared bracket constant has the same growth as the
Nash bound; the far-profile and density bounds are kept fixed. -/
theorem shortRangeComparison_bracket_constant_le_of_peak_growth
    {ρlo ρhi mass L P peak E G : ℝ} (hρlo : 0 < ρlo) (hρhi : 0 ≤ ρhi)
    (hMass : 0 ≤ mass) (hE : 0 ≤ E) (hG : 1 ≤ G) (hPeak : peak ≤ P*G) :
    shortRangeComparisonKernelBracketConstant ρlo ρhi mass L peak E ≤
      shortRangeComparisonKernelBracketConstant ρlo ρhi mass L P E*G := by
  let base := Real.pi*ρlo
  have hBase : 0 < base := mul_pos Real.pi_pos hρlo
  let K (p : ℝ) (k : ℕ) := 4*(3*Real.exp L*((k.factorial:ℝ)/base^k))*
    max (2*p) (mass/(Real.pi*base))
  have hK (k : ℕ) : K peak k ≤ K P k*G := by
    unfold K
    exact (mul_le_mul_of_nonneg_left
      (max_peak_le_mul_of_growth hG (by positivity : 0 ≤ mass/(Real.pi*base)) hPeak)
      (by positivity)).trans_eq (mul_assoc _ _ _).symm
  let fixed := ρhi*(18*Real.exp L*(1/base)*mass)+E
  have hFix : fixed ≤ fixed*G := le_mul_of_one_le_right (by unfold fixed; positivity) hG
  have hP := mul_le_mul_of_nonneg_left hPeak (by norm_num : (0:ℝ) ≤ 2)
  change 1+2*peak+K peak 0+K peak 1+ρhi*(18*Real.exp L*(1/base)*mass)+E ≤
    (1+2*P+K P 0+K P 1+ρhi*(18*Real.exp L*(1/base)*mass)+E)*G
  dsimp only [fixed] at hFix
  nlinarith only [hG,hFix,hP,hK 0,hK 1]

end LevyProbe
