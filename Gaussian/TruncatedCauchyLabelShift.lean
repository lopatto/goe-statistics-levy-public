module

public import Gaussian.TruncatedCauchyLabelDensity
public import Gaussian.CauchyGridMass
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-! Replacing row-dependent label weights by a common mesoscopic shift. -/

@[expose] public section

noncomputable section

open ProbabilityTheory Set
open scoped BigOperators NNReal Nat

namespace LevyProbe

/-- `universalityperturbation2`: shifting a row of the sampled label
profile by `x` changes the weighted sum by at most a density-only constant
times `W*|x|/time`. The amplitude may be signed and is bounded by `W`.
This is the replacement in LSY v4 (7.7)–(7.8), with the reference row at zero. -/
theorem exists_abs_truncatedCauchyLabelSmoothing_sub_center_le {density : ℝ≥0} (hDensity : 0 < density) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (time cutoff : ℝ≥0) (left mesh W : ℝ) (amplitude : Fin n → ℝ)
        (x : ℝ),
      0 < time → time ≤ cutoff → 0 ≤ mesh → mesh ≤ (time : ℝ) → 0 ≤ W →
      (∀ j, |amplitude j| ≤ W) →
      |mesh*(∑ j : Fin n, amplitude j * truncatedCauchyLabelDensity time density cutoff
          (x-flatParticleGrid left mesh j)) -
        mesh*(∑ j : Fin n, amplitude j * truncatedCauchyLabelDensity time density cutoff
          (flatParticleGrid left mesh j))| ≤ C*W*|x|/(time : ℝ) := by
  let a := Real.pi*(density : ℝ)^2
  let D := 3*Real.exp (2*(density : ℝ)*(Real.pi+1))*(1/a)*((a/Real.pi)*(1+(a^2)⁻¹))
  let C := 2*Real.pi*D
  have ha : 0 < a := by dsimp only [a]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro n time cutoff left mesh W amplitude x hTime hTimeCutoff hMesh hMeshTime hW hAmp
  let p := truncatedCauchyLabelDensity time density cutoff
  let g := flatParticleGrid (n := n) left mesh
  let f (y : ℝ) := mesh*(∑ j : Fin n, amplitude j * p (y-g j))
  have ht : 0 < (time : ℝ) := hTime
  have hCutoff := hTime.trans_le hTimeCutoff
  have hDiff : Differentiable ℝ p :=
    (contDiff_truncatedCauchyLabelDensity hTime hDensity hCutoff).differentiable (by simp)
  have hProfile (z : ℝ) : |deriv p z| ≤ (Real.pi*D/(time : ℝ))*cauchyPDFReal 0 time z := by
    have h := abs_iteratedDeriv_truncatedCauchyLabelDensity_le_time_profile hTime hDensity hTimeCutoff 1 z
    dsimp only at h
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, pow_one] at h
    change |deriv p z| ≤ (D/(time : ℝ))*(time : ℝ)/(z^2+(time : ℝ)^2) at h
    rw [div_mul_cancel₀ _ ht.ne'] at h
    refine h.trans_eq ?_
    rw [cauchyPDFReal_def, sub_zero]
    field_simp [Real.pi_ne_zero, ht.ne']
  have hPDFSymm (u v : ℝ) : cauchyPDFReal 0 time (u-v) = cauchyPDFReal 0 time (v-u) := by
    simp only [cauchyPDFReal_def, sub_zero, show (u-v)^2 = (v-u)^2 by ring]
  have hTerm (y : ℝ) (j : Fin n) : HasDerivAt (fun z => amplitude j*p (z-g j))
      (amplitude j*deriv p (y-g j)) y := by
    have h := ((hDiff (y-g j)).hasDerivAt.comp y ((hasDerivAt_id y).sub_const (g j))).const_mul (amplitude j)
    simpa only [Function.comp_def, id_eq, mul_one] using h
  have hF (y : ℝ) : HasDerivAt f (mesh*(∑ j : Fin n, amplitude j*deriv p (y-g j))) y := by
    have hSum : HasDerivAt (fun z => ∑ j : Fin n, amplitude j*p (z-g j))
        (∑ j : Fin n, amplitude j*deriv p (y-g j)) y := by
      apply HasDerivAt.fun_sum
      exact fun j _ => hTerm y j
    exact hSum.const_mul mesh
  have hUniform (y : ℝ) : |deriv f y| ≤ C*W/(time : ℝ) := by
    have hGrid := mesh_mul_sum_cauchyPDFReal_flat_le (n := n) hTime y left hMesh
    have hGrid' : mesh*(∑ j : Fin n, cauchyPDFReal 0 time (g j-y)) ≤ 2 := by
      refine hGrid.trans ?_
      linarith only [(div_le_one ht).mpr hMeshTime]
    rw [(hF y).deriv, abs_mul, abs_of_nonneg hMesh]
    calc
      _ ≤ mesh*(∑ j : Fin n, |amplitude j*deriv p (y-g j)|) :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hMesh
      _ ≤ mesh*(∑ j : Fin n, W*(Real.pi*D/(time : ℝ))*cauchyPDFReal 0 time (g j-y)) := by
        apply mul_le_mul_of_nonneg_left _ hMesh
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        have hp := hProfile (y-g j)
        rw [hPDFSymm] at hp
        exact (mul_le_mul (hAmp j) hp (abs_nonneg _) hW).trans_eq (by ring)
      _ = (W*(Real.pi*D/(time : ℝ)))*(mesh*(∑ j : Fin n, cauchyPDFReal 0 time (g j-y))) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ (W*(Real.pi*D/(time : ℝ)))*2 := mul_le_mul_of_nonneg_left hGrid' (by positivity)
      _ = _ := by dsimp only [C]; ring
  have hLipschitz := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
    (fun y _ => (hF y).differentiableAt)
    (fun y _ => by simpa only [Real.norm_eq_abs] using hUniform y)
    convex_univ (mem_univ (0 : ℝ)) (mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hLipschitz
  have hAtZero : f 0 = mesh*(∑ j : Fin n, amplitude j*p (g j)) := by
    simp only [f, zero_sub]
    apply congrArg (mesh* ·)
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (amplitude j* ·) (even_truncatedCauchyLabelDensity hTime hDensity hCutoff (g j))
  change |f x-mesh*(∑ j : Fin n, amplitude j*p (g j))| ≤ _
  rw [← hAtZero]
  exact hLipschitz.trans_eq (by ring)

end LevyProbe
