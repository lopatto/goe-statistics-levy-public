module

public import Gaussian.ShortRangeExteriorForceCorridor
public import Gaussian.ShortRangeOmittedBulkGeometry
public import Gaussian.CanonicalMixedBulkPoisson
import Mathlib.Tactic.FieldSimp

/-! The original all-height law controls the physical exterior forcing. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory

namespace LevyProbe

/-- The native exterior signal has the source logarithmic bound in the
physical bulk and an inverse-gap bound on every row. The shifted empirical
energies lie in the original trace rectangle by canonical rigidity. -/
theorem shortRange_nativeExterior_bounds
    {n left right k outerLeft outerRight : ℕ} {T : ℝ}
    (hN : 2 ≤ (n:ℝ)) (hLR : left ≤ right) (hLeft : outerLeft+k ≤ left)
    (hRight : right+k ≤ outerRight) (hk : 0 < k) (ext : Finset (Fin n))
    (Z : DysonWindowPath n T) (hZ : ∀ t, StrictMono (Z t))
    (m : C(Icc (0:ℝ) T,ℝ)) (t : Icc (0:ℝ) T) (γ : Fin n → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {E rho t₀ c D b V P ρ₀ Cgap err R B traceLeft traceRight low high : ℝ}
    (hBulk : CanonicalMixedBulkWindow μ E rho T t₀ c D b V P ρ₀)
    (hGap : 0 < Cgap) (hV : 0 ≤ V) (hB : 0 ≤ B) (hErr : err ≤ rho)
    (hTraceLeft : traceLeft ≤ E-2*rho) (hTraceRight : E+2*rho ≤ traceRight)
    (hTop : 1 ≤ high) (hRate : |m t| ≤ B*Real.log (n:ℝ))
    (hPositions : ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → γ i ∈ Icc (E-rho) (E+rho))
    (hRigid : ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |Z t i-γ i| ≤ err)
    (hSpacing : ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight →
      j.val ∈ Icc outerLeft outerRight → (Nat.dist i.val j.val:ℝ) ≤ ((n:ℝ)*Cgap)*|γ i-γ j|) :
    let N := (n:ℝ)
    let mesh := 1/(Cgap*N)
    let h := mesh*(k:ℝ)/2
    let J := shortRangeIndexNeighbors (n:=n) left right k
    let F := shortRangeExteriorForcePath J ext N Z m
    let z (e y : ℝ) := (e:ℂ)+(y:ℂ)*Complex.I
    h ≤ 1 → low ≤ h → 4*err ≤ mesh*(k:ℝ) → R ≤ N*h → N⁻¹ ≤ h →
    (∀ e ∈ Icc traceLeft traceRight, ∀ y ∈ Icc low high,
      ‖stieltjesVector (Z t) (z e y)-freeSpectralMeasureStieltjes μ t.val (z e y)‖ ≤ R/(N*y)) →
    (∀ i : Fin n, |F t i| ≤ N+B*Real.log N) ∧
    (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight →
      |F t i| ≤ ((4+4*(V+1))/Real.log 2+10*(V+1)+B)*Real.log N) := by
  intro N mesh h J F z hh₁ hLow hError hSize hCut hTrace
  have hNpos : 0 < N := (by norm_num : (0:ℝ) < 2).trans_le hN
  have hMesh : 0 < mesh := by dsimp only [mesh]; positivity
  have hkReal : (0:ℝ) < k := by exact_mod_cast hk
  have hh : 0 < h := by dsimp only [h]; positivity
  have hSpacing' (i j : Fin n) (hi : i.val ∈ Icc outerLeft outerRight)
      (hj : j.val ∈ Icc outerLeft outerRight) :
      mesh*(Nat.dist i.val j.val:ℝ) ≤ |γ i-γ j| := by
    dsimp only [mesh]
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (mul_pos hGap hNpos)).mpr
    rw [mul_comm Cgap N,mul_comm |γ i-γ j| (N*Cgap)]
    exact hSpacing i j hi hj
  have hReg (i : Fin n) (hi : i.val ∈ Icc outerLeft outerRight) (y : ℝ) (hy : y ∈ Icc h 1) :
      (spectralMeasureStieltjes (freeSpectralMeasureLaw μ t.val) (z (Z t i) y)).im ≤ V ∧
      ‖stieltjesVector (Z t) (z (Z t i) y)-
        spectralMeasureStieltjes (freeSpectralMeasureLaw μ t.val) (z (Z t i) y)‖ ≤ R/(N*y) := by
    obtain ⟨hEnergy,hTraceE⟩ := shortRange_native_rigid_energy_mem
      (hPositions i hi) (hRigid i hi) hErr hTraceLeft hTraceRight
    have hyPos : 0 < y := hh.trans_le hy.1
    have hz : 0 < (z (Z t i) y).im := by simpa [z, Complex.mul_im] using hyPos
    rw [freeSpectralMeasureLaw_stieltjes μ t.property.1 hz]
    refine ⟨canonicalMixedBulkWindow_im_stieltjes_le μ hBulk t.property hz ?_,
      hTrace (Z t i) hTraceE y ⟨hLow.trans hy.1,hy.2.trans hTop⟩⟩
    have hReal : (z (Z t i) y).re = Z t i := by simp [z,Complex.mul_re]
    rw [hReal]
    exact hEnergy
  obtain ⟨hGlobal,hLocal⟩ := shortRange_exteriorForce_bounds_of_classical_corridor
    hLR hLeft hRight hk ext Z hZ m t γ (freeSpectralMeasureLaw μ t.val)
    hMesh hV hError hRigid hSpacing' hRate hh₁ hSize hReg
  have hInv : h⁻¹ ≤ N := by
    simpa only [inv_inv] using (inv_le_inv₀ hh (inv_pos.mpr hNpos)).mpr hCut
  refine ⟨fun i => (hGlobal i).trans (add_le_add hInv le_rfl),fun i hi => (hLocal i hi).trans ?_⟩
  have hExp : N^(-(1:ℝ)) ≤ h := by simpa only [Real.rpow_neg_one] using hCut
  simpa only [mul_one,add_assoc] using shortRange_exterior_log_budget hN
    (show 0 ≤ V+1 by linarith only [hV]) hB hh hExp (le_refl (B*Real.log N))

end LevyProbe
