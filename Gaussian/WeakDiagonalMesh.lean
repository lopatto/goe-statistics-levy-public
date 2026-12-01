module

public import Gaussian.WeakDiagonalStep
public import Gaussian.CharacteristicVariation
public import Local.BulkSpectralVariation

/-! Descending mesh continuation for the weak Gaussian trace and diagonal estimates. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- Trace-to-characteristic error varies by at most twice the resolvent increment
at fixed energy. This is uniform in the random matrix. -/
theorem norm_deformedTraceError_sub_height_le {n : ℕ} (hn : 0 < n) (u y : UpperEntries n)
    {s E η η' : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hη' : 0 < η') :
    ‖(traceResolvent y E η-freeStieltjes u s E η)-
      (traceResolvent y E η'-freeStieltjes u s E η')‖ ≤ 2*|η-η'|/(η*η') := by
  have hArg : ‖((E : ℂ)+(η : ℂ)*Complex.I)-((E : ℂ)+(η' : ℂ)*Complex.I)‖ = |η-η'| := by
    rw [show ((E : ℂ)+(η : ℂ)*Complex.I)-((E : ℂ)+(η' : ℂ)*Complex.I) =
      ((η-η' : ℝ) : ℂ)*Complex.I by push_cast; ring, norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
  rw [show (traceResolvent y E η-freeStieltjes u s E η)-
      (traceResolvent y E η'-freeStieltjes u s E η') =
      (traceResolvent y E η-traceResolvent y E η')-
      (freeStieltjes u s E η-freeStieltjes u s E η') by ring]
  have hR := norm_traceResolvent_sub_spectral_le hn y E E η η' hη hη'
  have hG := norm_freeStieltjes_sub_spectral_le hn u hs E E η η' hη hη'
  rw [mul_comm Complex.I (η : ℂ),mul_comm Complex.I (η' : ℂ),hArg] at hR
  rw [hArg] at hG
  exact ((norm_sub_le _ _).trans (add_le_add hR hG)).trans_eq (by ring)

/-- One deterministic column implication. The good Schur event can be imposed
on the whole grid at once, so no independent success claims enter the descent. -/
theorem deformedDiagonal_mesh_of_schur_good {n : ℕ} (hn : 0 < n)
    (u y : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    (η : ℕ → ℝ) (M : ℕ) {s E c A b L : ℝ} (hs : 0 < s) (hc : 0 < c) (hb : 0 < b)
    (hL : 1 ≤ L) (hη : ∀ k ≤ M, 0 < η k) (hNη : ∀ k ≤ M, 1 ≤ (n : ℝ)*η k) :
    let d := fun i => symmetricFill u i i
    let m₀ := fun k => freeStieltjes u s E (η k)
    let w₀ := fun k => subordinatePoint u s E (η k)
    let m := fun k => traceResolvent y E (η k)
    let ρ := min (c/4) (b*c/4)
    let C := 4*(1+1/c)+200000*Real.sqrt (A+ρ+2)/c+2/c
    let ξ := fun k => C*L^2/Real.sqrt ((n : ℝ)*η k)
    (∀ k ≤ M, c ≤ (m₀ k).im ∧ (m₀ k).im ≤ A ∧ characteristicMass d s (w₀ k) ≤ 1 ∧
      b ≤ (characteristicSlope d s (w₀ k)).re ∧ ξ k ≤ 1/4 ∧ (8*A/b)*ξ k ≤ ρ/2) →
    (∀ k < M, 2*|η (k+1)-η k|/(η (k+1)*η k) ≤ ρ/2) →
    ‖m 0-m₀ 0‖ ≤ ρ →
    (∀ k ≤ M, ∀ i, ‖deformedDiagonalSchurError u y s i E (η k)‖ ≤
      deformedDiagonalSchurThreshold y s i E (η k) L) →
    ∀ k ≤ M, ‖m k-m₀ k‖ ≤ (8*A/b)*ξ k ∧
      ∀ i, ‖diagonalResolvent y i E (η k)-inversePole d (w₀ k) i‖ ≤
        (2*(8*A/(b*c)+1))*ξ k*(inversePole d (w₀ k) i).im := by
  intro d m₀ w₀ m ρ C ξ hParam hMesh hStart hGood k hk
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hNear (k : ℕ) (hk : k ≤ M) : ‖m k-m₀ k‖ ≤ ρ := by
    induction k with
    | zero => exact hStart
    | succ k ih =>
      have hkM : k < M := by omega
      obtain ⟨hl,hu,hMass,hSlope,hSmall,hRate⟩ := hParam k hkM.le
      have hPrev := (deformedDiagonal_step_of_schur_good hn u y hDiag
        hs (hη k hkM.le) hc hb hL (hNη k hkM.le)
        hl hu hMass hSlope (ih hkM.le) hSmall (hGood k hkM.le)).1
      have hV : ‖(m (k+1)-m₀ (k+1))-(m k-m₀ k)‖ ≤ ρ/2 := by
        refine (norm_deformedTraceError_sub_height_le hn u y hs.le (hη (k+1) hk)
          (hη k hkM.le)).trans (hMesh k hkM)
      calc
        _ = ‖((m (k+1)-m₀ (k+1))-(m k-m₀ k))+(m k-m₀ k)‖ := by congr 1; ring
        _ ≤ ρ/2+ρ/2 := (norm_add_le _ _).trans (add_le_add hV (hPrev.trans hRate))
        _ = _ := by ring
  obtain ⟨hl,hu,hMass,hSlope,hSmall,_⟩ := hParam k hk
  exact deformedDiagonal_step_of_schur_good hn u y hDiag hs (hη k hk) hc hb hL (hNη k hk)
    hl hu hMass hSlope (hNear k hk) hSmall (hGood k hk)

/-- A union over arbitrary finite spectral and site grids of the actual Gaussian
Schur-error events preserves a Gaussian-square tail. -/
theorem measureReal_deformedDiagonal_grid_schurFailure_le {n : ℕ} (u : UpperEntries n)
    (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s L : ℝ} (hs : 0 < s) (hL : 1 ≤ L) {J : Type*} [Fintype J]
    (E η : J → ℝ) (hη : ∀ j, 0 < η j) :
    (gaussianFrom u s).real {y | ∃ j i,
      deformedDiagonalSchurThreshold y s i (E j) (η j) L <
        ‖deformedDiagonalSchurError u y s i (E j) (η j)‖} ≤
      (Fintype.card J : ℝ)*(n : ℝ)*4*Real.exp (-L^2) := by
  classical
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := by
    unfold μ
    rw [← map_gaussianFromStandardUpper]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_gaussianFromStandardUpper u s).aemeasurable).2 inferInstance
  let S (j : J) (i : Fin n) := {y : UpperEntries n |
    deformedDiagonalSchurThreshold y s i (E j) (η j) L <
      ‖deformedDiagonalSchurError u y s i (E j) (η j)‖}
  have hEq : {y | ∃ j i, y ∈ S j i} = ⋃ j, ⋃ i, S j i := by
    ext y
    simp
  change μ.real {y | ∃ j i, y ∈ S j i} ≤ _
  rw [hEq]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ j, ∑ i, μ.real (S j i) :=
      Finset.sum_le_sum fun _ _ => measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : J, ∑ _i : Fin n, 4*Real.exp (-L^2) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
        measureReal_gaussianFrom_deformedDiagonalSchurError_le u hDiag i hs (E j) (η j) (hη j) L hL
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end LevyProbe
