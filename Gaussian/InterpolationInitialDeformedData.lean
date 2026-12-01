module

public import Gaussian.DeformedStartPoissonAnchors
public import Gaussian.NativeInitialClassicalRigidity
public import Gaussian.FiniteVectorSpectralMeasure
import Gaussian.SpectralVectorContinuity
import Gaussian.PoissonHeightComparisons
import Gaussian.SpectralMeasureComparison

/-! The actual deformed starting spectrum supplies all broad interpolation anchors. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- A finite rank-selected eigenvalue comparison is a Borel matrix event. -/
theorem measurableSet_ascendingGOEEigenvalue_rank_close
    {n : ℕ} (I : Set (Fin n)) (v : Fin n → ℝ) (b : ℝ) :
    MeasurableSet {x : UpperEntries n | ∀ i ∈ I, |ascendingGOEEigenvalue x i-v i| ≤ b} := by
  classical
  let S (i : Fin n) := {x : UpperEntries n | i ∈ I → |ascendingGOEEigenvalue x i-v i| ≤ b}
  have he : {x : UpperEntries n | ∀ i ∈ I, |ascendingGOEEigenvalue x i-v i| ≤ b} = ⋂ i, S i := by
    ext x
    simp only [S,mem_ofPred_eq,mem_iInter]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ I
  · have hM := measurableSet_le
      (((continuous_apply i).comp (continuous_ascendingGOEEigenvalues n)).sub (continuous_const (y := v i))).abs.measurable
      (measurable_const (a := b))
    change MeasurableSet {X : UpperEntries n | |ascendingGOEEigenvalue X i-v i| ≤ b} at hM
    simpa only [S,hi,true_implies] using hM
  · simp [S,hi]

/-- Initial rank matching and Weyl perturbation hold on a single Borel
set of actual deformed Gaussian matrices, under the original source scales. -/
theorem eventually_exists_gaussianFrom_initialDeformedData
    {δ A q β D : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hq : 0 < q) (hq₁ : q < 1)
    (hβ : 0 < β) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (G g t₀ : ℝ),
      0 < G → G ≤ 1 → (n : ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      (n : ℝ)^δ*g ≤ t₀ → t₀ ≤ (n : ℝ)^(-δ)*G^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∃ good : Set (UpperEntries n), MeasurableSet good ∧
        (gaussianFrom u t₀).real goodᶜ ≤ (n : ℝ)^(-D) ∧
        ∀ X ∈ good,
          (∀ i, |ascendingGOEEigenvalue X i-ascendingGOEEigenvalue u i| ≤ 3*Real.sqrt t₀) ∧
          (∀ i, freeClassicalLocation u t₀ i ∈ Icc (-(q*G)) (q*G) →
            |ascendingGOEEigenvalue X i-freeClassicalLocation u t₀ i| ≤ (n : ℝ)^(β-1)) := by
  let Q := D+1
  have hQ : 0 ≤ Q := by unfold Q; positivity
  filter_upwards [eventually_gaussianFrom_weyl_displacement_arbitraryPowerTail hQ,
    eventually_gaussianFrom_classical_bulk_rigidity_arbitraryPowerTail hδ hA hq hq₁ hβ hQ,
    eventually_ge_atTop (2 : ℕ)] with n hWeyl hRanks hn
  intro u G g t₀ hG hG₁ hg hReg ht₀ ht₁ hDiag
  let N : ℝ := n
  have hN₂ : 2 ≤ N := by unfold N; exact_mod_cast hn
  have hN : 0 < N := by linarith only [hN₂]
  have hg₀ : 0 < g := (Real.rpow_pos_of_pos hN _).trans_le hg
  have ht : 0 < t₀ := (mul_pos (Real.rpow_pos_of_pos hN _) hg₀).trans_le ht₀
  let I := {i : Fin n | freeClassicalLocation u t₀ i ∈ Icc (-(q*G)) (q*G)}
  let good₀ := {X | ∀ i ∈ (univ : Set (Fin n)),
    |ascendingGOEEigenvalue X i-ascendingGOEEigenvalue u i| ≤ 3*Real.sqrt t₀}
  let good₁ := {X | ∀ i ∈ I,
    |ascendingGOEEigenvalue X i-freeClassicalLocation u t₀ i| ≤ N^(β-1)}
  let μ := gaussianFrom u t₀
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t₀
  have hB₀ : μ.real good₀ᶜ ≤ N^(-Q) := by
    refine (measureReal_mono ?_).trans (hWeyl u ht)
    intro X hX
    change ¬ (∀ i ∈ univ, |ascendingGOEEigenvalue X i-ascendingGOEEigenvalue u i| ≤ 3*Real.sqrt t₀) at hX
    push_neg at hX
    obtain ⟨i,_,hi⟩ := hX
    exact ⟨i,hi.le⟩
  have hB₁ : μ.real good₁ᶜ ≤ N^(-Q) := by
    refine (measureReal_mono ?_).trans (hRanks u G g t₀ hG hG₁ hg hReg ht₀ ht₁ hDiag)
    intro X hX
    change ¬ (∀ i ∈ I, |ascendingGOEEigenvalue X i-freeClassicalLocation u t₀ i| ≤ N^(β-1)) at hX
    push_neg at hX
    obtain ⟨i,hi,hFail⟩ := hX
    exact ⟨i,hi,hFail.le⟩
  refine ⟨good₀∩good₁,(measurableSet_ascendingGOEEigenvalue_rank_close _ _ _).inter
    (measurableSet_ascendingGOEEigenvalue_rank_close _ _ _),?_,?_⟩
  · rw [compl_inter]
    refine (measureReal_union_le _ _).trans ((add_le_add hB₀ hB₁).trans ?_)
    rw [show -Q = -D-1 by unfold Q; ring,Real.rpow_sub hN,Real.rpow_one,← add_div,div_le_iff₀ hN]
    linarith only [mul_le_mul_of_nonneg_right hN₂ (show 0 ≤ N^(-D) by positivity)]
  · exact fun X hX => ⟨fun i => hX.1 i (mem_univ _),fun i hi => hX.2 i hi⟩

/-- The Weyl displacement and original cap-ten input bounds give
a broad upper Poisson anchor at every larger height and a lower anchor to eleven. -/
theorem initialDeformedData_centerPoisson_bounds
    {n : ℕ} (hn : 0 < n) (u X : UpperEntries n) {G g A t₀ : ℝ}
    (hG : 0 < G) (hG₁ : G ≤ 1) (hg : g ≤ G) (hA : 1 < A) (hReg : RegularAt u 0 G g 10 A)
    (hWeyl : ∀ i, |ascendingGOEEigenvalue X i-ascendingGOEEigenvalue u i| ≤ 3*Real.sqrt t₀)
    (hSmall : 3*Real.sqrt t₀ ≤ G/4) :
    (∀ η ≥ G, (stieltjesVector (ascendingGOEEigenvalue X) ⟨0,η⟩).im ≤ 2*A) ∧
    (∀ η ∈ Icc G 11, 1/(3*A) ≤ (stieltjesVector (ascendingGOEEigenvalue X) ⟨0,η⟩).im) := by
  let v := ascendingGOEEigenvalue X
  let d := ascendingGOEEigenvalue u
  let μ := finiteVectorSpectralMeasure v
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_finiteVectorSpectralMeasure hn v
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hR (η : ℝ) (hη : η ∈ Icc G 10) :
      1/(2*A) ≤ (stieltjesVector v ⟨0,η⟩).im ∧ (stieltjesVector v ⟨0,η⟩).im ≤ 2*A := by
    have hPos := hG.trans_le hη.1
    have hIn := hReg.2.2 0 η ⟨⟨by linarith only [hG],by linarith only [hG]⟩,hPos,
      hg.trans hη.1,hη.2⟩
    rw [traceResolvent_eq_stieltjesVector_ascendingGOEEigenvalue u 0 η] at hIn
    have hz : (((0 : ℝ) : ℂ)+(η : ℂ)*Complex.I) = ⟨0,η⟩ := by
      apply Complex.ext <;> simp [Complex.mul_im,Complex.mul_re]
    rw [hz] at hIn
    have hComp := im_stieltjesVector_compare_of_pole_displacement (z := ⟨0,η⟩) hPos
      (by positivity) (hSmall.trans (div_le_div_of_nonneg_right hη.1 (by norm_num))) hWeyl
    have hLow : 1/(2*A) ≤ (stieltjesVector d ⟨0,η⟩).im/2 := by
      simpa only [d,div_div,mul_comm A 2] using div_le_div_of_nonneg_right hIn.1.le (by norm_num : 0 ≤ (2 : ℝ))
    exact ⟨hLow.trans hComp.1,hComp.2.trans (mul_le_mul_of_nonneg_left hIn.2 (by norm_num))⟩
  constructor
  · intro η hη
    by_cases hCape : η ≤ 10
    · exact (hR η ⟨hη,hCape⟩).2
    · have hPos := hG.trans_le hη
      have hOne : (⟨0,η⟩ : ℂ).im⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [lt_of_not_ge hCape])
      have hN := norm_spectralMeasureStieltjes_le_inv_height μ (z := ⟨0,η⟩) hPos
      rw [spectralMeasureStieltjes_finiteVector_eq_stieltjesVector] at hN
      exact ((Complex.im_le_norm _).trans (hN.trans hOne)).trans (by linarith only [hA])
  · intro η hη
    by_cases hCap : η ≤ 10
    · have hC : 1/(3*A) ≤ 1/(2*A) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hA₀])
      exact hC.trans (hR η ⟨hη.1,hCap⟩).1
    · have hAt := (hR 10 ⟨hG₁.trans (by norm_num),le_rfl⟩).1
      have hCmp := im_spectralMeasureStieltjes_le_height_ratio μ (by norm_num : (0 : ℝ) < 10) (le_of_not_ge hCap) 0
      rw [spectralMeasureStieltjes_finiteVector_eq_stieltjesVector,spectralMeasureStieltjes_finiteVector_eq_stieltjesVector] at hCmp
      have hNonneg : 0 ≤ (stieltjesVector v ⟨0,η⟩).im := by
        rw [← spectralMeasureStieltjes_finiteVector_eq_stieltjesVector]
        exact (spectralMeasureStieltjes_im_pos μ (z := ⟨0,η⟩) (hG.trans_le hη.1)).le
      have hB := (hAt.trans hCmp).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hη.2 (by norm_num)) hNonneg)
      have he : 1/(3*A) ≤ (1/(2*A))/(11/10) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hA₀])
      exact he.trans ((div_le_iff₀ (by norm_num : 0 < (11/10 : ℝ))).2 (by simpa only [mul_comm] using hB))

end LevyProbe
