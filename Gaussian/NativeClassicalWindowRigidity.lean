module

public import Gaussian.NativeInitialRankBracketing
public import Gaussian.NativeCDFPowerRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! One simultaneous rigidity event for the known interior classical locations. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- `universalityperturbation2`: in the centered native chart, the actual
Gaussian flow has an arbitrary-power rigidity event for every label whose
classical location lies in the inner quarter of the window. -/
theorem eventually_exists_gaussianFrom_classical_window_rigidity_event {δ A ε D : ℝ}
    (hδ : 0 < δ) (hA : 1 < A) (hε : 0 < ε) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (r η₀ s : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r → RegularAt u 0 r η₀ 1 A →
      (n : ℝ)^δ*η₀ ≤ s → s ≤ (n : ℝ)^(-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∃ good : Set (UpperEntries n), MeasurableSet good ∧
        (gaussianFrom u s).real goodᶜ ≤ (n : ℝ)^(-D) ∧
        ∀ x ∈ good, ∀ i : Fin n, freeClassicalLocation u s i ∈ Icc (-r/4) (r/4) →
          |ascendingGOEEigenvalue x i-freeClassicalLocation u s i| ≤ (n : ℝ)^(ε-1) := by
  let ξ := min ε δ/4
  let c := (1/A)/Real.pi
  have hξ : 0 < ξ := div_pos (lt_min hε hδ) (by norm_num)
  have hξε : 2*ξ ≤ ε := by
    dsimp only [ξ]
    linarith only [min_le_left ε δ,hε]
  have hξδ : 2*ξ ≤ δ := by
    dsimp only [ξ]
    linarith only [min_le_right ε δ,hδ]
  have hc : 0 < c := by dsimp only [c]; positivity
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrowth := ((tendsto_rpow_atTop hξ).comp hCast).eventually_ge_atTop (2/c)
  have hSize := ((tendsto_rpow_atTop (show 0 < 2*δ by positivity)).comp hCast).eventually_ge_atTop (4 : ℝ)
  have hCdf := eventually_gaussianFrom_centered_native_absolute_cdf_le_rpow hδ hA hξ hD
  obtain ⟨_,_,hDensity⟩ := eventually_freeDensity_and_freeStieltjes_native_bounds hδ hA
  filter_upwards [hGrowth,hSize,hCdf,hDensity,eventually_ge_atTop (1 : ℕ)] with n hGrow_n hSize_n hCD_n hFree_n hn
  intro u r η₀ s hr hr₁ hη₀ hScale hReg hsLo hsHi hDiag
  let N : ℝ := n
  let a := N^(ξ-1)
  let R := N^(2*ξ-1)
  let μ := gaussianFrom u s
  let γ := freeClassicalLocation u s
  let bad : Set (UpperEntries n) := {x | ∃ i : Fin n, γ i ∈ Icc (-r/4) (r/4) ∧
    N^(ε-1) < |ascendingGOEEigenvalue x i-γ i|}
  let cdfBad : Set (UpperEntries n) := {x | ∃ E ∈ Icc (-r/2) (r/2),
    a < |empiricalSpectralCDF (ascendingGOEEigenvalue x) E-(∫ z in Iic E, freeDensity u s z)|}
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hNp : 0 < N := zero_lt_one.trans_le hN₁
  have hηPos := (Real.rpow_pos_of_pos hNp (δ-1)).trans_le hη₀
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hNp δ) hηPos).trans_le hsLo
  have hR : 0 < R := Real.rpow_pos_of_pos hNp _
  have ha : 0 < a := Real.rpow_pos_of_pos hNp _
  have hRη : R ≤ η₀ := (Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right hξδ 1)).trans hη₀
  have hFour : 4 ≤ N^(2*δ) := hSize_n
  have hRr : R ≤ r/4 := by
    have h := (mul_le_mul_of_nonneg_right hFour hR.le).trans
      ((mul_le_mul_of_nonneg_left hRη (Real.rpow_nonneg hNp.le _)).trans hScale.le)
    linarith only [h]
  have hREpsilon : R ≤ N^(ε-1) := Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right hξε 1)
  have hRRatio : R = N^ξ*a := by
    dsimp only [R,a]
    rw [← Real.rpow_add hNp,show ξ+(ξ-1) = 2*ξ-1 by ring]
  have hMargin : a < c*R := by
    have hGrow : 2/c ≤ N^ξ := hGrow_n
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hGrow) ha.le
    rw [hRRatio]
    nlinarith only [h,ha]
  have hSubset : bad ⊆ cdfBad := by
    intro x hx
    obtain ⟨i,hi,hFail⟩ := hx
    by_contra hMiss
    have hBand : Icc (γ i-R) (γ i+R) ⊆ Icc (-r/2) (r/2) := by
      intro E hE
      exact ⟨by linarith only [hi.1,hE.1,hRr],by linarith only [hi.2,hE.2,hRr]⟩
    have hLower (E : ℝ) (hE : E ∈ Icc (γ i-R) (γ i+R)) : c ≤ freeDensity u s E := by
      have hz := hFree_n u 0 r η₀ s hr hr₁ hη₀ hScale hReg hsLo hsHi hDiag E
        (by simpa only [zero_sub,zero_add,neg_div] using hBand hE)
      exact hz.1
    have hClose (E : ℝ) (hE : E ∈ Icc (γ i-R) (γ i+R)) :
        |empiricalSpectralCDF (ascendingGOEEigenvalue x) E-freeBranchCDF (eigenvalue u) hs (E : ℂ)| ≤ a := by
      rw [freeBranchCDF_eq_integral_Iic_freeDensity hn u hs E]
      by_contra! hh
      exact hMiss ⟨E,hBand hE,hh⟩
    have hRigidity := abs_ascendingGOEEigenvalue_sub_freeClassicalLocation_le_of_CDF
      hn u x hs i hR hMargin hLower hClose
    exact (not_lt_of_ge (hRigidity.trans hREpsilon)) hFail
  have hBad : MeasurableSet bad := by
    have hUnion : bad = ⋃ i : Fin n, {x : UpperEntries n | γ i ∈ Icc (-r/4) (r/4) ∧
        N^(ε-1) < |ascendingGOEEigenvalue x i-γ i|} := by
      ext x
      simp [bad]
    rw [hUnion]
    apply MeasurableSet.iUnion
    intro i
    by_cases h : γ i ∈ Icc (-r/4) (r/4)
    · simp only [h,true_and]
      have he : Measurable (fun x : UpperEntries n => ascendingGOEEigenvalue x i) :=
        ((continuous_apply i).comp (continuous_ascendingGOEEigenvalues n)).measurable
      exact measurableSet_lt measurable_const (he.sub_const (γ i)).abs
    · simp [h]
  refine ⟨badᶜ,hBad.compl,?_,?_⟩
  · rw [compl_compl]
    exact (measureReal_mono hSubset).trans (hCD_n u r η₀ s hr hr₁ hη₀ hScale hReg hsLo hsHi hDiag)
  · intro x hx i hi
    by_contra! h
    exact hx ⟨i,hi,h⟩

end LevyProbe
