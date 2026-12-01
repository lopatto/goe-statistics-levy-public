module

public import Gaussian.ShortRangeOmittedNativeCells
public import Gaussian.ShortRangeIndexMaskBridges

/-! The omitted-force comparison with actual finite native quantiles and masks. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace LevyProbe

/-- LSY (3.61) on the actual retained rank mask. The quantile matching cells,
their cumulative probabilities, the two cut endpoints and the distant
empirical and reference gaps all follow from the original finite rank
positions inside a single classical interval. -/
theorem abs_shortRange_nativeOmittedForce_le
    {n left right k : ℕ} (hn : 0 < n) (hk : 0 < k) (v γ : Fin n → ℝ)
    (hV : Monotone v) (hΓ : Monotone γ) (a b i : Fin n)
    (hi : i.val ∈ Icc left right)
    (hLeft : a.val+k+1 ≤ i.val) (hRight : i.val+k ≤ b.val)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    {p G C Cgap R c D A₃ q ωℓ ωA ω₀ δ L err : ℝ}
    (hω : ωℓ ≤ ωA) (hω₀ : 0 ≤ ω₀) (hδ : 0 ≤ δ)
    (hG : 0 < G) (hC : 1 ≤ C) (hCgap : 0 < Cgap) (hR : 1 ≤ R) (hc : 0 < c)
    (hD : 0 ≤ D) (hA₃ : 0 ≤ A₃) (hL : 0 < L)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hρPos : ∀ x, 0 ≤ ρ x)
    (m m₀ : ℝ) :
    let N := (n:ℝ)
    let t₀ := N^ω₀/N
    let J := shortRangeIndexNeighbors (n:=n) left right k
    let l : Fin n := ⟨i.val-k,(Nat.sub_le _ _).trans_lt i.isLt⟩
    let r : Fin n := ⟨i.val+k,hRight.trans_lt b.isLt⟩
    let E := v i
    let E' := γ i
    let η := Real.sqrt (G/N)
    let st (F h : ℝ) := (F:ℂ)+(h:ℂ)*Complex.I
    (k:ℝ) ≤ N^ωℓ → q ≤ N^ωA →
    t₀ ≤ N^(-δ)*G^2 → N^ωℓ/(C*N) ≤ L → R/N ≤ L/2 →
    err ≤ G → err+C/N ≤ R/N → 2*L ≤ (k:ℝ)/(N*Cgap) →
    γ a+2*G ≤ E → E ≤ γ b-2*G →
    (∀ j : Fin n, a ≤ j → j ≤ b → μ.real (Iic (γ j)) = ((j.val:ℝ)+p)/N) →
    μ {γ l} = 0 →
    (∀ j : Fin n, a ≤ j → j ≤ b → |v j-γ j| ≤ err) →
    (∀ j j' : Fin n, a ≤ j → j ≤ b → a ≤ j' → j' ≤ b →
      |γ j-γ j'| ≤ (C/N)*(Nat.dist j.val j'.val:ℝ)) →
    (∀ j j' : Fin n, a ≤ j → j ≤ b → a ≤ j' → j' ≤ b →
      (Nat.dist j.val j'.val:ℝ) ≤ (N*Cgap)*|γ j-γ j'|) →
    ‖stieltjesVector v (st E η)-spectralMeasureStieltjes μ (st E η)‖ ≤ R/(N*η) →
    (spectralMeasureStieltjes μ (st E L)).im ≤ C →
    (spectralMeasureStieltjes μ (st E' L)).im ≤ C →
    (stieltjesVector v (st E G)).im ≤ C → (spectralMeasureStieltjes μ (st E G)).im ≤ C →
    (stieltjesVector v (st E η)).im ≤ C → (spectralMeasureStieltjes μ (st E η)).im ≤ C →
    ContinuousOn ρ (Icc (γ l) (γ r)) →
    (∀ x ∈ Icc (γ l) (γ r), c ≤ ρ x ∧ ρ x ≤ C ∧ |ρ x-ρ E'| ≤ (D/t₀)*|x-E'|) →
    μ.restrict (Icc (γ l) (γ r)) =
      (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict (Icc (γ l) (γ r)) →
    Tendsto (fun h : ℝ => (spectralMeasureStieltjes μ (st E' h)).re) (𝓝[>] 0) (𝓝 m) →
    |m₀-m| ≤ A₃*(q/(N*t₀)) →
    |N⁻¹*∑ j ∈ Finset.univ \ J i, (v i-v j)⁻¹+m₀| ≤
      (9*C^2+6*C+1+A₃+2*D*(1+C/c)/c)*R*(N^ωA/N^ω₀+(N^ωℓ)⁻¹+(Real.sqrt (N*G))⁻¹) := by
  intro N t₀ J l r E E' η st hkℓ hq hTime hScale hSmall hErrG hErr hCut hELeft hERight
    hCDF hNull hRigid hUpper hLower hTrace hPoisson₁ hPoisson₂ hEmpG hRefG hEmpη hRefη
    hCont hDensity hRep hBoundary hRate
  have hN : 0 < N := by change (0:ℝ) < n; exact_mod_cast hn
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have haI : a ≤ i := by change a.val ≤ i.val; omega
  have hiB : i ≤ b := by change i.val ≤ b.val; omega
  have hla : a ≤ l := by change a.val ≤ i.val-k; omega
  have hlI : l ≤ i := Nat.sub_le _ _
  have hir : i ≤ r := Nat.le_add_right _ _
  have hrB : r ≤ b := hRight
  have hdiL : Nat.dist i.val l.val = k := by
    rw [Nat.dist_eq_sub_of_le_right hlI]
    dsimp only [l]
    omega
  have hdiR : Nat.dist r.val i.val = k := by
    rw [Nat.dist_eq_sub_of_le_right hir]
    dsimp only [r]
    omega
  have hSepL : 2*L ≤ γ i-γ l := by
    have hD' := hLower i l haI hiB hla (hlI.trans hiB)
    rw [hdiL,abs_of_nonneg (sub_nonneg.mpr (hΓ hlI))] at hD'
    exact hCut.trans ((div_le_iff₀ (mul_pos hN hCgap)).2 (by simpa only [mul_comm] using hD'))
  have hSepR : 2*L ≤ γ r-γ i := by
    have hD' := hLower r i (haI.trans hir) hrB haI hiB
    rw [hdiR,abs_of_nonneg (sub_nonneg.mpr (hΓ hir))] at hD'
    exact hCut.trans ((div_le_iff₀ (mul_pos hN hCgap)).2 (by simpa only [mul_comm] using hD'))
  have hΓI : shortRangeIntegerClassicalGrid hn γ (i.val:ℤ) = γ i := shortRangeIntegerClassicalGrid_apply hn γ i
  have hΓL : shortRangeIntegerClassicalGrid hn γ ((i.val:ℤ)-(k:ℤ)) = γ l := by
    have hEq : (i.val:ℤ)-(k:ℤ) = (l.val:ℤ) := by dsimp only [l]; omega
    rw [hEq]
    exact shortRangeIntegerClassicalGrid_apply hn γ l
  have hΓR : shortRangeIntegerClassicalGrid hn γ ((i.val:ℤ)+(k:ℤ)) = γ r := by
    have hEq : (i.val:ℤ)+(k:ℤ) = (r.val:ℤ) := by dsimp only [r]; push_cast; rfl
    rw [hEq]
    exact shortRangeIntegerClassicalGrid_apply hn γ r
  have hΓA : shortRangeIntegerClassicalGrid hn γ (a.val:ℤ) = γ a := shortRangeIntegerClassicalGrid_apply hn γ a
  have hΓB : shortRangeIntegerClassicalGrid hn γ (b.val:ℤ) = γ b := shortRangeIntegerClassicalGrid_apply hn γ b
  obtain ⟨hFar,hFarRef⟩ :=
    shortRange_omitted_far_separation_of_outer_ranks v γ hV a b hG.le hErrG
      (hRigid a le_rfl (haI.trans hiB)) (hRigid b (haI.trans hiB) le_rfl) hELeft hERight
  have hCells := shortRange_omitted_matchingCell_bounds hn v γ a b hRigid hUpper
  have hMove : |E-E'| ≤ R/N := (hRigid i haI hiB).trans
    ((le_add_of_nonneg_right (div_nonneg hC₀.le hN.le)).trans hErr)
  have hCDF' := shortRange_integerGrid_cumulative hn γ μ a b p hCDF
  have hLeft' : (a.val:ℤ) ≤ (i.val:ℤ)-(k:ℤ)-1 := by omega
  have hRight' : (i.val:ℤ)+(k:ℤ) ≤ (b.val:ℤ) := by omega
  refine abs_shortRangeMaskedOmittedForce_le_of_referenceProfile J v i hk
    (mem_shortRangeIndexNeighbors_of_bulk hi) μ (monotone_shortRangeIntegerClassicalGrid hn hΓ)
    (Int.natCast_nonneg _) (by exact_mod_cast b.isLt) (p:=p/N)
    hω hω₀ hδ hG hC hR hc hD hA₃ hL hρ hρPos m m₀ hLeft' hRight'
    hkℓ hq hTime hScale hSmall hCDF' (by simpa only [hΓL] using hNull) hCells hErr ?_ ?_ ?_ hFar
    (by simpa only [hΓA,hΓB] using hFarRef)
    ?_ hPoisson₁ ?_ hEmpG hRefG hEmpη hRefη ?_ ?_ ?_ ?_ ?_
  · simpa only [hΓI] using hMove
  · simpa only [hΓI,hΓL] using hSepL
  · simpa only [hΓI,hΓR] using hSepR
  · exact hTrace
  · simpa only [hΓI] using hPoisson₂
  · simpa only [hΓL,hΓR] using hCont
  · simpa only [hΓI,hΓL,hΓR] using hDensity
  · simpa only [hΓL,hΓR] using hRep
  · simpa only [hΓI] using hBoundary
  · exact hRate

end LevyProbe
