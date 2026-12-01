module

public import Gaussian.SchurFluctuationAveragingHolder
public import Gaussian.SchurFluctuationAveragingMomentScale

/-! Reduce the sharp weighted high moment to bounds on individual mixed
deletions among a fixed number of sites. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace LevyProbe

/-- For `universalityperturbation2`, bounds on individual mixed deletion
moments among at most `2p` sites imply the sharp even moment of the weighted
Gaussian Schur sum. -/
theorem integral_norm_pow_weightedGaussianSchurPoleSum_le_of_mixedFactorMoments
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s : ℝ} (hs : 0 ≤ s) (E η : ℝ) (hη : 0 < η)
    (d : Fin n → ℝ) {z : ℂ} (hηz : η ≤ z.im) (hNη : 1 ≤ (n : ℝ)*η)
    {A B δ : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hTrace : (stieltjesVector d z).im ≤ A) (hδ : (Real.sqrt ((n : ℝ)*η))⁻¹ ≤ δ)
    {p : ℕ} (hp : 0 < p) :
    let μ := gaussianFrom u s
    let Z (i : Fin n) (conjugate : Bool) (M : Finset (Fin n)) (y : UpperEntries n) :=
      if conjugate then star (gaussianSchurFluctuation y s i M E η)
      else gaussianSchurFluctuation y s i M E η
    (∀ (i : Fin n) (S D : Finset (Fin n)) (conjugate : Bool),
      (S ∪ D).card ≤ 2*p → i ∉ S ∪ D → Disjoint S D →
      (∫ y, ‖maskAlternatingDifference (fun M => Z i conjugate M y) S D‖^(2*p) ∂μ) ≤
        (B * δ^D.card)^(2*p)) →
    (∫ y, ‖∑ i, ((inversePole d z i)^2 / (n : ℂ)) *
        gaussianSchurFluctuation y s i ∅ E η‖^(2*p) ∂μ) ≤
      (((2*p : ℕ) : ℝ) * ((2 : ℝ)^(2*p) * B) * (A * δ / z.im))^(2*p) := by
  intro μ Z hMixed
  apply integral_norm_pow_weightedGaussianSchurPoleSum_le_of_singletons hn u s E η hη
    d hηz hNη hA (show 0 ≤ (2 : ℝ)^(2*p) * B by positivity) hTrace hδ p
  intro f
  let I := Fin p ⊕ Fin p
  have hCard : Fintype.card I = 2*p := by simp [I,two_mul]
  have hm : 0 < Fintype.card I := by omega
  let U := ((Finset.univ.image f).filter fun q => siteMultiplicity f q = 1)
  let Q (a : I) := U.erase (f a)
  have hUCard : U.card ≤ 2*p := by
    have h := (Finset.card_le_card (Finset.filter_subset (fun q => siteMultiplicity f q = 1)
      (Finset.univ.image f))).trans (Finset.card_image_le.trans_eq Finset.card_univ)
    exact h.trans_eq hCard
  have h := norm_integral_prod_gaussianSchurFluctuation_le_of_mixedFactorMoments
    u hu hs E η hη hm f (fun _ => ∅) schurMomentConjugate hB hδ₀ hδ₁
  have hCap (a : I) (D : Finset (Fin n)) (hD : D ⊆ Q a) :
      (∫ y, ‖maskAlternatingDifference (fun M => Z (f a) (schurMomentConjugate a) M y)
        (∅ ∪ (Q a \ D)) D‖^Fintype.card I ∂μ) ≤ (B * δ^D.card)^Fintype.card I := by
    have hSet : (Q a \ D) ∪ D = Q a := Finset.sdiff_union_of_subset hD
    rw [hCard,Finset.empty_union]
    apply hMixed (f a) (Q a \ D) D (schurMomentConjugate a)
    · rw [hSet]
      exact (Finset.card_le_card (Finset.erase_subset _ _)).trans hUCard
    · rw [hSet]
      exact Finset.notMem_erase _ _
    · exact Finset.disjoint_left.mpr fun x hx hd => (Finset.mem_sdiff.mp hx).2 hd
  simpa only [hCard] using h hCap

end LevyProbe
