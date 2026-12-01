module

public import Comparison.SiteDerivativeIntegral
public import Comparison.SiteComparisonRates

/-! The absolute conditional derivative bound after summing the site estimates. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The conditional derivative has the manuscript rate once the three
one-site contributions have the corresponding absolute expectation bounds. -/
theorem abs_conditionalGreenDerivative_of_siteBounds {α : ℝ} {n m : ℕ} (hα : α ∈ Ioo 0 2)
    (hn : 0 < n) (p : Cutoffs α) (law : EntryLaw α) (label : UpperIndex n → Bool)
    (hp : 0 < jointWithGOE law n (labelClass p label))
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n) (hη : ∀ a, 0 < η a)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    {C K L T : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (htUpper : gaussianTime p law n ≤ C * (n : ℝ)^((α-2)*p.ν))
    (hcount : (symmetricLabelCount label : ℝ) ≤ (n : ℝ)^(1+α*p.ρ+comparisonEpsilon p)) :
    let μ := conditionalLabelLaw p law label
    let N := (n : ℝ)
    let ε := comparisonEpsilon p
    let t := gaussianTime p law n
    let ordinary := N^(8*ε)*(N^(p.ν*(α-4)-1)+(t/N)^2+(t/N)*N^(p.ρ*(α-2)-1))
    let exceptional := N^(4*ε)*(t/N)
    (∀ k : UpperIndex n,
      |∫ xw, siteNormalizedVelocity p law γ xw k *
        deriv (F ∘ projectedSiteCoordinates (removedSiteStart p law γ xw k) k E η proj i j)
          (siteGamma p law γ xw k) ∂μ| ≤
        K*(ordinary*L + exceptional*L*(if label k = true ∨ k.1.1 = k.1.2 then 1 else 0) + T)) →
    |∫ xw, ∑ a, coordinateDerivative F (fun _ : Fin 1 => a) (greenCoordinates p law E η proj i j γ xw) *
      greenCoordinateVelocities p law E η proj i j γ xw a ∂μ| ≤
      (K*(2*(1+C^2+2*C)*N^(-comparisonRate p)*L + N^2*T)) / Real.sqrt (1-γ^2) := by
  intro μ N ε t ordinary exceptional hsite
  let f (k : UpperIndex n) := ∫ xw, siteNormalizedVelocity p law γ xw k *
    deriv (F ∘ projectedSiteCoordinates (removedSiteStart p law γ xw k) k E η proj i j)
      (siteGamma p law γ xw k) ∂μ
  have hγ' : γ ∈ Ioo (-1 : ℝ) 1 := ⟨(by norm_num : (-1:ℝ) < 0).trans hγ.1,hγ.2⟩
  have hScale := scaled_deriv_conditionalGreenObservable_eq_sum_integral_sites
    hn p law label hp E η proj i j hγ' hη hF
  rw [(hasDerivAt_conditionalGreenObservable hn p law label hp E η proj i j hη hF hγ').deriv] at hScale
  have hSq : 0 < 1-γ^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hγ.2) (show 0 < 1+γ by linarith [hγ.1])]
  have hds := Real.sqrt_pos.mpr hSq
  rw [le_div_iff₀ hds, mul_comm, ← abs_of_pos hds, ← abs_mul, hScale]
  exact abs_sum_siteComparison_le hα p hn (gaussianTime_nonneg p law n) hC htUpper label hcount f hK hL hT hsite

end LevyProbe
