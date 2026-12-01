module

public import Gaussian.ShortRangeExponentialMaskRow
public import Gaussian.ShortRangeWeightedRepulsionSplit

/-! The geometric and force conditions give the row bounds in LSY (4.18) and (4.21). -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- The actual enlarged cutoff and shortened drift supply all the pointwise weighted
coefficients on the rigidity band. The short drift radius is allowed to be strictly
smaller than the kernel and particle evolution radii. -/
theorem shortRange_finiteSpeed_pointwise_bounds {n left right localRadius rateRadius driftRadius
    outerLeft outerRight : ℕ} (hLocal : localRadius ≤ rateRadius) (hR : rateRadius ≤ driftRadius)
    (x reference F : Fin n → ℝ) (hOrder : Monotone x) (l r : Fin n)
    (hl : left ≤ l.val) (hr : r.val ≤ right)
    (hlOuter : outerLeft+rateRadius ≤ l.val) (hrOuter : r.val+rateRadius ≤ outerRight)
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (hψ₁ : ∀ y, |deriv ψ y| ≤ 1)
    {a b u v S E N ν A H θ : ℝ} (hN : 0 < N) (hν : 0 ≤ ν) (hS : 0 ≤ S)
    (hA : 0 < A) (hH : 0 ≤ H) (hSmall : ν*(S*(rateRadius:ℝ)+2*E)/2 ≤ 1)
    (hLeft : ∀ y ≤ a, ψ y = u) (hRight : ∀ y ≥ b, ψ y = v)
    (hXL : x l < a) (hXR : b < x r)
    (hRigid : ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |x i-reference i| ≤ E)
    (hRef : ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
      |reference i-reference j| ≤ S*(Nat.dist i.val j.val:ℝ))
    (hForce : ∀ i : Fin n, l < i → i < r → |F i-θ| ≤ H)
    (hFar : ∀ i : Fin n, l < i → i < r →
      ∀ j ∈ shortRangeIndexNeighbors left right driftRadius i \ shortRangeLocalBand localRadius i,
      (Nat.dist i.val j.val:ℝ)/A ≤ N*|x i-x j|) :
    let rate := shortRangeIndexRate left right rateRadius N⁻¹ x
    let c (i j : Fin n) : ℝ := if j ∈ shortRangeLocalBand localRadius i then 1 else 0
    let remaining (i : Fin n) :=
      (∑ j ∈ shortRangeIndexNeighbors left right driftRadius i \ shortRangeLocalBand localRadius i,
        (N*(x i-x j))⁻¹)+F i-θ
    let w (i : Fin n) := Real.exp (ν*ψ (x i)/2)
    (∀ i j, rate i j = rate j i ∧ 0 ≤ rate i j) ∧
      (∀ i j, c i j/(N*(x i-x j)^2) ≤ rate i j) ∧
      (∀ i, shortRangeMaskedDysonRepulsion (shortRangeIndexNeighbors left right driftRadius) N
        x i+F i-θ = (∑ j, c i j/(N*(x i-x j)))+remaining i) ∧
      (∀ i, |deriv ψ (x i)*remaining i| ≤ 2*A*(1+Real.log (n:ℝ))+H) ∧
      ∀ i, (∑ j, rate i j*(w j-w i)^2/(w i*w j)) ≤
        (2*(rateRadius:ℝ))*(Real.exp 1*ν^2/N) := by
  intro rate c remaining w
  have hBounds (i : Fin n) (hi : deriv ψ (x i) ≠ 0) : l < i ∧ i < r := by
    constructor
    · exact lt_of_not_ge fun h => hi (shortRange_cutoff_deriv_eq_zero_outside x hOrder l r i
        hLeft hRight hXL hXR (Or.inl h))
    · exact lt_of_not_ge fun h => hi (shortRange_cutoff_deriv_eq_zero_outside x hOrder l r i
        hLeft hRight hXL hXR (Or.inr h))
  have hSplit := shortRange_recentered_drift_split left right localRadius driftRadius (hLocal.trans hR)
    x F θ hψ₁ hN hA hH fun i hi =>
      ⟨hForce i (hBounds i hi).1 (hBounds i hi).2,hFar i (hBounds i hi).1 (hBounds i hi).2⟩
  refine ⟨fun i j => ⟨?_,?_⟩,(shortRange_localBand_ito_data left right localRadius rateRadius hLocal x hN).2.2.2,
    hSplit.1,hSplit.2,?_⟩
  · exact shortRangeIndexRate_comm left right rateRadius N⁻¹ x i j
  · exact shortRangeIndexRate_nonneg left right rateRadius (inv_nonneg.mpr hN.le) x i j
  · intro i
    exact shortRange_index_exponentialWeightRow_le left right rateRadius x ψ hψ hψ₁ hN hν hSmall
      (shortRange_cutoff_plateau_on_exterior x hOrder l r hl hr hLeft hRight hXL.le hXR.le)
      (abs_shortRange_cutoff_band_gap_le x reference hOrder l r hlOuter hrOuter hLeft hRight
        hXL.le hXR.le hS hRigid hRef) i

end LevyProbe
