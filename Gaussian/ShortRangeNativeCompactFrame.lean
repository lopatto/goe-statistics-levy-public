module

public import Gaussian.ShortRangeNativeClassicalGeometry

/-! Transfer the source local masses and native rate identities to the vector path. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory

namespace LevyProbe

/-- Packing the canonical compact coordinates preserves their exact rank,
spacing, center and derivative identities on the original physical window. -/
theorem shortRange_native_compactFrame
    {n : ℕ} {il iu : Fin n} (hInner : il ≤ iu) (origin : Fin n) (ho : origin ∈ Icc il iu)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {T rho t₀ c D b V P ρ₀ C Cgap p : ℝ}
    (hT : 0 ≤ T) (hR : 0 < rho) (hc : 0 < c) (hD : 0 < D)
    (hC : 1/c ≤ C) (hGap : D ≤ Cgap)
    (hBulk : CanonicalMixedBulkWindow μ 0 rho T t₀ c D b V P ρ₀)
    (pos rate : Fin n → C(Icc (0:ℝ) T,ℝ)) (initial : Fin n → ℝ) :
    let N := (n:ℝ)
    let rank (i : Fin n) := ((i.val:ℝ)+p)/N
    let γ (t : ℝ) (i : Fin n) := classicalSpectralLocation
      (fun e => (freeSpectralMeasureLaw μ t).real (Iic e)) (rank i)
    let m (t e : ℝ) := (freeSpectralMeasureStieltjes μ t (e:ℂ)).re
    let I := Icc (0:ℝ) T
    let Γ := dysonWindowPack n T pos
    (∀ i ∈ Icc il iu, CanonicalMixedInnerAnchorData μ 0 rho T (rank i) (initial i)) →
    γ 0 origin = 0 →
    (∀ t : I, (∀ i : Fin n, pos i t = γ t.val (projIcc il iu hInner i).val ∧
      (0 < t.val → rate i t = m t.val (pos i t)) ∧
      HasDerivWithinAt (fun s => pos i (projIcc 0 T hT s)) (-(rate i t)) I t.val) ∧
      ∀ i j : Fin n, HasDerivWithinAt
        (fun s => pos j (projIcc 0 T hT s)-pos i (projIcc 0 T hT s))
        (rate i t-rate j t) I t.val ∧
        |rate j t-rate i t| ≤ (P/(b*t₀))*|pos j t-pos i t|) →
    Γ ⟨0,le_rfl,hT⟩ origin = 0 ∧
    (∀ t : I, ∀ i ∈ Icc il iu, Γ t i ∈ Icc (-rho) rho ∧
      (freeSpectralMeasureLaw μ t.val).real (Iic (Γ t i)) = rank i) ∧
    (∀ t : I, ∀ i ∈ Icc il iu, ∀ j ∈ Icc il iu,
      |Γ t i-Γ t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ) ∧
      (Nat.dist i.val j.val:ℝ) ≤ (N*Cgap)*|Γ t i-Γ t j|) ∧
    (∀ t : I, 0 < t.val → ∀ i : Fin n,
      rate i t = m t.val (Γ t i) ∧ |rate origin t-rate i t| ≤ (P/(b*t₀))*|Γ t origin-Γ t i|) ∧
    (∀ t : I, ∀ i : Fin n,
      HasDerivWithinAt (fun s => Γ (projIcc 0 T hT s) i) (-(rate i t)) I t.val) ∧
    ∀ t : I, ∀ i j : Fin n, HasDerivWithinAt
      (fun s => Γ (projIcc 0 T hT s) j-Γ (projIcc 0 T hT s) i)
      (rate i t-rate j t) I t.val := by
  intro N rank γ m I Γ hAnchors hZero hPaths
  have hUnclamped (t : I) (i : Fin n) (hi : i ∈ Icc il iu) : Γ t i = γ t.val i := by
    change pos i t = _
    rw [((hPaths t).1 i).1,projIcc_of_mem hInner hi]
  have hGeometry (t : I) := shortRange_nativeClassicalGeometry μ hR hc hD hC hGap hBulk Γ initial t
    hAnchors (hUnclamped t)
  refine ⟨(hUnclamped ⟨0,le_rfl,hT⟩ origin ho).trans hZero,
    fun t i hi => ?_,fun t => (hGeometry t).2,fun t ht i => ?_,
    fun t i => ((hPaths t).1 i).2.2,fun t i j => ((hPaths t).2 i j).1⟩
  · simpa only [zero_sub,zero_add] using (hGeometry t).1 i hi
  · refine ⟨((hPaths t).1 i).2.1 ht,?_⟩
    rw [abs_sub_comm (rate origin t),abs_sub_comm (Γ t origin)]
    exact ((hPaths t).2 origin i).2

end LevyProbe
