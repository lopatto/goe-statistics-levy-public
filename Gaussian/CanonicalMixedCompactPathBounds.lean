module

public import Gaussian.CanonicalMixedInnerAnchorData
public import Gaussian.CanonicalMixedSpatialRate
import Mathlib.Topology.Order.ProjIcc

/-! Signed spacing and physical rate bounds of any exact compact reference paths. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- Exact clamped compact paths inherit both signed spacings and the
source-scale bound on their relative velocity, including time zero. -/
theorem canonicalMixedCompactPaths_pair_bounds
    {n : ℕ} {lo hi : Fin n} (h : lo ≤ hi)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {E R T t₀ c D b V B ρ₀ : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hc : 0 < c) (hD : 0 < D) (hb : 0 < b)
    (hBulk : CanonicalMixedBulkWindow μ E R T t₀ c D b V B ρ₀)
    {rank : Fin n → ℝ} (hRank : Monotone rank) {initial : Fin n → ℝ}
    (hAnchors : ∀ i ∈ Icc lo hi, CanonicalMixedInnerAnchorData μ E R T (rank i) (initial i)) :
    let I := Icc (0:ℝ) T
    let γ (t : ℝ) (i : Fin n) := classicalSpectralLocation
      (fun e => (freeSpectralMeasureLaw μ t).real (Iic e)) (rank i)
    let m (t e : ℝ) := freeSpectralMeasureStieltjes μ t (e:ℂ)
    ∀ (Γ rates : Fin n → C(I,ℝ)),
    (∀ i : Fin n, ∀ t : I,
      Γ i t = γ t.val (projIcc lo hi h i).val ∧
      (0 < t.val → rates i t = (m t.val (Γ i t)).re) ∧
      HasDerivWithinAt (fun s => Γ i (projIcc 0 T hT.le s)) (-(rates i t)) I t.val) →
    ∀ i j : Fin n, ∀ t : I,
      HasDerivWithinAt (fun s => Γ j (projIcc 0 T hT.le s)-Γ i (projIcc 0 T hT.le s))
        (rates i t-rates j t) I t.val ∧
      (i ≤ j →
        let p₀ := rank (projIcc lo hi h i).val
        let p₁ := rank (projIcc lo hi h j).val
        (p₁-p₀)/D ≤ Γ j t-Γ i t ∧ Γ j t-Γ i t ≤ (p₁-p₀)/c) ∧
      |rates j t-rates i t| ≤ (B/(b*t₀))*|Γ j t-Γ i t| := by
  intro I γ m Γ rates hPaths i j t
  let J := Ioo (E-2*R) (E+2*R)
  have hInc : Icc (E-R) (E+R) ⊆ J := fun x hx =>
    ⟨by linarith only [hx.1,hR],by linarith only [hx.2,hR]⟩
  have hPoint (i : Fin n) (t : I) :
      Γ i t ∈ Icc (E-R) (E+R) ∧
      (freeSpectralMeasureLaw μ t.val).real (Iic (Γ i t)) = rank (projIcc lo hi h i).val := by
    rw [(hPaths i t).1]
    let k := projIcc lo hi h i
    exact (hAnchors k.val k.property).rankIdentity t.val t.property
  refine ⟨(((hPaths j t).2.2).sub ((hPaths i t).2.2)).congr_deriv (by ring),?_,?_⟩
  · intro hij
    exact canonicalMixedBulkWindow_signed_classical_spacing μ hR hc hD hBulk t.property
      (hPoint i t).1 (hPoint j t).1 (hPoint i t).2 (hPoint j t).2 (hRank (monotone_projIcc h hij))
  · let x (k : Fin n) (s : ℝ) := Γ k (projIcc 0 T hT.le s)
    let v (k : Fin n) (s : ℝ) := rates k (projIcc 0 T hT.le s)
    have hProj : Continuous (projIcc (0:ℝ) T hT.le) := continuous_projIcc
    have hX (k : Fin n) : ContinuousOn (x k) I := ((Γ k).continuous.comp hProj).continuousOn
    have hV (k : Fin n) : ContinuousOn (v k) I := ((rates k).continuous.comp hProj).continuousOn
    have hPositive (s : ℝ) (hs : s ∈ Ioc 0 T) (k : Fin n) :
        x k s ∈ J ∧ v k s = (m s (x k s)).re := by
      have hs' := Ioc_subset_Icc_self hs
      dsimp only [x,v]
      rw [projIcc_of_mem _ hs']
      exact ⟨hInc (hPoint k ⟨s,hs'⟩).1,(hPaths k ⟨s,hs'⟩).2.1 hs.1⟩
    have h := canonicalMixedBulkWindow_abs_physical_rate_sub_le μ hT hc hb hBulk
      (hX i) (hX j) (hV i) (hV j)
      (fun s hs => ⟨(hPositive s hs i).1,(hPositive s hs j).1,(hPositive s hs i).2,(hPositive s hs j).2⟩)
      t.property
    simpa only [x,v,projIcc_of_mem _ t.property,Subtype.eta] using h

end LevyProbe
