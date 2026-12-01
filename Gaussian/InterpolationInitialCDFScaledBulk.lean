module

public import Gaussian.InterpolationInitialCDFDensity

/-! Initial interpolation rank and density on the whole shrunken common bulk. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- Ordered initial particles and endpoint matching exclude every exterior
atom from the shrunken bulk, so the exact mixed rank convention applies. -/
theorem interpolationReference_initialCDF_scaledBulk
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    {v : Fin n → ℝ} (hv : Monotone v) {g b q L : ℝ}
    (hg : 0 < g) (hq : q < 1) (hL : 0 < L) (hb : b < (1-q)*g)
    (hDer : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), HasDerivAt ψ (deriv ψ x) x ∧
      0 < deriv ψ x ∧ deriv ψ x ≤ L/(n : ℝ))
    (hEnds : ψ lo ≤ -g ∧ g ≤ ψ hi)
    (hLeft : |v lo-ψ lo| ≤ b) (hRight : |v hi-ψ hi| ≤ b) :
    let μ := interpolationReferenceMeasure p lo hi ψ v
    let J := Ioo (q*ψ lo) (q*ψ hi)
    (∀ E ∈ J, μ {E} = 0 ∧ ∃ ρ ≥ 1/L, HasDerivAt (fun x => μ.real (Iic x)) ρ E) ∧
    ∀ i ∈ Icc lo hi, ψ i ∈ J →
      μ {ψ i} = 0 ∧ μ.real (Iic (ψ i)) = ((i : ℝ)+p)/(n : ℝ) := by
  intro μ J
  have hLo (E : ℝ) (hE : E ∈ J) : ψ lo+b < E := by
    have h := mul_le_mul_of_nonneg_left hEnds.1 (sub_nonneg.mpr hq.le)
    nlinarith only [h,hE.1,hb]
  have hHi (E : ℝ) (hE : E ∈ J) : E < ψ hi-b := by
    have h := mul_le_mul_of_nonneg_left hEnds.2 (sub_nonneg.mpr hq.le)
    nlinarith only [h,hE.2,hb]
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans hLeft
  have hWin : J ⊆ Ioo (ψ lo) (ψ hi) :=
    fun E hE => ⟨(le_add_of_nonneg_right hb₀).trans_lt (hLo E hE),
      (hHi E hE).trans_le (sub_le_self _ hb₀)⟩
  have hLsep (E : ℝ) (hE : E ∈ J) (i : Fin n) (hi' : i < lo) : v i < E :=
    ((hv hi'.le).trans (by linarith only [(abs_le.mp hLeft).2])).trans_lt (hLo E hE)
  have hRsep (E : ℝ) (hE : E ∈ J) (i : Fin n) (hi' : i > hi) : E < v i :=
    (hHi E hE).trans_le ((show ψ hi-b ≤ v hi by linarith only [(abs_le.mp hRight).1]).trans (hv hi'.le))
  have hDensity := interpolationReference_initialCDF_density_of_separation hp₀ hp₁ h hψ hC hS v
    (isOpen_Ioo : IsOpen J) hWin hL hDer hLsep hRsep
  refine ⟨fun E hE => ⟨(hDensity E hE).1,_,(hDensity E hE).2.2.1,(hDensity E hE).2.2.2⟩,?_⟩
  intro i hi' hI
  have hLoc : (i : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) := by
    have hLower : (lo : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi'.1
    have hUpper : (i : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hi'.2
    refine ⟨lt_of_le_of_ne hLower ?_,lt_of_le_of_ne hUpper ?_⟩
    · intro he
      exact (hWin hI).1.ne (congrArg ψ he)
    · intro he
      exact (hWin hI).2.ne (congrArg ψ he)
  exact interpolationReferenceMeasure_real_Iic_path_of_exterior_separation hp₀ hp₁ h hψ hC hS
    (fun x hx => (hDer x hx).1) (fun x hx => (hDer x hx).2.1) v hLoc
    (hLsep (ψ i) hI) (hRsep (ψ i) hI)

end LevyProbe
