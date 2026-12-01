module

public import Gaussian.DysonPaddedPairWindow
public import Gaussian.DysonGaussianWindowMatrixLaw
public import Gaussian.GaussianAdditiveSemigroup

/-! Appendix C couples the original Gaussian deformation and its actual GOE reference law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The two native initial spectra of LSY after the positive smoothing time. -/
def dysonPaddedMatrixStarts {n : ℕ} (b : Bool)
    (p : UpperEntries n × UpperEntries n) : Fin n → ℝ :=
  ascendingGOEEigenvalue (if b then p.1 else p.2)

/-- For arbitrary native center ranks, the exact input of Appendix C is realized
on a product of the smoothed original matrix, the independent GOE, and the
enlarged Brownian signal. At every deterministic observation time its
two native spectra have their original Gaussian and scaled-GOE laws. -/
theorem exists_dysonPaddedPairWindow_gaussianFrom_goe {n : ℕ} (x : UpperEntries (n+1))
    {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0) (center : Bool → Fin (n+1))
    (outer : ℝ) {gap : ℝ} (hGap : 0 < gap) :
    let P := (gaussianFrom x (s:ℝ)).prod (goe (n+1))
    ∃ (Q : Measure (DysonPaddedBrownianSamples n)), IsProbabilityMeasure Q ∧
      ∃ R : DysonPaddedPairWindow P Q T center outer gap dysonPaddedMatrixStarts,
        ∀ t : Icc (0:ℝ) (T:ℝ),
          HasLaw (fun p => R.nativePath true p t)
            ((gaussianFrom x ((s:ℝ)+t.val)).map ascendingGOEEigenvalue) (P.prod Q) ∧
          HasLaw (fun p => R.nativePath false p t)
            (((goe (n+1)).map ascendingGOEEigenvalue).map (fun d => dysonOUScale t.val • d)) (P.prod Q) := by
  intro P
  let L := gaussianFrom x (s:ℝ)
  let G := goe (n+1)
  let Ω := UpperEntries (n+1) × UpperEntries (n+1)
  let E := DysonPaddedBrownianSamples n
  let d (b : Bool) := dysonPaddedMatrixStarts (n:=n+1) b
  let f₁ : MeasurePreserving (Prod.fst : Ω → UpperEntries (n+1)) P L := measurePreserving_fst
  let f₂ : MeasurePreserving (Prod.snd : Ω → UpperEntries (n+1)) P G := measurePreserving_snd
  have hEig := (continuous_ascendingGOEEigenvalues (n+1)).measurable
  have hd (b : Bool) : AEMeasurable (d b) P := by
    cases b
    · exact hEig.aemeasurable.comp_quasiMeasurePreserving f₂.quasiMeasurePreserving
    · exact hEig.aemeasurable.comp_quasiMeasurePreserving f₁.quasiMeasurePreserving
  have hStrict (b : Bool) : ∀ᵐ p ∂P, StrictMono (d b p) := by
    cases b
    · exact f₂.quasiMeasurePreserving.ae (goe_ae_strictMono_ascendingGOEEigenvalue (n+1))
    · exact f₁.quasiMeasurePreserving.ae
        (gaussianFrom_ae_strictMono_ascendingGOEEigenvalue x (NNReal.coe_pos.mpr hs))
  obtain ⟨Q,hQ,⟨R⟩⟩ := exists_dysonPaddedPairWindow T center outer hGap hd hStrict
  let _ := hQ
  let M := P.prod Q
  let fr : MeasurePreserving (Prod.fst : Ω × E → Ω) M P := measurePreserving_fst
  have hM₁ : M.map (fun p : Ω × E => d true p.1) = L.map ascendingGOEEigenvalue :=
    (((hasLaw_map hEig.aemeasurable).comp f₁.hasLaw).comp fr.hasLaw).map_eq
  have hM₂ : M.map (fun p : Ω × E => d false p.1) = G.map ascendingGOEEigenvalue :=
    (((hasLaw_map hEig.aemeasurable).comp f₂.hasLaw).comp fr.hasLaw).map_eq
  refine ⟨Q,hQ,R,?_⟩
  intro t
  have h₁ := (R.native_selection true).hasLaw_matrix_endpoint L hM₁ t
  have h₂ := (R.native_selection false).hasLaw_matrix_endpoint G hM₂ t
  have hT := gaussianMixture_gaussianFrom_eq x s t.val.toNNReal
  rw [NNReal.coe_add,Real.coe_toNNReal _ t.property.1] at hT
  rw [hT] at h₁
  rw [gaussianMixture_goe_ascending_eq_scaled (n+1) t.property.1] at h₂
  exact ⟨h₁,h₂⟩

end LevyProbe
