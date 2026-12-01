module

public import Gaussian.DeformedShiftVarianceContourAreaCombine
import Mathlib.Tactic.Ring

/-! Linearity on a compact retained area uses holomorphy only on the
stable spectral neighborhood that contains that area. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff

namespace LevyProbe

/-- Add two jointly continuous kernels on the two compact integration
domains, keeping the same actual test on both area factors. -/
theorem deformedShiftVarianceContourAreaPair_add_scaled_of_mapsTo
    {f g χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ)
    {D D' : Set (ℝ×ℝ)} (hD : IsCompact D) (hD' : IsCompact D')
    {U V : Set ℂ}
    (hU : MapsTo (fun p : ℝ×ℝ => (p.1:ℂ)+(p.2:ℂ)*Complex.I) D U)
    (hV : MapsTo (fun p : ℝ×ℝ => (p.1:ℂ)+(p.2:ℂ)*Complex.I) D' V)
    {K L : ℂ → ℂ → ℂ} (hK : ContinuousOn (uncurry K) (U ×ˢ V))
    (hL : ContinuousOn (uncurry L) (U ×ˢ V)) (v : ℂ) :
    deformedShiftVarianceContourAreaPair f g χ D D' (fun z w => K z w+v*L z w) =
      deformedShiftVarianceContourAreaPair f g χ D D' K+
        v*deformedShiftVarianceContourAreaPair f g χ D D' L := by
  let z (p : ℝ×ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let Z (p : (ℝ×ℝ)×(ℝ×ℝ)) := (z p.1,z p.2)
  let A := uncurry (helfferDbarTwice f χ)
  let B := uncurry (helfferDbarTwice g χ)
  let T (M : ℂ → ℂ → ℂ) (p : ℝ×ℝ) := A p*(∫ q in D', B q*M (z p) (z q))
  have hz : Continuous z := by unfold z; fun_prop
  have hZ : Continuous Z := (hz.comp continuous_fst).prodMk (hz.comp continuous_snd)
  have hMap : MapsTo Z (D ×ˢ D') (U ×ˢ V) := fun p hp => ⟨hU hp.1,hV hp.2⟩
  have hKC := hK.comp hZ.continuousOn hMap
  have hLC := hL.comp hZ.continuousOn hMap
  have hBc : Continuous B := continuous_uncurry_helfferDbarTwice hg hχ
  have hTm {M : ℂ → ℂ → ℂ} (hM : ContinuousOn (uncurry M ∘ Z) (D ×ˢ D')) :
      IntegrableOn (T M) D :=
    integrableOn_deformedShiftVarianceContourAreaPair_integrand hf hg hχ hD hD' hM
  have hTi {M : ℂ → ℂ → ℂ} (hM : ContinuousOn (uncurry M ∘ Z) (D ×ˢ D'))
      (p : ℝ×ℝ) (hp : p ∈ D) : IntegrableOn (fun q => B q*M (z p) (z q)) D' := by
    have hS : ContinuousOn (fun q => M (z p) (z q)) D' :=
      hM.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hp,hq⟩)
    exact (hBc.continuousOn.mul hS).integrableOn_compact hD'
  simp_rw [deformedShiftVarianceContourAreaPair_eq_nested]
  change (∫ p in D, T (fun z w => K z w+v*L z w) p) =
    (∫ p in D, T K p)+v*(∫ p in D, T L p)
  rw [← integral_const_mul,← integral_add (hTm hKC) ((hTm hLC).const_mul v)]
  apply setIntegral_congr_fun hD.measurableSet
  intro p hp
  unfold T
  have hPoint (q : ℝ×ℝ) :
      B q*(K (z p) (z q)+v*L (z p) (z q)) =
        B q*K (z p) (z q)+v*(B q*L (z p) (z q)) := by ring
  simp_rw [hPoint]
  rw [integral_add (hTi hKC p hp) ((hTi hLC p hp).const_mul v),integral_const_mul]
  ring

end LevyProbe
