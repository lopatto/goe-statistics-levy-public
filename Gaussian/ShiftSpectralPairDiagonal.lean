module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-! One-point and joint contour integrals may omit the coincident
spectral parameters without changing their values. -/

@[expose] public section

open MeasureTheory Set

namespace LevyProbe

theorem ae_shiftSpectralPair_ne_fixed_of_restrict (z : ℂ) (S : Set (ℝ × ℝ)) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict S, z ≠ (q.1:ℂ)+(q.2:ℂ)*Complex.I := by
  have hAtom (p : ℝ × ℝ) : (volume : Measure (ℝ × ℝ)) {p} = 0 := by
    obtain ⟨x,y⟩ := p
    rw [← singleton_prod_singleton,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]
  let _ : NullSingletonClass (volume : Measure (ℝ × ℝ)) := ⟨hAtom⟩
  filter_upwards [ae_restrict_of_ae ((volume : Measure (ℝ × ℝ)).ae_ne (Complex.equivRealProd z))]
    with q hq
  intro h
  have h' : z = Complex.equivRealProd.symm q := by
    simpa only [Complex.equivRealProd_symm_apply] using h
  exact hq (by rw [h',Equiv.apply_symm_apply])

theorem ae_shiftSpectralLine_ne_fixed_of_restrict (z : ℂ) (y : ℝ) (S : Set ℝ) :
    ∀ᵐ x : ℝ ∂(volume : Measure ℝ).restrict S, z ≠ (x:ℂ)+(y:ℂ)*Complex.I := by
  filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne z.re)] with x hx
  intro h
  apply hx
  simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero] using (congrArg Complex.re h).symm

theorem ae_shiftSpectralPair_ne_of_restrict_prod (S T : Set (ℝ × ℝ)) :
    let μ := (volume : Measure (ℝ × ℝ)).restrict S
    let ν := (volume : Measure (ℝ × ℝ)).restrict T
    let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
    ∀ᵐ p ∂μ.prod ν, z p.1 ≠ z p.2 := by
  intro μ ν z
  have hz : Continuous z := (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hOpen : IsOpen {p : (ℝ × ℝ) × (ℝ × ℝ) | z p.1 ≠ z p.2} :=
    isOpen_ne_fun (hz.comp continuous_fst) (hz.comp continuous_snd)
  apply (Measure.ae_prod_iff_ae_ae hOpen.measurableSet).mpr
  exact ae_of_all _ (fun p => ae_shiftSpectralPair_ne_fixed_of_restrict (z p) T)

end LevyProbe
