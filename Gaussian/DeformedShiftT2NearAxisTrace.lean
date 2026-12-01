module

public import Gaussian.DeformedShiftWeightedDeletionHelffer
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual near-axis deletion observation has a uniform rank bound.
The small height cancels before either integration is interchanged. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

/-- The weak near-axis region in the inner Helffer–Sjöstrand area. -/
def deformedShiftT2NearAxis (ell : ℝ) : Set (ℝ × ℝ) := {p | |p.2| ≤ ell}

theorem deformedShiftT2NearAxis_eq_prod (ell : ℝ) :
    deformedShiftT2NearAxis ell = univ ×ˢ Icc (-ell) ell := by
  ext p
  simp only [deformedShiftT2NearAxis,mem_ofPred_eq,mem_prod,mem_univ,true_and,abs_le,mem_Icc]

/-- The retained near-axis integrand with the flat cutoff simplified. -/
def deformedShiftT2NearAxisIntegrand {n : ℕ} (i : Fin n) (d : ℝ → ℝ)
    (w : UpperEntries n) (p : ℝ × ℝ) : ℂ :=
  Complex.I*(p.2:ℂ)*(d p.1:ℂ)*
    deformedShiftDeletionTrace i ((p.1:ℂ)+(p.2:ℂ)*Complex.I) w

def deformedShiftT2NearAxisTrace {n : ℕ} (i : Fin n) (d : ℝ → ℝ) (ell : ℝ)
    (w : UpperEntries n) : ℂ :=
  ∫ p in deformedShiftT2NearAxis ell, deformedShiftT2NearAxisIntegrand i d w p

theorem measurable_uncurry_deformedShiftT2NearAxisIntegrand {n : ℕ}
    (i : Fin n) {d : ℝ → ℝ} (hd : Measurable d) :
    Measurable (uncurry (deformedShiftT2NearAxisIntegrand i d)) := by
  let P := UpperEntries n × (ℝ × ℝ)
  let T (S : UpperEntries n → UpperEntries n) (p : P) :=
    ∑ j, helfferScalarResolvent (eigenvalue (S p.1) j) p.2.1 p.2.2
  let Z (p : P) := helfferScalarResolvent 0 p.2.1 p.2.2
  let C (p : P) := Complex.I*(p.2.2:ℂ)*(d p.2.1:ℂ)
  have hT {S : UpperEntries n → UpperEntries n} (hS : Measurable S) : Measurable (T S) := by
    apply Finset.measurable_fun_sum
    intro j hj
    have hJ : Measurable (fun p : P => eigenvalue (S p.1) j) :=
      (measurable_eigenvalue j).comp (hS.comp measurable_fst)
    unfold helfferScalarResolvent
    fun_prop
  have hZ : Measurable Z := by unfold Z helfferScalarResolvent; fun_prop
  have hC : Measurable C := by unfold C; fun_prop
  have hEq : uncurry (deformedShiftT2NearAxisIntegrand i d) =
      fun p : P => C p*(T id p-T (fun w => zeroSites w {i}) p+Z p) := by
    funext p
    by_cases hη : p.2.2=0
    · simp [uncurry,deformedShiftT2NearAxisIntegrand,C,hη]
    let z : ℂ := (p.2.1:ℂ)+(p.2.2:ℂ)*Complex.I
    have hR : z.re=p.2.1 := by simp [z,Complex.mul_re]
    have hI : z.im=p.2.2 := by simp [z,Complex.mul_im]
    have h := trace_resolventMatrix_zeroSites_singleton_eq_minor_add_zeroPole p.1 i p.2.1 hη
    rw [trace_resolventMatrix_eq_sum_helfferScalarResolvent] at h
    have hD : deformedShiftDeletionTrace i z p.1 = T id p-T (fun w => zeroSites w {i}) p+Z p := by
      unfold deformedShiftDeletionTrace T Z
      rw [hR,hI,trace_resolventMatrix_eq_sum_helfferScalarResolvent]
      dsimp only [id_eq]
      rw [h]
      ring
    change C p*deformedShiftDeletionTrace i z p.1 = _
    rw [hD]
  rw [hEq]
  exact hC.mul ((hT measurable_id).sub (hT (measurable_zeroSites {i})) |>.add hZ)

theorem norm_deformedShiftT2NearAxisIntegrand_le {n : ℕ}
    (i : Fin n) (d : ℝ → ℝ) (w : UpperEntries n) (p : ℝ × ℝ) :
    ‖deformedShiftT2NearAxisIntegrand i d w p‖ ≤ 2*|d p.1| := by
  by_cases hη : p.2=0
  · simp [deformedShiftT2NearAxisIntegrand,hη]
  let z : ℂ := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hZ : z.im=p.2 := by simp [z,Complex.mul_im]
  have h := norm_deformedShiftDeletionTrace_le i (z:=z) (hZ ▸ hη) w
  change ‖Complex.I*(p.2:ℂ)*(d p.1:ℂ)*deformedShiftDeletionTrace i z w‖ ≤ _
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,one_mul]
  rw [hZ] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  field_simp [(abs_pos.mpr hη).ne']

theorem integrableOn_deformedShiftT2NearAxis_envelope {d : ℝ → ℝ} (hd : Integrable d)
    (ell : ℝ) : IntegrableOn (fun p : ℝ × ℝ => 2*|d p.1|) (deformedShiftT2NearAxis ell) := by
  let ν := (volume : Measure ℝ).restrict (Icc (-ell) ell)
  let _ : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Icc _ _
  rw [IntegrableOn,deformedShiftT2NearAxis_eq_prod,Measure.volume_eq_prod,
    ← Measure.prod_restrict,Measure.restrict_univ]
  simpa only [mul_one] using (hd.abs.const_mul (2:ℝ)).mul_prod
    (integrable_const (μ:=ν) (1:ℝ))

theorem measurable_deformedShiftT2NearAxisTrace {n : ℕ} (i : Fin n) {d : ℝ → ℝ} (hd : Measurable d)
    (ell : ℝ) : Measurable (deformedShiftT2NearAxisTrace i d ell) :=
  ((measurable_uncurry_deformedShiftT2NearAxisIntegrand i hd).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (deformedShiftT2NearAxis ell))).measurable

theorem norm_deformedShiftT2NearAxisTrace_le {n : ℕ}
    (i : Fin n) {d : ℝ → ℝ} (hM : Measurable d) (hD : Integrable d)
    {ell : ℝ} (hEll : 0 ≤ ell) (w : UpperEntries n) :
    ‖deformedShiftT2NearAxisTrace i d ell w‖ ≤ 4*ell*(∫ x, |d x|) := by
  let J := deformedShiftT2NearAxisIntegrand i d w
  let S := deformedShiftT2NearAxis ell
  have hJm : Measurable J := (measurable_uncurry_deformedShiftT2NearAxisIntegrand i hM).comp
    (measurable_const.prodMk measurable_id)
  have hE := integrableOn_deformedShiftT2NearAxis_envelope hD ell
  have hJ : IntegrableOn J S := hE.mono' hJm.aestronglyMeasurable
    (ae_of_all _ (norm_deformedShiftT2NearAxisIntegrand_le i d w))
  change ‖∫ p in S, J p‖ ≤ _
  refine (norm_integral_le_integral_norm J).trans ((integral_mono_ae hJ.norm hE
    (ae_of_all _ (norm_deformedShiftT2NearAxisIntegrand_le i d w))).trans_eq ?_)
  change (∫ p in deformedShiftT2NearAxis ell, 2*|d p.1|) = _
  rw [deformedShiftT2NearAxis_eq_prod,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  have hEq : (fun p : ℝ × ℝ => 2*|d p.1|) = (fun p => (2*|d p.1|)*(1:ℝ)) := by simp only [mul_one]
  have hProd := integral_prod_mul (μ:=(volume:Measure ℝ)) (ν:=volume.restrict (Icc (-ell) ell))
    (fun x => 2*|d x|) (fun _ : ℝ => (1:ℝ))
  rw [hEq,hProd,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ,
    measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith only [hEll]),integral_const_mul]
  ring

end LevyProbe
