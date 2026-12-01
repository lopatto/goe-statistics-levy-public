module

public import Gaussian.DysonGOEWindowTraceTrack
public import Gaussian.GOECenterRealTrace
import Gaussian.SpectralVectorContinuity

/-! The two exact Dyson endpoint laws transfer the real trace tails needed for centering. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The strict trace deviation event is measurable even for an uncountable
positive-height corridor, because each fixed-height event is open. -/
theorem isOpen_realTraceDeviationArray {n : ℕ} (J I : Set ℝ)
    (hη : ∀ η ∈ I, 0 < η) (R : ℝ → ℝ) (m : ℝ → ℝ → ℝ) :
    IsOpen {v : Fin n → ℝ | ∃ E ∈ J, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
      R η < |(stieltjesVector v z).re-m E η|} := by
  let B (E η : ℝ) := {v : Fin n → ℝ |
    R η < |(stieltjesVector v ((E : ℂ)+(η : ℂ)*Complex.I)).re-m E η|}
  have he : {v : Fin n → ℝ | ∃ E ∈ J, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
      R η < |(stieltjesVector v z).re-m E η|} =
      ⋃ E ∈ J, ⋃ η ∈ I, B E η := by
    ext v
    simp only [B,mem_ofPred_eq,mem_iUnion,exists_prop]
  rw [he]
  refine isOpen_biUnion fun E _ => isOpen_biUnion fun η hI => ?_
  have hZ : 0 < (((E : ℂ)+(η : ℂ)*Complex.I)).im := by
    simpa only [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,Complex.I_im,mul_one,zero_add] using hη η hI
  exact isOpen_lt continuous_const ((Complex.continuous_re.comp (continuous_stieltjesVector_vector hZ)).sub
    continuous_const).abs

/-- A matrix trace law transfers through the exact endpoint spectrum law,
retaining the real-part estimate and its full spectral corridor. -/
theorem measureReal_realTraceDeviation_le_of_gaussianEndpointLaw
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : UpperEntries n} {s : ℝ} {x : Ω → Fin n → ℝ}
    (hLaw : HasLaw x ((gaussianFrom u s).map ascendingGOEEigenvalue) P)
    (J I : Set ℝ) (hI : ∀ η ∈ I, 0 < η) (R : ℝ → ℝ) {m : ℝ → ℝ → ℂ} {Q : ℝ}
    (hTail : (gaussianFrom u s).real {v | ∃ E ∈ J, ∃ η ∈ I,
      R η < ‖traceResolvent v E η-m E η‖} ≤ Q) :
    P.real {ω | ∃ E ∈ J, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
      R η < |(stieltjesVector (x ω) z).re-(m E η).re|} ≤ Q := by
  let A := {v : Fin n → ℝ | ∃ E ∈ J, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
    R η < |(stieltjesVector v z).re-(m E η).re|}
  have hA := (isOpen_realTraceDeviationArray (n := n) J I hI R (fun E η => (m E η).re)).measurableSet
  change P.real {ω | x ω ∈ A} ≤ Q
  have hμ : P.real {ω | x ω ∈ A} = ((gaussianFrom u s).map ascendingGOEEigenvalue).real A :=
    congrArg ENNReal.toReal (hLaw.measure_eq (p := fun v => v ∈ A) hA)
  rw [hμ,map_measureReal_apply (continuous_ascendingGOEEigenvalues n).measurable hA]
  let _ : IsProbabilityMeasure (gaussianFrom u s) := gaussianFrom_probability u s
  refine (measureReal_mono ?_).trans hTail
  rintro v ⟨E,hE,η,hη,hFail⟩
  refine ⟨E,hE,η,hη,?_⟩
  rw [traceResolvent_eq_stieltjesVector_ascendingGOEEigenvalue]
  change R η < |(stieltjesVector (ascendingGOEEigenvalue v) ((E:ℂ)+(η:ℂ)*Complex.I)).re-(m E η).re| at hFail
  rw [← Complex.sub_re] at hFail
  exact hFail.trans_le (Complex.abs_re_le_norm _)

/-- The selected label-zero endpoint is exactly the scaled comparison GOE. -/
theorem hasLaw_dysonGOEWindowTraceTrack_zeroScaledGOE
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0}
    {x₀ : Ω → Fin n → ℝ} {C : Ω → DysonWindowPath n T}
    {S : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T}
    (hS : DysonGOEWindowCoupling P x₀ C S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (T : ℝ)) :
    HasLaw (fun ω => dysonGOEWindowTraceTrack x₀ C S ω 0 t)
      (((goe n).map ascendingGOEEigenvalue).map fun y => dysonOUScale t • y) (P.prod (goe n)) := by
  have he : (fun ω => dysonGOEWindowTraceTrack x₀ C S ω 0 t) =
      fun ω => S (ascendingGOEEigenvalue ω.2,C ω.1) ⟨t,ht⟩ := by
    funext ω
    rw [dysonGOEWindowTraceTrack,extendDysonWindowPath_of_mem _ _ ht,dysonGOEInterpolatedStart,dysonInterpolateInitial_zero]
  rw [he]
  exact hS.goe_endpoint_law ⟨t,ht⟩

/-- The scaled GOE's real trace at the symmetry center has the same
fixed-time probability as the actual two-sided count estimate. -/
theorem measureReal_scaledGOE_centerRealTrace_le_of_endpointLaw
    {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℝ} (ha : 0 < a) {x : Ω → Fin n → ℝ}
    (hLaw : HasLaw x (((goe n).map ascendingGOEEigenvalue).map fun y => a • y) P)
    (I : Set ℝ) (hI : ∀ η ∈ I, 0 < η) {δ Q : ℝ}
    {good : Set (UpperEntries n)} (hGood : (goe n).real goodᶜ ≤ Q)
    (hCDF : ∀ M ∈ good, ∀ E : ℝ, let F := ∫ x in Iio E, semicircleDensity x
      |(empiricalSpectralMeasure M).real (Iio E)-F| ≤ δ ∧
      |(empiricalSpectralMeasure M).real (Iic E)-F| ≤ δ) :
    P.real {ω | ∃ η ∈ I, 2*δ/η < |(stieltjesVector (x ω) ⟨0,η⟩).re|} ≤ Q := by
  let A := {v : Fin n → ℝ | ∃ η ∈ I, 2*δ/η < |(stieltjesVector v ⟨0,η⟩).re|}
  have hZ (η : ℝ) : (((0 : ℝ):ℂ)+(η:ℂ)*Complex.I) = ⟨0,η⟩ := by
    apply Complex.ext <;> simp [Complex.mul_im,Complex.mul_re]
  have hA : MeasurableSet A := by
    convert (isOpen_realTraceDeviationArray (n := n) ({0}:Set ℝ) I hI
      (fun η => 2*δ/η) (fun _ _ => 0)).measurableSet using 1
    ext v
    simp only [A,mem_ofPred_eq,mem_singleton_iff,exists_eq_left,sub_zero,hZ]
  change P.real {ω | x ω ∈ A} ≤ Q
  have hμ : P.real {ω | x ω ∈ A} = (((goe n).map ascendingGOEEigenvalue).map fun y => a • y).real A :=
    congrArg ENNReal.toReal (hLaw.measure_eq (p := fun v => v ∈ A) hA)
  have hScale : Measurable (fun (y : Fin n → ℝ) => a • y) := (continuous_id.const_smul a).measurable
  rw [hμ,map_measureReal_apply hScale hA,map_measureReal_apply
    (continuous_ascendingGOEEigenvalues n).measurable (hA.preimage hScale)]
  refine (measureReal_mono ?_).trans hGood
  rintro M ⟨η,hη,hBad⟩
  intro hM
  exact (not_lt_of_ge (abs_re_stieltjesVector_scaledGOE_center_le hn M ha (hI η hη) (hCDF M hM))) hBad

end LevyProbe
