module

public import Gaussian.AffineSpectralBranchContinuity
public import Gaussian.AffineSpectralCDFContinuity
public import Gaussian.SpectralMeasureFreeCDF
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Joint label/time continuity of a physical fixed classical rank. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace LevyProbe

/-- A fixed intermediate cumulative rank is jointly continuous along an admissible
physical affine branch. The transform evaluated at the selected rank is continuous as well. -/
theorem continuous_affineSpectralRank_of_fixed_level
    {X P : Type*} [MeasurableSpace X] [TopologicalSpace P]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {a t E : P → ℝ} (ha : Continuous a) (ht : Continuous t) (hT : ∀ p, 0 < t p)
    {lo hi c rank : ℝ} (hc : 0 < c) (hE : ∀ p, E p ∈ Ioo lo hi)
    (M : P → ℝ → ℂ)
    (hM : ∀ p e, e ∈ Ioo lo hi → c ≤ (M p e).im)
    (hFixed : ∀ p e, e ∈ Ioo lo hi → M p e =
      spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed (a p)))
        ((e:ℂ)+(t p:ℂ)*M p e))
    (hRank : ∀ p, affineFreeCDFAt μ base speed (t p) (a p) (E p:ℂ) (M p (E p)) = rank) :
    Continuous E ∧ Continuous (fun p => M p (E p)) := by
  let J := Ioo lo hi
  let m (u : P × J) := M u.1 u.2.val
  have hJoint : Continuous m := continuous_affineSpectralBranch_of_fixed μ hBase hSpeed
    (ha.comp continuous_fst) (ht.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
    (fun p : P × J => hT p.1) hc (fun p => hM p.1 p.2.val p.2.property)
    (fun p => hFixed p.1 p.2.val p.2.property)
  have hHeight (p : P) (x : ℝ) (hx : x ∈ J) : 0 < ((x:ℂ)+(t p:ℂ)*M p x).im := by
    rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
    exact mul_pos (hT p) (hc.trans_le (hM p x hx))
  let F (p : P) (x : ℝ) := affineFreeCDFAt μ base speed (t p) (a p) (x:ℂ) (M p x)
  have hFC (x : ℝ) (hx : x ∈ J) : Continuous (fun p => F p x) := by
    have hC : Continuous (fun p => M p x) := hJoint.comp
      (continuous_id.prodMk
        (continuous_const : Continuous (fun _ : P => (⟨x,hx⟩ : J))))
    exact continuous_affineFreeCDFAt_of_positive_height μ hBase hSpeed ha ht
      continuous_const hC (fun p => hHeight p x hx)
  have hStrict (p : P) : StrictMonoOn (F p) J := by
    let ν := μ.map (affineSpectralPosition base speed (a p))
    have hMap := measurable_affineSpectralPosition hBase hSpeed (a p)
    let _ : IsProbabilityMeasure ν :=
      ⟨by rw [show ν = μ.map (affineSpectralPosition base speed (a p)) from rfl,
        Measure.map_apply hMap MeasurableSet.univ,preimage_univ,measure_univ]⟩
    have hC : ContinuousOn (M p) J := continuousOn_iff_continuous_domRestrict.2
      (hJoint.comp (continuous_const.prodMk (continuous_id : Continuous (id : J → J))))
    have hDeriv (x : ℝ) (hx : x ∈ J) : HasDerivAt (F p) ((M p x).im/Real.pi) x := by
      have h := hasDerivAt_spectralMeasureFreeCDFAt_real ν hx (isOpen_Ioo.mem_nhds hx)
        (hT p) (hC x hx) (hHeight p x hx) (hFixed p)
      have hEq : F p = fun y : ℝ => spectralMeasureFreeCDFAt ν (t p) (y:ℂ) (M p y) := by
        funext y
        exact affineFreeCDFAt_eq_spectralMeasureFreeCDFAt_map μ hBase hSpeed _ _ _ _
      exact hEq.symm ▸ h
    apply strictMonoOn_of_deriv_pos (convex_Ioo lo hi)
    · exact fun x hx => (hDeriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ J := interior_subset hx
      rw [(hDeriv x hx').deriv]
      exact div_pos (hc.trans_le (hM p x hx')) Real.pi_pos
  have hEC : Continuous E := continuous_of_fixed_level_of_strictMono_sections hE hStrict hFC hRank
  let q (p : P) : J := ⟨E p,hE p⟩
  have hQ : Continuous q := hEC.subtype_mk hE
  exact ⟨hEC,hJoint.comp (continuous_id.prodMk hQ)⟩

end LevyProbe
