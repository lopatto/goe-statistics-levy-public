module

public import Gaussian.MatrixBrownianDysonEigenvaluePath
public import Gaussian.MatrixBrownianRankZeroDriver
public import Gaussian.DysonSolutionPathSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! The time-zero Dyson equation for every deterministic strictly ordered start. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal Interval

namespace LevyProbe

/-- At absolute time zero the actual real upper coordinates recover the deterministic start. -/
theorem ae_matrixBrownianShiftedUpper_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (x₀ : UpperEntries n) : ∀ᵐ ω ∂P, matrixBrownianShiftedUpper B x₀ 0 0 ω = x₀ := by
  let H₀ := (symmetricFill x₀).map Complex.ofReal
  have h := TauCeti.Probability.ae_matrixBrownian_zero (β:=1) (H₀:=H₀) (fun ij => (hB ij).toIsPreBrownianReal)
  filter_upwards [h] with ω hω
  have hf : realUpperEntries H₀ = x₀ := by
    funext q
    simp only [H₀, realUpperEntries, Matrix.map_apply, Complex.ofReal_re, symmetricFill,
      min_eq_left q.property, max_eq_right q.property]
  unfold matrixBrownianShiftedUpper
  rw [Real.toNNReal_zero, add_zero]
  exact (congrArg realUpperEntries hω).trans hf

/-- From a simple initial spectrum, the actual eigenvalue path is strictly ordered on the
whole nonnegative time axis, including time zero. -/
theorem ae_matrixBrownianShiftedEigenvalues_simpleStart {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) {x₀ : UpperEntries n}
    (hx₀ : StrictMono (ascendingGOEEigenvalue x₀)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, StrictMono (matrixBrownianShiftedEigenvalues B x₀ 0 t ω) := by
  filter_upwards [ae_matrixBrownianShiftedUpper_zero hB x₀, ae_matrixBrownian_simple_positive hB hInd x₀]
    with ω h₀ hPos
  intro t
  by_cases ht : t.toNNReal = 0
  · have he : matrixBrownianShiftedUpper B x₀ 0 t ω = matrixBrownianShiftedUpper B x₀ 0 0 ω := by
      simp only [matrixBrownianShiftedUpper, ht, Real.toNNReal_zero]
    unfold matrixBrownianShiftedEigenvalues
    rw [he,h₀]
    exact hx₀
  · unfold matrixBrownianShiftedEigenvalues matrixBrownianShiftedUpper
    rw [zero_add]
    exact hPos t.toNNReal (pos_of_ne_zero ht)

/-- Positive time shifts agree exactly with the nonnegative part of the absolute-time path. -/
theorem matrixBrownianShiftedEigenvalues_translate {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (x₀ : UpperEntries n) (s : ℝ≥0)
    {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    matrixBrownianShiftedEigenvalues B x₀ s t ω = matrixBrownianShiftedEigenvalues B x₀ 0 ((s:ℝ)+t) ω := by
  unfold matrixBrownianShiftedEigenvalues matrixBrownianShiftedUpper
  rw [Real.toNNReal_add (NNReal.coe_nonneg s) ht, Real.toNNReal_coe, zero_add]

private theorem ae_dysonPathOn_of_pointwise_integral_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X W : ℝ → Ω → Fin n → ℝ}
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hW : ∀ᵐ ω ∂P, Continuous (fun t => W t ω))
    (hSimple : ∀ᵐ ω ∂P, ∀ t, StrictMono (X t ω))
    (hEq : ∀ (t : ℝ≥0) (i : Fin n), ∀ᵐ ω ∂P, X t ω i = X 0 ω i + W t ω i +
      ∫ v in (0:ℝ)..(t:ℝ), dysonRepulsion (X v ω) i) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, DysonPathOn (T:ℝ) (fun v => W v ω) (fun v => X v ω) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hDense := (ae_ball_iff hDc).2 fun t _ => ae_all_iff.2 fun i => hEq t i
  filter_upwards [hX,hW,hSimple,hDense] with ω hXω hWω hS hD
  intro T
  refine ⟨hXω.continuousOn, fun t _ => hS t, ?_⟩
  intro t ht i
  let f (u : ℝ≥0) := X u ω i
  let g (u : ℝ≥0) := X 0 ω i + W u ω i + ∫ v in (0:ℝ)..(u:ℝ), dysonRepulsion (X v ω) i
  have hf : Continuous f := ((continuous_apply i).comp hXω).comp NNReal.continuous_coe
  have hd := continuous_dysonRepulsion_coordinate hXω hS i
  have hI := intervalIntegral.continuous_primitive (μ:=volume) (fun a b => hd.intervalIntegrable a b) 0
  have hg : Continuous g := ((continuous_const.add ((continuous_apply i).comp hWω)).add hI).comp
    NNReal.continuous_coe
  have h := congr_fun (Continuous.ext_on hDd hf hg fun u hu => hD u hu i) t.toNNReal
  simpa only [f,g,Real.coe_toNNReal _ ht.1] using h

/-- `universalityperturbation2`: from an arbitrary deterministic simple start, the actual
ordered eigenvalues and a normalized Brownian signal solve the Dyson integral equation on
every compact horizon from time zero. The rank and time increment law is joint. -/
theorem exists_matrixBrownianDysonPath_simpleStart {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
    {x₀ : UpperEntries n} (hx₀ : StrictMono (ascendingGOEEigenvalue x₀)) :
    ∃ W : ℝ≥0 → Ω → Fin n → ℝ, (∀ i, IsBrownianReal (fun t ω => W t ω i) P) ∧
      (∀ (t : ℕ → ℝ≥0), Monotone t → ∀ m,
        HasLaw (fun ω (a : Fin m) i => W (t (a.val+1)) ω i - W (t a.val) ω i)
          (Measure.pi fun a : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 (t (a.val+1)-t a.val)) P) ∧
      ∀ᵐ ω ∂P, matrixBrownianShiftedEigenvalues B x₀ 0 0 ω = ascendingGOEEigenvalue x₀ ∧
        ∀ T : ℝ≥0, DysonPathOn (T:ℝ)
          (fun v i => Real.sqrt (2/(n:ℝ)) * W v.toNNReal ω i)
          (fun v => matrixBrownianShiftedEigenvalues B x₀ 0 v ω) := by
  obtain ⟨W,hW,hMod,hWlaw⟩ := exists_matrixBrownianRankContinuousZeroDriver hB hInd x₀
  refine ⟨W,hW,hWlaw,?_⟩
  let X := matrixBrownianShiftedEigenvalues B x₀ 0
  let Z := matrixBrownianRankZeroProcess hB hInd x₀
  let a := Real.sqrt (2/(n:ℝ))
  let c := Real.sqrt ((n:ℝ)/2)
  let signal (v : ℝ) (ω : Ω) (i : Fin n) := a * W v.toNNReal ω i
  let s (k : ℕ) : ℝ≥0 := 1/((k:ℝ≥0)+1)
  have hs (k : ℕ) : 0 < s k := by unfold s; positivity
  have hS : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hScale (i : Fin n) : a*c = 1 := by
    have hn : (0:ℝ)<n := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    unfold a c
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2/(n:ℝ))]
    have h : 2/(n:ℝ)*((n:ℝ)/2)=1 := by field_simp [hn.ne']
    rw [h, Real.sqrt_one]
  have hContX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    (ae_continuous_matrixBrownianShiftedUpper hB x₀ 0).mono fun ω hω =>
      (continuous_ascendingGOEEigenvalues n).comp hω
  have hContW : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => W t ω i) :=
    ae_all_iff.2 fun i => (hW i).cont
  have hWX : ∀ᵐ ω ∂P, Continuous (fun t => signal t ω) := hContW.mono fun ω hω =>
    continuous_pi fun i => ((hω i).comp continuous_real_toNNReal).const_mul a
  have hSimple := ae_matrixBrownianShiftedEigenvalues_simpleStart hB hInd hx₀
  have hEq (t : ℝ≥0) (i : Fin n) : ∀ᵐ ω ∂P, X t ω i = X 0 ω i + signal t ω i +
      ∫ v in (0:ℝ)..(t:ℝ), dysonRepulsion (X v ω) i := by
    by_cases ht : t = 0
    · subst t
      filter_upwards [(hW i).eval_zero_ae_eq_zero] with ω hω
      simp [signal,hω]
    · have htPos : 0 < t := pos_of_ne_zero ht
      have hShift (k : ℕ) : ∀ᵐ ω ∂P, s k ≤ t → X t ω i - X (s k) ω i =
          a * (W t ω i - W (s k) ω i) + ∫ v in (s k:ℝ)..(t:ℝ), dysonRepulsion (X v ω) i := by
        by_cases hk : s k ≤ t
        · let U := t-s k
          let L := matrixBrownianRankEndpointL2 hB hInd x₀ (hs k) U i
          have hL := Lp.coeFn_sub (matrixBrownianRankZeroEndpointL2 hB hInd x₀ i t)
            (matrixBrownianRankZeroEndpointL2 hB hInd x₀ i (s k))
          rw [matrixBrownianRankZeroEndpointL2_sub hB hInd x₀ i (hs k) hk] at hL
          filter_upwards [ae_eq_matrixBrownianShiftedEigenvalue_rankEndpoint hB hInd x₀ (hs k) U i,
            hMod t,hMod (s k),hL] with ω hEqω hWt hWs hLω
          intro _
          have hEnd : ((s k:ℝ)+(U:ℝ)) = t := by
            change (s k:ℝ) + ((t-s k:ℝ≥0):ℝ) = (t:ℝ)
            exact_mod_cast add_tsub_cancel_of_le hk
          have hDrift : (∫ v in (0:ℝ)..(U:ℝ),
                dysonRepulsion (matrixBrownianShiftedEigenvalues B x₀ (s k) v ω) i) =
              ∫ v in (s k:ℝ)..(t:ℝ), dysonRepulsion (X v ω) i := by
            calc
              _ = ∫ v in (0:ℝ)..(U:ℝ), dysonRepulsion (X ((s k:ℝ)+v) ω) i := by
                apply intervalIntegral.integral_congr
                intro v hv
                rw [uIcc_of_le (NNReal.coe_nonneg U)] at hv
                exact congrArg (fun z => dysonRepulsion z i)
                  (matrixBrownianShiftedEigenvalues_translate B x₀ (s k) hv.1 ω)
              _ = _ := by
                have h := intervalIntegral.integral_comp_add_left (a:=0) (b:=(U:ℝ))
                  (f:=fun u => dysonRepulsion (X u ω) i) (s k:ℝ)
                simpa only [add_zero,hEnd] using h
          have htEq : c*Z t ω i = W t ω i := congr_fun hWt i
          have hsEq : c*Z (s k) ω i = W (s k) ω i := congr_fun hWs i
          have hNoise : a*(W t ω i-W (s k) ω i) = L ω := by
            rw [← htEq, ← hsEq, ← mul_sub, ← mul_assoc, hScale i, one_mul]
            exact hLω.symm
          rw [matrixBrownianShiftedEigenvalues_translate B x₀ (s k) (NNReal.coe_nonneg U),
            matrixBrownianShiftedEigenvalues_translate B x₀ (s k) (by norm_num : (0:ℝ) ≤ 0),
            hEnd, add_zero, hDrift] at hEqω
          rw [hNoise]
          exact hEqω
        · exact ae_of_all _ (fun _ h => (hk h).elim)
      filter_upwards [hContX, hContW, hSimple, (hW i).eval_zero_ae_eq_zero,
        ae_all_iff.2 hShift] with ω hx hw hsp hW₀ hEqω
      let d (v : ℝ) := dysonRepulsion (X v ω) i
      have hd : Continuous d := continuous_dysonRepulsion_coordinate hx hsp i
      have hI := (intervalIntegral.continuous_primitive (μ:=volume) (fun a b => hd.intervalIntegrable a b) (t:ℝ)).neg
      have hInt : Continuous (fun u : ℝ => ∫ v in u..(t:ℝ), d v) := by
        have he : (fun u : ℝ => ∫ v in u..(t:ℝ), d v) = -(fun u : ℝ => ∫ v in (t:ℝ)..u, d v) := by
          funext u
          exact intervalIntegral.integral_symm (t:ℝ) u
        rw [he]
        exact hI
      let f (u : ℝ≥0) := X t ω i-X u ω i
      let g (u : ℝ≥0) := a*(W t ω i-W u ω i) + ∫ v in (u:ℝ)..(t:ℝ), d v
      have hf : Continuous f := continuous_const.sub (((continuous_apply i).comp hx).comp NNReal.continuous_coe)
      have hg : Continuous g := ((continuous_const.sub (hw i)).const_mul a).add
        (hInt.comp NNReal.continuous_coe)
      have he : (fun k => f (s k)) =ᶠ[atTop] (fun k => g (s k)) :=
        (hS.eventually_lt_const htPos).mono fun k hk => hEqω k hk.le
      have hh := tendsto_nhds_unique_of_eventuallyEq (hf.continuousAt.tendsto.comp hS)
        (hg.continuousAt.tendsto.comp hS) he
      have hh' : X t ω i-X 0 ω i = a*W t ω i + ∫ v in (0:ℝ)..(t:ℝ), d v := by
        simpa only [f,g,hW₀,sub_zero,NNReal.coe_zero] using hh
      have hSig : signal t ω i = a*W t ω i := by simp [signal,Real.toNNReal_coe]
      rw [hSig]
      linarith
  have hPath := ae_dysonPathOn_of_pointwise_integral_eq hContX hWX hSimple hEq
  filter_upwards [ae_matrixBrownianShiftedUpper_zero hB x₀,hPath] with ω h₀ hp
  exact ⟨congrArg ascendingGOEEigenvalue h₀,hp⟩

end LevyProbe
