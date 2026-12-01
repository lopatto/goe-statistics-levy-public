module

public import Gaussian.MatrixBrownianDysonEigenvalueLimit
public import Gaussian.MatrixBrownianRankProcess
public import Gaussian.DysonCommonSignal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The real Dyson integral equation on every compact interval after positive time. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the actual positive-time eigenvalue increment equals the
rank endpoint and the integrated reciprocal-gap drift, almost surely. -/
theorem ae_eq_matrixBrownianShiftedEigenvalue_rankEndpoint {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n)
    {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0) (i : Fin n) :
    ∀ᵐ ω ∂P, matrixBrownianShiftedEigenvalues B x₀ s T ω i - matrixBrownianShiftedEigenvalues B x₀ s 0 ω i =
      matrixBrownianRankEndpointL2 hB hInd x₀ hs T i ω +
        ∫ v in (0:ℝ)..(T:ℝ), dysonRepulsion (matrixBrownianShiftedEigenvalues B x₀ s v ω) i := by
  have hLocal (R a : ℕ) := ae_eq_matrixBrownianShiftedEigenvalue_rankEndpoint_of_mem_compact
    hB hInd x₀ hs T i (isCompact_dysonLogSafeSet n R (1/((a:ℝ)+1)))
    (fun _ hx => strictMono_ascendingGOEEigenvalue_of_mem_dysonLogSafeSet (by positivity) hx)
  have hAll := ae_all_iff.2 fun R => ae_all_iff.2 fun a => hLocal R a
  filter_upwards [hAll, ae_continuous_matrixBrownianShiftedUpper hB x₀ s,
    ae_matrixBrownian_simple_positive hB hInd x₀] with ω hω hCont hSimple
  let x (v : ℝ) := matrixBrownianShiftedUpper B x₀ s v ω
  let V (v : ℝ) := ascendingGOEVandermondeSq (x v)
  have hV : Continuous V := (continuous_ascendingGOEVandermondeSq n).comp hCont
  have hPos (v : ℝ) : 0 < V v := dysonVandermondeSq_pos
    (hSimple (s+v.toNNReal) (hs.trans_le le_self_add)).injective
  have hT : (0:ℝ) ≤ (T:ℝ) := T.property
  obtain ⟨b, hb, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) hV.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=(T:ℝ))).exists_bound_of_continuousOn hCont.continuousOn
  obtain ⟨R, hR⟩ := exists_nat_ge M
  obtain ⟨a, ha⟩ := exists_nat_ge (V b)⁻¹
  have hA : 1/((a:ℝ)+1) ≤ V b := by
    calc
      _ ≤ 1/(V b)⁻¹ := one_div_le_one_div_of_le (inv_pos.2 (hPos b))
        (ha.trans (le_add_of_nonneg_right zero_le_one))
      _ = _ := by simp
  refine hω R a fun v hv => ?_
  exact ⟨(hM v hv).trans hR, hA.trans (hMin hv)⟩

/-- `universalityperturbation2`: on each positive-time compact interval, the actual ordered
matrix eigenvalues solve the real Dyson equation with their continuous common rank signal. -/
theorem exists_matrixBrownianShiftedDysonPath {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
    (x₀ : UpperEntries n) {s : ℝ≥0} (hs : 0 < s) :
    ∃ W : Fin n → ℝ≥0 → Ω → ℝ, (∀ i, IsBrownianReal (W i) P) ∧
      (∀ t i, (fun ω => Real.sqrt ((n:ℝ)/2) *
        matrixBrownianRankEndpointProcess hB hInd x₀ hs t ω i) =ᵐ[P] W i t) ∧
      ∀ᵐ ω ∂P, ∀ T : ℝ≥0, DysonPathOn (T:ℝ)
        (fun v i => Real.sqrt (2/(n:ℝ)) * W i v.toNNReal ω)
        (fun v => matrixBrownianShiftedEigenvalues B x₀ s v ω) := by
  obtain ⟨W, hW, hMod⟩ := exists_matrixBrownianRankContinuousDriver hB hInd x₀ hs
  refine ⟨W, hW, hMod, ?_⟩
  have hPath (T : ℝ≥0) : ∀ᵐ ω ∂P, DysonPathOn (T:ℝ)
      (fun v i => Real.sqrt (2/(n:ℝ)) * W i v.toNNReal ω)
      (fun v => matrixBrownianShiftedEigenvalues B x₀ s v ω) := by
    let eigenvalues := matrixBrownianShiftedEigenvalues B x₀ s
    let J := Icc (0:ℝ) (T:ℝ)
    let a := Real.sqrt (2/(n:ℝ))
    let c := Real.sqrt ((n:ℝ)/2)
    have hc (i : Fin n) : a*c = 1 := by
      have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
      unfold a c
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 2/(n:ℝ))]
      have h : 2/(n:ℝ) * ((n:ℝ)/2) = 1 := by field_simp [hn.ne']
      rw [h, Real.sqrt_one]
    have hEq (t : ℝ) (ht : t ∈ J) (i : Fin n) : ∀ᵐ ω ∂P,
        eigenvalues t ω i = eigenvalues 0 ω i + a*W i t.toNNReal ω + ∫ v in (0:ℝ)..t, dysonRepulsion (eigenvalues v ω) i := by
      filter_upwards [ae_eq_matrixBrownianShiftedEigenvalue_rankEndpoint hB hInd x₀ hs t.toNNReal i,
        hMod t.toNNReal i] with ω hE hWc
      have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
      rw [hcoe] at hE
      have hScale : a*W i t.toNNReal ω = matrixBrownianRankEndpointL2 hB hInd x₀ hs t.toNNReal i ω := by
        change c * matrixBrownianRankEndpointL2 hB hInd x₀ hs t.toNNReal i ω = W i t.toNNReal ω at hWc
        rw [← hWc, ← mul_assoc, hc i, one_mul]
      rw [hScale]
      linarith
    obtain ⟨D, hDc, hDJ, hJD⟩ := TopologicalSpace.exists_countable_dense_subset J
    have hOnD := (ae_ball_iff hDc).2 fun t ht => ae_all_iff.2 fun i => hEq t (hDJ ht) i
    have hWC := ae_all_iff.2 fun i => (hW i).cont
    filter_upwards [ae_continuous_matrixBrownianShiftedUpper hB x₀ s,
      ae_matrixBrownian_simple_positive hB hInd x₀, hWC, hOnD] with ω hCont hSimple hWC hED
    have hEigenContinuous : Continuous (fun v => eigenvalues v ω) := (continuous_ascendingGOEEigenvalues n).comp hCont
    have hStrict (v : ℝ) : StrictMono (eigenvalues v ω) := hSimple (s+v.toNNReal) (hs.trans_le le_self_add)
    refine ⟨hEigenContinuous.continuousOn, fun t _ => hStrict t, ?_⟩
    intro t ht i
    let f (v : ℝ) := eigenvalues v ω i
    let g (v : ℝ) := eigenvalues 0 ω i + a*W i v.toNNReal ω + ∫ u in (0:ℝ)..v, dysonRepulsion (eigenvalues u ω) i
    have hf : Continuous f := (continuous_apply i).comp hEigenContinuous
    have hd : Continuous (fun v => dysonRepulsion (eigenvalues v ω) i) := by
      apply Continuous.const_mul _ _
      refine continuous_finsetSum _ fun j hj => ?_
      have hj' : Continuous (fun v => eigenvalues v ω j) := (continuous_apply j).comp hEigenContinuous
      exact (hf.sub hj').inv₀ fun v => sub_ne_zero.mpr
        (fun he => (Finset.ne_of_mem_erase hj).symm ((hStrict v).injective he))
    have hg : Continuous g := by
      unfold g
      exact (continuous_const.add (((hWC i).comp continuous_real_toNNReal).const_mul a)).add
        (intervalIntegral.continuous_primitive (fun _ _ => hd.intervalIntegrable _ _) 0)
    exact (Set.EqOn.of_subset_closure (f:=f) (g:=g) (fun v hv => hED v hv i)
      hf.continuousOn hg.continuousOn hDJ hJD) ht
  have hAll := ae_all_iff.2 (fun N : ℕ => hPath (N:ℝ≥0))
  filter_upwards [hAll] with ω hω
  intro T
  obtain ⟨N, hN⟩ := exists_nat_ge T
  have hSub : Icc (0:ℝ) (T:ℝ) ⊆ Icc (0:ℝ) (N:ℝ) :=
    Icc_subset_Icc_right (by exact_mod_cast hN)
  exact ⟨(hω N).continuousOn.mono hSub, fun t ht => (hω N).strictMono t (hSub ht),
    fun t ht => (hω N).integral_eq t (hSub ht)⟩

end LevyProbe
