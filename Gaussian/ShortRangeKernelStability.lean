module

public import Gaussian.ShortRangeKernel
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Continuous dependence of the finite linear evolution on the time-dependent rates. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators Matrix

namespace LevyProbe

/-- A finite generator is bounded by a uniform bound on its rates, in the sup norm. -/
theorem norm_shortRangeGenerator_le_of_rate_bound {ι : Type*} [Fintype ι]
    {rate : ι → ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hR : ∀ i j, ‖rate i j‖ ≤ M) (z : ι → ℝ) :
    ‖shortRangeGenerator rate z‖ ≤ (2*(Fintype.card ι:ℝ)*M)*‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  unfold shortRangeGenerator
  calc
    ‖∑ j, rate i j * (z j-z i)‖ ≤ ∑ j, ‖rate i j * (z j-z i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, M*(2*‖z‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      apply mul_le_mul (hR i j) _ (norm_nonneg _) hM
      calc
        ‖z j-z i‖ ≤ ‖z j‖ + ‖z i‖ := norm_sub_le _ _
        _ ≤ ‖z‖+‖z‖ := add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)
        _ = _ := by ring
    _ = _ := by rw [Finset.sum_const,Fintype.card, nsmul_eq_mul]; ring

private theorem shortRangeGenerator_sub_rates {ι : Type*} [Fintype ι]
    (A B : ι → ι → ℝ) (v : ι → ℝ) :
    shortRangeGenerator A v - shortRangeGenerator B v =
      shortRangeGenerator (fun i j => A i j - B i j) v := by
  funext i
  change (∑ j, A i j*(v j-v i)) - (∑ j, B i j*(v j-v i)) =
    ∑ j, (A i j-B i j)*(v j-v i)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A finite evolution with symmetric nonnegative rates is a contraction on initial vectors
in the sup norm. -/
theorem ShortRangeKernelOn.norm_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rate : ℝ → ι → ι → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hRate : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (v : ι → ℝ) :
    ‖(U s t).mulVec v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  unfold Matrix.mulVec dotProduct
  calc
    ‖∑ j, U s t i j*v j‖ ≤ ∑ j, ‖U s t i j*v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, U s t i j*‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      have hj := hU.nonneg hSym hRate hs ht i j
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hj]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) hj
    _ = ‖v‖ := by rw [← Finset.sum_mul,hU.sum_row hSym hRate hs ht i,one_mul]

/-- Two kernels with nearby rates take nearby values on the same initial data, uniformly
in the start-to-observation interval. -/
theorem ShortRangeKernelOn.dist_mulVec_le_of_rate_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ℝ → ι → ι → ℝ} {a b : ℝ} {U V : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn A a b U) (hV : ShortRangeKernelOn B a b V)
    (hSym : ∀ t ∈ Icc a b, ∀ i j, B t i j = B t j i)
    (hRate : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ B t i j) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hBnd : ∀ t ∈ Icc a b, ∀ i j, ‖A t i j‖ ≤ M)
    (hDiff : ∀ t ∈ Icc a b, ∀ i j, ‖A t i j-B t i j‖ ≤ ε)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (v : ι → ℝ) :
    dist ((U s t).mulVec v) ((V s t).mulVec v) ≤
      gronwallBound 0 (2*(Fintype.card ι:ℝ)*M) ((2*(Fintype.card ι:ℝ)*ε)*‖v‖) (t-s) := by
  let X (t : ℝ) := (U s t).mulVec v
  let Y (t : ℝ) := (V s t).mulVec v
  let D (t : ℝ) := X t-Y t
  let F (t : ℝ) := shortRangeGenerator (A t) (X t) - shortRangeGenerator (B t) (Y t)
  have hX := hU.solution_mulVec hs v
  have hY := hV.solution_mulVec hs v
  have hDC : ContinuousOn D (Icc s b) := hX.continuousOn.sub hY.continuousOn
  have hD (t : ℝ) (ht : t ∈ Ico s b) : HasDerivWithinAt D (F t) (Ici t) t :=
    ((hX t (Ico_subset_Icc_self ht)).sub (hY t (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  have hInit : ‖D s‖ ≤ 0 := by
    change ‖(U s s).mulVec v-(V s s).mulVec v‖ ≤ 0
    rw [hU.initial s hs,hV.initial s hs,sub_self,norm_zero]
  have hDerivBound (t : ℝ) (ht : t ∈ Ico s b) :
      ‖F t‖ ≤ (2*(Fintype.card ι:ℝ)*M)*‖D t‖ + (2*(Fintype.card ι:ℝ)*ε)*‖v‖ := by
    let R (i j : ι) := A t i j-B t i j
    have hId : F t = shortRangeGenerator (A t) (D t) + shortRangeGenerator R (Y t) := by
      unfold F D R
      rw [shortRangeGenerator_sub,← shortRangeGenerator_sub_rates]
      abel
    have hT : t ∈ Icc s b := Ico_subset_Icc_self ht
    have hIn : t ∈ Icc a b := Icc_subset_Icc_left hs.1 hT
    rw [hId]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_shortRangeGenerator_le_of_rate_bound hM (hBnd t hIn) _)
      ((norm_shortRangeGenerator_le_of_rate_bound hε (hDiff t hIn) _).trans
        (mul_le_mul_of_nonneg_left (hV.norm_mulVec_le hSym hRate hs hT v) (by positivity))))
  exact norm_le_gronwallBound_of_norm_deriv_right_le hDC hD hInit hDerivBound t ht

/-- A continuous family of rates on a compact parameter-time rectangle gives continuous
kernel evolution of each fixed starting vector. Only the comparison rates at the base
parameter need symmetry and nonnegativity. -/
theorem continuousAt_shortRangeKernel_mulVec_of_rates {J ι : Type*}
    [MetricSpace J] [CompactSpace J] [Fintype ι] [DecidableEq ι]
    {a b : ℝ} {A : J → ℝ → ι → ι → ℝ} {U : J → ℝ → ℝ → Matrix ι ι ℝ}
    (hA : Continuous (fun p : J × Icc a b => A p.1 p.2.val))
    (hU : ∀ α, ShortRangeKernelOn (A α) a b (U α)) (α : J)
    (hSym : ∀ t ∈ Icc a b, ∀ i j, A α t i j = A α t j i)
    (hRate : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ A α t i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (v : ι → ℝ) :
    ContinuousAt (fun β : J => (U β s t).mulVec v) α := by
  let R (p : J × Icc a b) := A p.1 p.2.val
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  obtain ⟨N,hN⟩ := (isCompact_range hA).isBounded.exists_norm_le
  let M := max N 0
  have hM : 0 ≤ M := le_max_right _ _
  have hBound (β : J) (u : ℝ) (hu : u ∈ Icc a b) (i j : ι) :
      ‖A β u i j‖ ≤ M := by
    let p : J × Icc a b := ⟨β,⟨u,hu⟩⟩
    have hp : ‖R p‖ ≤ N := hN (R p) (mem_range_self p)
    exact (norm_le_pi_norm (R p i) j).trans
      ((norm_le_pi_norm (R p) i).trans (hp.trans (le_max_left _ _)))
  let C (ε : ℝ) := gronwallBound 0 (2*(Fintype.card ι:ℝ)*M)
    ((2*(Fintype.card ι:ℝ)*ε)*‖v‖) (t-s)
  have hC : Continuous C := (gronwallBound_continuous_ε 0 (2*(Fintype.card ι:ℝ)*M) (t-s)).comp
    (by fun_prop)
  have hC0 : C 0 = 0 := by simp [C,gronwallBound_ε0_δ0]
  apply Metric.continuousAt_iff.2
  intro η hη
  obtain ⟨δ,hδ,hCδ⟩ := Metric.continuousAt_iff.1 hC.continuousAt η hη
  let ε := δ/2
  have hε : 0 < ε := by unfold ε; positivity
  have hSmall : C ε < η := by
    have hClose : dist ε 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_of_pos hε]
      unfold ε
      linarith
    have h := hCδ hClose
    rw [hC0,Real.dist_eq,sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hUC : UniformContinuous R := CompactSpace.uniformContinuous_of_continuous hA
  obtain ⟨r,hr,hR⟩ := Metric.uniformContinuous_iff.1 hUC ε hε
  refine ⟨r,hr,?_⟩
  intro β hβα
  have hDif (u : ℝ) (hu : u ∈ Icc a b) (i j : ι) : ‖A β u i j-A α u i j‖ ≤ ε := by
    let p : J × Icc a b := ⟨β,⟨u,hu⟩⟩
    let q : J × Icc a b := ⟨α,⟨u,hu⟩⟩
    have hp : dist p q < r := by
      change max (dist β α) (dist (⟨u,hu⟩ : Icc a b) ⟨u,hu⟩) < r
      rw [dist_self, max_eq_left dist_nonneg]
      exact hβα
    have hN : ‖R p-R q‖ < ε := by simpa only [dist_eq_norm] using hR hp
    exact (norm_le_pi_norm ((R p-R q) i) j).trans
      ((norm_le_pi_norm (R p-R q) i).trans hN.le)
  exact ((hU β).dist_mulVec_le_of_rate_diff (hU α) hSym hRate hM hε.le
    (hBound β) hDif hs ht v).trans_lt hSmall

end LevyProbe
