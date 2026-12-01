module

public import Gaussian.FreeCauchyPrimitive
import Mathlib.Topology.Bases

/-! Joint time and energy continuity of the finite real boundary branch. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The finite physical characteristic on the real external axis. -/
def finiteFreeRealBranch (v : ι → ℝ) (s E : ℝ) : ℂ :=
  if hs : 0 < s then freeBranchPoint v hs (E : ℂ) else 0

@[simp] theorem finiteFreeRealBranch_of_pos (v : ι → ℝ) {s : ℝ} (hs : 0 < s) (E : ℝ) :
    finiteFreeRealBranch v s E = freeBranchPoint v hs (E : ℂ) := by
  rw [finiteFreeRealBranch,dite_eq_left hs]

private theorem closedCharacteristicDomain_mono_time (v : ι → ℝ) {r s : ℝ} (hrs : r ≤ s) :
    closedCharacteristicDomain v s ⊆ closedCharacteristicDomain v r := by
  intro w hw
  have hStep : r/(Fintype.card ι : ℝ) ≤ s/(Fintype.card ι : ℝ) :=
    div_le_div_of_nonneg_right hrs (Nat.cast_nonneg _)
  refine ⟨⟨hw.1.1,fun i => hStep.trans (hw.1.2 i)⟩,?_⟩
  exact (mul_le_mul_of_nonneg_right hStep (Finset.sum_nonneg fun i _ =>
    Complex.normSq_nonneg (inversePole v w i))).trans hw.2

private theorem continuousAt_inversePole_separated (v : ι → ℝ) {r : ℝ} (hr : 0 < r)
    {w : ℂ} (hw : w ∈ separatedFromPoles v r) (i : ι) : ContinuousAt (fun z => inversePole v z i) w := by
  have hCard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hPole := Complex.normSq_pos.mp ((div_pos hr hCard).trans_le (hw i))
  unfold inversePole
  exact (continuousAt_const.sub continuousAt_id).inv₀ hPole

private theorem continuousAt_stieltjesVector_separated (v : ι → ℝ) {r : ℝ} (hr : 0 < r)
    {w : ℂ} (hw : w ∈ separatedFromPoles v r) : ContinuousAt (stieltjesVector v) w := by
  unfold stieltjesVector
  exact continuousAt_const.mul (tendsto_finsetSum Finset.univ (fun i _ =>
    (continuousAt_inversePole_separated v hr hw i).tendsto))

/-- `universalityperturbation2`: the selected real branch is jointly
continuous at every strictly positive variance time, including edges.
The finite mass bound keeps nearby branches on a common pole-free domain. -/
theorem continuousAt_finiteFreeRealBranch (v : ι → ℝ) {s E : ℝ} (hs : 0 < s) :
    ContinuousAt (fun p : ℝ×ℝ => finiteFreeRealBranch v p.1 p.2) (s,E) := by
  let w (p : ℝ×ℝ) := finiteFreeRealBranch v p.1 p.2
  let r := s/2
  let R := |E|+1+Real.sqrt (s+1)
  let K := closedCharacteristicDomain v r ∩ Metric.closedBall (0:ℂ) R
  have hr : 0 < r := half_pos hs
  have hK : IsCompact K := (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
    ((isClosed_closedCharacteristicDomain v hr).inter Metric.isClosed_closedBall) inter_subset_right
  have hR₀ : s < s+1 := by linarith
  have hNear : ∀ᶠ p in 𝓝 (s,E), r < p.1 ∧ p.1 < s+1 ∧ |p.2-E| < 1 := by
    have hTime : Tendsto (fun p : ℝ×ℝ => p.1) (𝓝 (s,E)) (𝓝 s) := continuous_fst.continuousAt
    have hEnergy : Tendsto (fun p : ℝ×ℝ => p.2) (𝓝 (s,E)) (𝓝 E) := continuous_snd.continuousAt
    filter_upwards [hTime.eventually (Ioi_mem_nhds (half_lt_self hs)),hTime.eventually (Iio_mem_nhds hR₀),
      hEnergy.eventually (Metric.ball_mem_nhds E zero_lt_one)] with p hlo hhi hE
    exact ⟨hlo,hhi,by simpa only [Metric.mem_ball,Real.dist_eq] using hE⟩
  have hClosed (p : ℝ×ℝ) (hp : r < p.1) : w p ∈ closedCharacteristicDomain v p.1 := by
    change finiteFreeRealBranch v p.1 p.2 ∈ _
    rw [finiteFreeRealBranch_of_pos v (hr.trans hp)]
    exact freeBranchPoint_mem v (hr.trans hp) _
  have hChar (p : ℝ×ℝ) (hp : r < p.1) : characteristic v p.1 (w p) = (p.2:ℂ) := by
    change characteristic v p.1 (finiteFreeRealBranch v p.1 p.2) = _
    rw [finiteFreeRealBranch_of_pos v (hr.trans hp)]
    exact characteristic_freeBranchPoint v (hr.trans hp) (by rw [Complex.ofReal_im])
  have hIn : ∀ᶠ p in 𝓝 (s,E), w p ∈ K := by
    filter_upwards [hNear] with p hp
    refine ⟨closedCharacteristicDomain_mono_time v hp.1.le (hClosed p hp.1),?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    have hDisp : ‖w p-(p.2 : ℂ)‖ ≤ Real.sqrt p.1 := by
      change ‖finiteFreeRealBranch v p.1 p.2-(p.2:ℂ)‖ ≤ _
      rw [finiteFreeRealBranch_of_pos v (hr.trans hp.1)]
      exact norm_freeBranchPoint_sub_le_sqrt v (hr.trans hp.1) (by rw [Complex.ofReal_im])
    have hTri := norm_sub_le_norm_sub_add_norm_sub (w p) (p.2 : ℂ) 0
    rw [sub_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs] at hTri
    have hEnergy := abs_sub_le p.2 E 0
    rw [sub_zero,sub_zero] at hEnergy
    have hSqrt := Real.sqrt_le_sqrt hp.2.1.le
    dsimp only [R]
    linarith only [hTri,hDisp,hEnergy,hp.2.2,hSqrt]
  show Tendsto w (𝓝 (s,E)) (𝓝 (w (s,E)))
  refine hK.tendsto_nhds_of_unique_mapClusterPt hIn ?_
  intro z hz hCluster
  obtain ⟨seq,hZ,hSeq⟩ := hCluster.exists_seq_tendsto
  change Tendsto (fun j => w (seq j)) atTop (𝓝 z) at hZ
  have hS : Tendsto (fun j => (seq j).1) atTop (𝓝 s) := continuous_fst.continuousAt.tendsto.comp hSeq
  have hE : Tendsto (fun j => ((seq j).2 : ℂ)) atTop (𝓝 (E : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousAt.tendsto.comp hSeq
  have hLower : ∀ᶠ j in atTop, r < (seq j).1 := hS.eventually (Ioi_mem_nhds (half_lt_self hs))
  have hCard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hDom : z ∈ closedCharacteristicDomain v s := by
    refine ⟨⟨hz.1.1.1,?_⟩,?_⟩
    · intro i
      have hNorm : Tendsto (fun j => Complex.normSq ((v i:ℂ)-w (seq j))) atTop
          (𝓝 (Complex.normSq ((v i:ℂ)-z))) :=
        Complex.continuous_normSq.continuousAt.tendsto.comp (tendsto_const_nhds.sub hZ)
      exact le_of_tendsto_of_tendsto (hS.div_const _) hNorm
        (hLower.mono fun j hj => (hClosed (seq j) hj).1.2 i)
    · have hSum : Tendsto (fun j => ∑ i, Complex.normSq (inversePole v (w (seq j)) i)) atTop
          (𝓝 (∑ i, Complex.normSq (inversePole v z i))) := by
        apply tendsto_finsetSum
        intro i _
        exact (Complex.continuous_normSq.continuousAt.tendsto).comp
          ((continuousAt_inversePole_separated v hr hz.1.1.2 i).tendsto.comp hZ)
      exact le_of_tendsto ((hS.div_const (Fintype.card ι : ℝ)).mul hSum)
        (hLower.mono fun j hj => (hClosed (seq j) hj).2)
  have hM : Tendsto (fun j => stieltjesVector v (w (seq j))) atTop (𝓝 (stieltjesVector v z)) :=
    (continuousAt_stieltjesVector_separated v hr hz.1.1.2).tendsto.comp hZ
  have hSC : Tendsto (fun j => ((seq j).1 : ℂ)) atTop (𝓝 (s : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hS
  have hCharLim : Tendsto (fun j => characteristic v (seq j).1 (w (seq j))) atTop
      (𝓝 (characteristic v s z)) := hZ.sub (hSC.mul hM)
  have hCharZ : characteristic v s z = (E:ℂ) :=
    tendsto_nhds_unique (hCharLim.congr' (hLower.mono fun j hj => hChar (seq j) hj)) hE
  change z = finiteFreeRealBranch v s E
  rw [finiteFreeRealBranch_of_pos v hs]
  exact characteristic_injOn v hs hDom (freeBranchPoint_mem v hs _) (hCharZ.trans
    (characteristic_freeBranchPoint v hs (by rw [Complex.ofReal_im])).symm)

/-- The Stieltjes transform on the real boundary, with the same branch. -/
def finiteFreeRealStieltjes (v : ι → ℝ) (s E : ℝ) : ℂ :=
  stieltjesVector v (finiteFreeRealBranch v s E)

theorem continuousAt_finiteFreeRealStieltjes (v : ι → ℝ) {s E : ℝ} (hs : 0 < s) :
    ContinuousAt (fun p : ℝ×ℝ => finiteFreeRealStieltjes v p.1 p.2) (s,E) := by
  have hSep : finiteFreeRealBranch v s E ∈ separatedFromPoles v s := by
    rw [finiteFreeRealBranch_of_pos v hs]
    exact (freeBranchPoint_mem v hs (E:ℂ)).1.2
  exact (continuousAt_stieltjesVector_separated v hs hSep).tendsto.comp
    (continuousAt_finiteFreeRealBranch v (E := E) hs)

end LevyProbe
