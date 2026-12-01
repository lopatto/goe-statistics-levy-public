module

public import Gaussian.SchurFluctuationAveragingResponse
public import Gaussian.WeakDiagonalMesh
import Gaussian.GOEConditioning

/-! Transfer the Schur good event to the signed-average trace response. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace LevyProbe

/-- A weak trace neighborhood bounds the actual Schur error scale on the
Gaussian good event, including the diagonal fluctuation and the trace deletion. -/
theorem deformedDiagonalSchurError_le_of_traceNear_and_good {n : ℕ} (u y : UpperEntries n)
    (i : Fin n) {s E η A c R L : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hc : 0 < c)
    (hL : 1 ≤ L) (hNη : 1 ≤ (n : ℝ)*η) :
    let w := subordinatePoint u s E η
    let m₀ := freeStieltjes u s E η
    let C := 4*(1+1/c)+200000*Real.sqrt (A+R+2)/c+2/c
    let ξ := C*L^2/Real.sqrt ((n : ℝ)*η)
    c ≤ m₀.im → m₀.im ≤ A →
    ‖traceResolvent y E η-m₀‖ ≤ R →
    ‖deformedDiagonalSchurError u y s i E η‖ ≤ deformedDiagonalSchurThreshold y s i E η L →
    ‖deformedDiagonalSchurError u y s i E η‖ ≤ w.im*ξ := by
  intro w m₀ C ξ hLow hUp hNear hSchur
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hHeight : η+c*s ≤ w.im := by
    change _ ≤ (subordinatePoint u s E η).im
    rw [subordinatePoint_im]
    have h := mul_le_mul_of_nonneg_left hLow hs
    change s*c ≤ s*(freeStieltjes u s E η).im at h
    linarith only [h]
  have hTrace : (traceResolvent y E η).im ≤ A+R := by
    have h := (Complex.im_le_norm (traceResolvent y E η-m₀)).trans hNear
    rw [Complex.sub_im] at h
    linarith only [h,hUp]
  have hRank := norm_traceResolvent_sub_active_le hn y {i} E η hη
  rw [← normalizedMinorResolventTrace_eq_activeTrace y i E η hη.ne',
    Finset.card_singleton,Nat.cast_one,mul_one,norm_sub_rev] at hRank
  have hDiff := (Complex.im_le_norm _).trans hRank
  rw [Complex.sub_im] at hDiff
  have hTwo : 2/((n : ℝ)*η) ≤ 2 := (div_le_iff₀ (mul_pos hN hη)).2 (by
    linarith only [hNη])
  have hMinor : (normalizedMinorResolventTrace y i E η).im ≤ A+R+2 := by
    linarith only [hTrace,hDiff,hTwo]
  refine hSchur.trans ?_
  unfold deformedDiagonalSchurThreshold ξ
  exact (deformedDiagonalSchurThreshold_le hN hη hs hc hL hNη hHeight hMinor).trans_eq (by
    unfold C; ring)

/-- For `universalityperturbation2`, convert the actual Gaussian Schur good-event
estimate, a weak trace tail, and the signed-average moment into a sharper trace
tail. The variance-time and height scales are kept distinct. -/
theorem measureReal_gaussianFrom_traceResponse_gt_le {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E η : ℝ} (hs : 0 < s) (hη : 0 < η) (hNη : 1 ≤ (n : ℝ)*η)
    {A c b R D L t P : ℝ} (hc : 0 < c) (hb : 0 < b) (hD : 0 ≤ D)
    (hL : 1 ≤ L) (ht : 0 < t) :
    let μ := gaussianFrom u s
    let w := subordinatePoint u s E η
    let m₀ := freeStieltjes u s E η
    let d := fun i => symmetricFill u i i
    let C := 4*(1+1/c)+200000*Real.sqrt (A+R+2)/c+2/c
    let ξ := C*L^2/Real.sqrt ((n : ℝ)*η)
    let avg := fun y => ∑ i, (inversePole d w i)^2/(n : ℂ)*deformedDiagonalSchurError u y s i E η
    c ≤ m₀.im → m₀.im ≤ A →
    b ≤ (characteristicSlope d s w).re →
    D*ξ ≤ R → (D/c+1)*ξ ≤ 1/2 →
    μ.real {y | D*ξ < ‖traceResolvent y E η-m₀‖} ≤ P →
    MemLp avg 2 μ →
    μ.real {y | (t+2*A*((D/c+1)*ξ)^2)/b < ‖traceResolvent y E η-m₀‖} ≤
      P + (n : ℝ)*4*Real.exp (-L^2) + (∫ y, ‖avg y‖^2 ∂μ)/t^2 := by
  intro μ w m₀ d C ξ avg hLow hUp hSlope hNearR hSmall hTail hAvg
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  let U : Set (UpperEntries n) := {y | D*ξ < ‖traceResolvent y E η-m₀‖}
  let V : Set (UpperEntries n) := {y | ∃ i, deformedDiagonalSchurThreshold y s i E η L <
    ‖deformedDiagonalSchurError u y s i E η‖}
  have hξ : 0 ≤ ξ := by unfold ξ C; positivity
  have hV : μ.real V ≤ (n : ℝ)*4*Real.exp (-L^2) := by
    have h := measureReal_deformedDiagonal_grid_schurFailure_le u hDiag hs hL
      (fun _ : Unit => E) (fun _ => η) (fun _ => hη)
    simpa only [Fintype.card_unit,Nat.cast_one,one_mul,exists_const] using h
  have hNear (y : UpperEntries n) (hy : y ∉ U ∪ V) : ‖traceResolvent y E η-m₀‖ ≤ D*ξ :=
    le_of_not_gt fun h => hy (Or.inl h)
  have hErr (y : UpperEntries n) (hy : y ∉ U ∪ V) (i : Fin n) :
      ‖deformedDiagonalSchurError u y s i E η‖ ≤ w.im*ξ :=
    deformedDiagonalSchurError_le_of_traceNear_and_good u y i hs.le hη hc hL hNη
      hLow hUp ((hNear y hy).trans hNearR) (le_of_not_gt fun hi => hy (Or.inr ⟨i,hi⟩))
  exact (measureReal_deformedTrace_sub_freeStieltjes_gt_le_signedSchurAverage hn u hDiag μ
    hs.le hη hc hb hD hξ ht hSmall hLow hUp hSlope hNear hErr hAvg).trans
    (add_le_add ((measureReal_union_le U V).trans (add_le_add hTail hV)) le_rfl)

end LevyProbe
