module

public import Gaussian.LSYPaddedNativeEndpointCoupling
public import Gaussian.LSYPaddedAlignedRankSupport
public import Gaussian.FactorialCouplingAlignedRanks

/-! The source's native ordered-distinct observable after the common random shift. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal BigOperators

namespace LevyProbe
namespace DysonPaddedPairWindow

/-- The original two native observables are compared after the actual
common shift, on the finite shared active rank block. Padded dynamics
and the two deterministic energy centers enter via the given errors. -/
theorem norm_native_factorialSum_sub_shifted_le_of_padded
    {n radius k : ℕ} {Ω A : Type*} [MeasurableSpace Ω] [NormedAddCommGroup A]
    {P : Measure Ω} {Q : Measure (DysonPaddedBrownianSamples n)} {T : ℝ≥0}
    {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}
    (R : DysonPaddedPairWindow P Q T center outer gap d)
    (p : Ω × DysonPaddedBrownianSamples n) (t : Icc (0:ℝ) (T:ℝ))
    (lo hi : Bool → Fin (n+1)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (energy observed : Bool → ℝ) (positionError centerError : Bool → ℝ≥0)
    (parabolicShift : Fin (2*n+1) → ℝ) (nativeShift B : ℝ) (eFlow eShift : ℝ≥0)
    {F : (Fin k → ℝ) → A} {L : ℝ≥0} (hLip : LipschitzWith L F)
    {S : ℝ} (hSupport : ∀ v i, S < |v i| → F v = 0)
    (hLo : ∀ b, (lo b:ℝ) = (center b:ℝ)-(radius:ℝ))
    (hHi : ∀ b, (hi b:ℝ) = (center b:ℝ)+(radius:ℝ)) (hShiftBound : |nativeShift| ≤ B) :
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    let a := dysonPaddedEnergyScale n
    let sites := shortRangeIndexBlock (dysonPaddedMiddle n) radius
    let native (b : Bool) := R.nativePath b p t
    let padded (b : Bool) := R.normalizedTraceTrack (fun _ => 0) p
      (dysonPaddedEndpointLabel b).val (normalizedTime n t).val
    (∀ b, Monotone (native b)) →
    (∀ b, N*ρ*(native b (lo b)-energy b)+B < -S ∧ S < N*ρ*(native b (hi b)-energy b)-B) →
    (∀ b i, (dysonPaddedRank (center b)) i ∈ sites →
      |R.paddedEndpoint b p t (dysonPaddedRank (center b) i)-native b i| ≤ (positionError b:ℝ)) →
    (∀ b, |observed b-a*energy b| ≤ (centerError b:ℝ)) →
    (∀ j ∈ sites, |(padded true j-observed true)-(padded false j-observed false)-parabolicShift j| ≤ eFlow) →
    (∀ j ∈ sites, |M*ρ*parabolicShift j-nativeShift| ≤ eShift) →
    let error := M*ρ*(eFlow:ℝ)+(eShift:ℝ)+N*ρ*((positionError true:ℝ)+(positionError false:ℝ))+
      M*ρ*((centerError true:ℝ)+(centerError false:ℝ))
    ‖(∑ j : Fin k ↪ Fin (n+1), F (fun i => N*ρ*(native true (j i)-energy true)))-
      (∑ j : Fin k ↪ Fin (n+1), F (fun i => N*ρ*(native false (j i)-energy false)+nativeShift))‖ ≤
        (sites.card:ℝ)^k*((L:ℝ)*error) := by
  intro N M a sites native padded hMono hBrackets hPositions hCenters hFlow hShift error
  let embed (b : Bool) := (dysonPaddedRank (center b)).toEmbedding
  let xx (i : Fin (n+1)) := N*ρ*(native true i-energy true)
  let yy (i : Fin (n+1)) := N*ρ*(native false i-energy false)+nativeShift
  have hSize : 0 ≤ error := by unfold error N M; positivity
  have hNρ : 0 ≤ N*ρ := mul_nonneg (Nat.cast_nonneg _) hρ
  have hBand (b : Bool) : (Finset.Icc (lo b) (hi b)).map (embed b) = sites :=
    map_Icc_dysonPaddedRank_eq_shortRangeIndexBlock (center b) (lo b) (hi b) (hLo b) (hHi b)
  have hOutside (b : Bool) (i : Fin (n+1)) (hi' : embed b i ∉ sites) : i ∉ Finset.Icc (lo b) (hi b) := by
    intro hm
    exact hi' ((hBand b) ▸ Finset.mem_map.mpr ⟨i,hm,rfl⟩)
  have hNativeSite (b : Bool) (j : Fin (2*n+1)) (hj : j ∈ sites) :
      ∃ i, embed b i = j := by
    rw [← hBand b] at hj
    obtain ⟨i,_,hi'⟩ := Finset.mem_map.mp hj
    exact ⟨i,hi'⟩
  change ‖(∑ j : Fin k ↪ Fin (n+1), F (fun i => xx (j i)))-
      (∑ j : Fin k ↪ Fin (n+1), F (fun i => yy (j i)))‖ ≤ _
  apply norm_orderedFactorialSum_sub_le_of_aligned_local_coupling (embed true) (embed false)
    hLip hSize hSupport sites xx yy
  · intro i hi'
    have hB : |(0:ℝ)| ≤ B := by rw [abs_zero]; exact (abs_nonneg _).trans hShiftBound
    simpa only [xx,add_zero] using
      abs_unfolded_shifted_coordinate_gt_of_outside_rank_interval (hMono true) (lo true) (hi true)
        hNρ hB (hBrackets true).1 (hBrackets true).2 i (hOutside true i hi')
  · intro i hi'
    exact abs_unfolded_shifted_coordinate_gt_of_outside_rank_interval (hMono false) (lo false) (hi false)
      hNρ hShiftBound (hBrackets false).1 (hBrackets false).2 i (hOutside false i hi')
  · intro j hj
    obtain ⟨i,hi'⟩ := hNativeSite true j hj
    obtain ⟨l,hl⟩ := hNativeSite false j hj
    let rank (b : Bool) := if b then i else l
    have hRank (b : Bool) : dysonPaddedRank (center b) (rank b) = j := by cases b <;> assumption
    have hAligned : dysonPaddedRank (center true) (rank true) =
        dysonPaddedRank (center false) (rank false) := (hRank true).trans (hRank false).symm
    have hPoint := R.abs_native_centered_endpoint_sub_shift_le_of_padded p t rank ρ hρ energy observed
      (fun b => (positionError b:ℝ)) (fun b => (centerError b:ℝ)) (parabolicShift j) nativeShift eFlow eShift
      hAligned (fun b => hPositions b (rank b) ((hRank b).symm ▸ hj)) hCenters
      (by simpa only [padded,hRank true] using hFlow j hj) (hShift j hj)
    refine ⟨i,l,hi',hl,?_⟩
    change |N*ρ*(native true i-energy true)-(N*ρ*(native false l-energy false)+nativeShift)| ≤ error
    rw [sub_add_eq_sub_sub]
    exact hPoint

end DysonPaddedPairWindow
end LevyProbe
