module

public import Gaussian.LSYNativeEndpointSupportProbability
public import Gaussian.LSYEndpointSupportMovingShift

/-! Native endpoint rigidity supplies the actual shifted support at exact rank offsets. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace LevyProbe

/-- At the original deformed endpoint, the two exact boundary offsets
bracket every shift of size at most the stated smaller power. The failure
bound holds for every realization of the original Gaussian matrix law. -/
theorem eventually_lsy_native_endpoint_aligned_shift_support
    {δ A q ξ β Q D S : ℝ} (hδ : 0 < δ) (hA : 1 < A)
    (hξ : 0 < ξ) (hξq : ξ < q) (hβq : β < q)
    (hqδ : q ≤ δ) (hQ : 0 ≤ Q) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g s : ℝ),
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      ((n+1:ℕ):ℝ)^δ*g ≤ s → s ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ center : Fin (n+1), |freeClassicalLocation u s center| ≤ G/8 →
      ∀ E ρ : ℝ, (1/A)/Real.pi ≤ ρ → ρ ≤ A/Real.pi →
      |freeClassicalLocation u s center-E| ≤ Q/((n+1:ℕ):ℝ) →
      let N := ((n+1:ℕ):ℝ)
      let k := ⌊N^q⌋₊
      ∃ lo hi : Fin (n+1),
        (lo:ℝ) = (center:ℝ)-(k:ℝ) ∧ (hi:ℝ) = (center:ℝ)+(k:ℝ) ∧
        ((Finset.Icc lo hi).card:ℝ) ≤ 3*N^q ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {x : Ω → Fin (n+1) → ℝ},
          HasLaw x ((gaussianFrom u s).map ascendingGOEEigenvalue) P →
          P.real {ω | ¬(N*ρ*(x ω lo-E)+N^β < -S ∧ S < N*ρ*(x ω hi-E)-N^β)} ≤ N^(-D) := by
  let c := (1/A)/Real.pi
  let M := A/Real.pi
  have hq : 0 < q := hξ.trans hξq
  have hc : 0 < c := by unfold c; positivity
  have hM : 0 < M := by unfold M; positivity
  have hRig := (tendsto_add_atTop_nat 1).eventually
    (eventually_gaussianFrom_classical_bulk_rigidity_arbitraryPowerTail hδ hA
      (q:=(1/4:ℝ)) (by norm_num) (by norm_num) hξ hD)
  filter_upwards [eventually_lsy_native_endpoint_classical_band hδ hA hq hqδ,hRig,
    eventually_lsy_endpoint_support_bracket_with_shift (d:=c) (D:=M) (M:=M) (C:=M*Q)
      (S:=S) (margin:=0) hq hξq hβq hc hM hM.le] with n hBand hRig hBracket
  intro u G g s hG hG₁ hg hReg hsLo hsHi hDiag center hNear E ρ hρL hρU hTarget N k
  obtain ⟨_,_,lo,hi,hLoOffset,hHiOffset,hLo,hHi,hGapL,hGapU,hSize⟩ :=
    hBand u G g s hG hG₁ hg hReg hsLo hsHi hDiag center hNear
  have hN : 0 < N := by unfold N; positivity
  have hρ : 0 < ρ := hc.trans_le hρL
  let γ := freeClassicalLocation u s
  have hCenter : |N*ρ*(γ center-E)| ≤ M*Q := by
    rw [abs_mul,abs_of_pos (mul_pos hN hρ)]
    calc
      _ ≤ N*ρ*(Q/N) := mul_le_mul_of_nonneg_left hTarget (mul_pos hN hρ).le
      _ = ρ*Q := by field_simp [hN.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hρU hQ
  refine ⟨lo,hi,hLoOffset,hHiOffset,hSize,?_⟩
  intro Ω _ P _ x hX
  let bad : Set (Fin (n+1) → ℝ) := {w | ¬(N*ρ*(w lo-E)+N^β < -S ∧ S < N*ρ*(w hi-E)-N^β)}
  have hBad : MeasurableSet bad := by
    let success : Set (Fin (n+1) → ℝ) := {w | N*ρ*(w lo-E)+N^β < -S ∧ S < N*ρ*(w hi-E)-N^β}
    have hEval (i : Fin (n+1)) : Measurable (fun w : Fin (n+1) → ℝ => w i) := measurable_pi_apply i
    have hSuccess : MeasurableSet success := (measurableSet_lt
      ((((hEval lo).sub_const E).const_mul _).add_const _) measurable_const).inter
      (measurableSet_lt measurable_const ((((hEval hi).sub_const E).const_mul _).sub_const _))
    exact hSuccess.compl
  change P.real (x ⁻¹' bad) ≤ _
  rw [← map_measureReal_apply_of_aemeasurable hX.aemeasurable hBad,hX.map_eq,
    map_measureReal_apply (continuous_ascendingGOEEigenvalues (n+1)).measurable hBad]
  let _ : IsProbabilityMeasure (gaussianFrom u s) := gaussianFrom_probability _ _
  refine (measureReal_mono ?_).trans (hRig u G g s hG hG₁ hg hReg hsLo hsHi hDiag)
  intro y hy
  by_contra hGood
  have hQuarter : (1/4:ℝ)*G = G/4 := by ring
  have hAt (i : Fin (n+1)) (hi' : γ i ∈ Icc (-(G/4)) (G/4)) :
      |ascendingGOEEigenvalue y i-γ i| ≤ N^(ξ-1) := by
    apply le_of_lt (lt_of_not_ge fun h => hGood ⟨i,?_,h⟩)
    simpa only [hQuarter] using hi'
  have hP : 0 ≤ N^β := Real.rpow_nonneg hN.le _
  have hOne (shift : ℝ) (hShift : |shift| ≤ N^β) :=
    hBracket ρ E (γ center) (γ lo) (γ hi) (ascendingGOEEigenvalue y lo) (ascendingGOEEigenvalue y hi)
      shift hρL hρU hCenter hShift hGapL hGapU (hAt lo hLo) (hAt hi hHi)
  have hLeft := (hOne (N^β) (by rw [abs_of_nonneg hP])).1
  have hRight := (hOne (-(N^β)) (by rw [abs_neg,abs_of_nonneg hP])).2
  have hNo : ¬(N*ρ*(ascendingGOEEigenvalue y lo-E)+N^β < -S ∧
      S < N*ρ*(ascendingGOEEigenvalue y hi-E)-N^β) := hy
  exact hNo ⟨by simpa only [sub_zero] using hLeft,by simpa only [add_zero, ← sub_eq_add_neg] using hRight⟩

end LevyProbe
