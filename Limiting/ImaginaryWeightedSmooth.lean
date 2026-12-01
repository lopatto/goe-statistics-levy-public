module

public import Limiting.SmoothWeightedUpsilon
public import Limiting.ImaginaryRadialBounds

/-! Large imaginary height contracts the weighted angular difference from a constant. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

/-- The angular comparison with a constant gains the same inverse-height power
as the radial integral, including in the weighted derivative component. -/
theorem exists_norm_smoothWeightedUpsilonProfile_imaginary_sub_const_le {β r : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a η : ℝ} (ha : 0 < a) (hη : 0 < η)
      {H d : ℝ → ℂ} (hH : Continuous H) (hd : Continuous d)
      (hHd : ∀ x, HasDerivAt H (d x) x) (c : ℂ)
      (_hFloor : ∀ x ∈ Icc 0 1, a ≤ (H x).re) (_hc : a ≤ c.re),
      let hh : 0 ≤ (η : ℂ).re := by simpa only [Complex.ofReal_re] using hη.le
      ‖smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh hH hd hHd -
        smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh continuous_const continuous_const
          (fun x => hasDerivAt_const x c)‖ ≤
        C * η^(-(β+β)) *
          ‖angularC1Pair hr hH hd - angularC1Pair hr
            (show Continuous (fun _ : ℝ => c) from continuous_const)
            (show Continuous (fun _ : ℝ => (0 : ℂ)) from continuous_const)‖ := by
  obtain ⟨A, hA, hOp⟩ := exists_norm_angularBetaOperator_le_of_weightedGraph hβ hβ₁ hr hr₁
  obtain ⟨B, hB, hTrans⟩ := exists_norm_weighted_angularBetaTransition_le hβ hβ₁ hr hr₁
  let k := angularBetaDerivativeCoefficient β
  let C := max A (‖k‖*B) * (β*Real.Gamma (β+β))
  have hΓ : 0 < Real.Gamma (β+β) := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro a η ha hη H d hH hd hHd c hFloor hc hh
  let G : ℝ → ℂ := fun _ => c
  let e : ℝ → ℂ := fun _ => 0
  have hG : Continuous G := continuous_const
  have he : Continuous e := continuous_const
  have hGe (x : ℝ) : HasDerivAt G (e x) x := hasDerivAt_const x c
  let F := angularC1Pair hr hH hd
  let F' := angularC1Pair hr hG he
  let t := ‖F-F'‖
  let T := β * η^(-(β+β)) * Real.Gamma (β+β)
  have hT : 0 ≤ T := by unfold T; positivity
  let J := angularSmoothRadial β a (η : ℂ) H
  let J' := angularSmoothRadial β a (η : ℂ) G
  let P := angularSmoothRadialDerivative β a (η : ℂ) H d
  let P' := angularSmoothRadialDerivative β a (η : ℂ) G e
  have hJ : Continuous J := continuous_angularSmoothRadial hβ ha hh hH hd hHd
  have hJ' : Continuous J' := continuous_angularSmoothRadial hβ ha hh hG he hGe
  have hP : Continuous P := continuous_angularSmoothRadialDerivative hβ ha hh hH hd hHd
  have hP' : Continuous P' := continuous_angularSmoothRadialDerivative hβ ha hh hG he hGe
  let R := angularC1Pair hr hJ hP
  let R' := angularC1Pair hr hJ' hP'
  let Q := angularC1Pair hr (hJ.sub hJ') (hP.sub hP')
  have hDer := hasDerivAt_angularSmoothRadial hβ ha hh hH hd hHd
  have hDer' := hasDerivAt_angularSmoothRadial hβ ha hh hG he hGe
  have hR : R ∈ angularWeightedGraphSpace hr₁ := angularC1Pair_mem_graph hr hr₁ hJ hP hDer
  have hR' : R' ∈ angularWeightedGraphSpace hr₁ := angularC1Pair_mem_graph hr hr₁ hJ' hP' hDer'
  have hQ : Q ∈ angularWeightedGraphSpace hr₁ :=
    angularC1Pair_mem_graph hr hr₁ (hJ.sub hJ') (hP.sub hP') (fun x => (hDer x).sub (hDer' x))
  have hVal {x : ℝ} (hx : x ∈ Icc 0 1) : ‖J x-J' x‖ ≤ T*t := by
    have hV : ‖H x-G x‖ ≤ t :=
      (((F-F').1).norm_coe_le_norm ⟨x,hx⟩).trans (le_max_left _ _)
    exact (norm_angularSmoothRadial_ofReal_sub_le hβ ha.le hη (hFloor x hx) hc).trans
      (mul_le_mul_of_nonneg_left hV hT)
  have hDW {x : ℝ} (hx : x ∈ Icc 0 1) :
      ‖(angularCenterWeight x^r : ℝ) • (P x-P' x)‖ ≤ T*t := by
    have hP0 : P' x = 0 := by
      unfold P' angularSmoothRadialDerivative e
      rw [angularPositiveRateDerivative_eq (show a ≤ (G x).re from hc)]
      simp
    rw [hP0, sub_zero]
    have hD : ‖(angularCenterWeight x^r : ℝ) • d x‖ ≤ t := by
      have h : ‖(F-F').2 ⟨x,hx⟩‖ ≤ t :=
        (((F-F').2).norm_coe_le_norm ⟨x,hx⟩).trans (le_max_right _ _)
      change ‖((angularCenterWeight x^r : ℝ) : ℂ) * d x - _ * (0:ℂ)‖ ≤ _ at h
      simpa only [mul_zero,sub_zero,Complex.real_smul] using h
    exact (norm_weightedAngularSmoothRadialDerivative_ofReal_le hβ ha.le hη (hFloor x hx)).trans
      (mul_le_mul_of_nonneg_left hD hT)
  have hQNorm : ‖Q‖ ≤ T*t := by
    have h₁ : ‖Q.1‖ ≤ T*t := (ContinuousMap.norm_le _ (by positivity)).2 fun x => hVal x.property
    have h₂ : ‖Q.2‖ ≤ T*t := (ContinuousMap.norm_le _ (by positivity)).2 fun x => by
      change ‖((angularCenterWeight (x : ℝ)^r : ℝ) : ℂ)*(P x-P' x)‖ ≤ _
      rw [← Complex.real_smul]
      exact hDW x.property
    exact max_le h₁ h₂
  have hEval {K E : ℝ → ℂ} (hK : Continuous K) (hE : Continuous E) :
      EqOn K (fun v => (angularC1Pair hr hK hE).1 (clampAngularSegment v)) (Icc 0 1) := by
    intro x hx
    change K x = (angularC1Pair hr hK hE).1 (clampAngularSegment x)
    rw [show clampAngularSegment x = ⟨x,hx⟩ from clampAngularSegment_coe ⟨x,hx⟩]
    rfl
  let S := smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh hH hd hHd -
    smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh hG he hGe
  have hFactor : C*η^(-(β+β))*t = max A (‖k‖*B)*(T*t) := by unfold C T; ring
  change max ‖S.1‖ ‖S.2‖ ≤ C*η^(-(β+β))*t
  rw [hFactor]
  apply max_le
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    change ‖angularBetaOperator β J x - angularBetaOperator β J' x‖ ≤ _
    rw [← angularBetaOperator_sub_of_weightedGraph hβ hβ₁ hr hr₁ x.property R R' hR hR' J J'
      (hEval hJ hP) (hEval hJ' hP')]
    exact ((hOp x x.property Q hQ _ (hEval (hJ.sub hJ') (hP.sub hP'))).trans
      (mul_le_mul_of_nonneg_left hQNorm hA)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    let w := angularCenterWeight (x : ℝ)^r
    change ‖(w : ℂ)*(k*angularBetaTransition β P x) -
      (w : ℂ)*(k*angularBetaTransition β P' x)‖ ≤ _
    rw [← mul_sub,← mul_sub,← angularBetaTransition_sub hβ hβ₁ hP hP' x.property]
    rw [← mul_assoc,mul_comm (w : ℂ) k,mul_assoc,norm_mul,← Complex.real_smul]
    have h := hTrans ((hP.sub hP').measurable) (mul_nonneg hT (norm_nonneg _)) (fun _ hx => hDW hx) x x.property
    calc
      _ ≤ ‖k‖ * (B*(T*t)) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = (‖k‖*B)*(T*t) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end LevyProbe
