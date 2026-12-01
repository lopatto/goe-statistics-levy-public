module

public import Gaussian.DysonInterpolationPolynomialTimeMesh
public import Gaussian.InterpolationTraceUniformBudget
import Gaussian.SpectralVectorContinuity

/-! A single deterministic time mesh controls the real endpoint traces. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

universe u

namespace LevyProbe

/-- Passing from the left time endpoints to the entire path preserves the
inverse-height scale, with no restriction on the energy set. -/
theorem measureReal_endpointRealTrace_bad_le_of_timeGrid
    {n : ℕ} (hn : 4 ≤ n) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x : Ω → ℝ → Fin n → ℝ) (m : ℝ → ℝ → ℝ → ℝ) (J I : Set ℝ)
    {T W ε R₁ R₂ : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hε : 0 ≤ ε)
    (hI : ∀ η ∈ I, (n : ℝ)⁻¹ ≤ η) :
    let τ := ((n : ℝ)^16)⁻¹
    let S := fun j : Fin (n^16+1) => intervalGridPoint 0 T (n^16) j
    P.real {ω | ∃ j : Fin (n^16+1), ∃ t ∈ Icc (S j) (S j+τ),
      ∃ i : Fin n, ((n : ℝ)^3)⁻¹ < |x ω t i-x ω (S j) i|} ≤ R₁ →
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc s (s+τ), ∀ E ∈ J, ∀ η ∈ I,
      |m t E η-m s E η| ≤ (t-s)/η^3) →
    (∀ s ∈ Icc (0 : ℝ) T, P.real {ω | ∃ E ∈ J, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
      W*(n : ℝ)^ε/((n : ℝ)*η) < |(stieltjesVector (x ω s) z).re-m s E η|} ≤ R₂) →
    P.real {ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ E ∈ J, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
      (W+1)*(n : ℝ)^ε/((n : ℝ)*η) < |(stieltjesVector (x ω t) z).re-m t E η|} ≤
      R₁+((n^16+1 : ℕ) : ℝ)*R₂ := by
  intro τ S hMotion hRef hNode
  let N : ℝ := n
  have hn₀ : 0 < n := by omega
  have hN₄ : 4 ≤ N := by unfold N; exact_mod_cast hn
  have hN : 0 < N := Nat.cast_pos.mpr hn₀
  have hN₁ : 1 ≤ N := by linarith only [hN₄]
  let F := {ω | ∃ j : Fin (n^16+1), ∃ t ∈ Icc (S j) (S j+τ),
    ∃ i : Fin n, (N^3)⁻¹ < |x ω t i-x ω (S j) i|}
  let A (j : Fin (n^16+1)) :=
    {ω | ∃ E ∈ J, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
      W*N^ε/(N*η) < |(stieltjesVector (x ω (S j)) z).re-m (S j) E η|}
  have hS (j : Fin (n^16+1)) : S j ∈ Icc (0 : ℝ) T :=
    intervalGridPoint_mem_Icc hT (pow_pos hn₀ _) j
  have hAb : P.real (⋃ j, A j) ≤ ((n^16+1 : ℕ) : ℝ)*R₂ := by
    refine (measureReal_iUnion_fintype_le A).trans ?_
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n^16+1)))) (fun j _ => hNode (S j) (hS j))
    simpa only [A,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  refine ((measureReal_mono (s₂ := F ∪ ⋃ j, A j) ?_).trans (measureReal_union_le _ _)).trans
    (add_le_add hMotion hAb)
  rintro ω ⟨t,ht,E,hE,η,hη,hBad⟩
  by_contra hNot
  have hTime : ω ∉ F := fun h => hNot (Or.inl h)
  have hNodes : ∀ j, ω ∉ A j := fun j h => hNot (Or.inr (mem_iUnion.mpr ⟨j,h⟩))
  obtain ⟨j,hLeft,hDist⟩ := exists_lower_intervalGridPoint ht (pow_pos hn₀ 16)
  have hd : t-S j ≤ τ := hDist.trans (by
    rw [sub_zero,Nat.cast_pow]
    exact (div_le_div_of_nonneg_right hT₁ (by positivity)).trans_eq (by rw [one_div]))
  have ht' : t ∈ Icc (S j) (S j+τ) := ⟨hLeft,by linarith only [hd]⟩
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  have hz : z.im = η := by simp [z,Complex.mul_im]
  have hη₀ : 0 < η := (inv_pos.mpr hN).trans_le (hI η hη)
  have hZ : 0 < z.im := hz.symm ▸ hη₀
  have hX (i : Fin n) : |x ω t i-x ω (S j) i| ≤ (N^3)⁻¹ := le_of_not_gt fun h => hTime ⟨j,t,ht',i,h⟩
  have hEmp := (Complex.abs_re_le_norm
    (stieltjesVector (x ω t) z-stieltjesVector (x ω (S j)) z)).trans
    (norm_stieltjesVector_sub_le_of_coordinate_displacement hn₀ hZ (by positivity) hX)
  rw [Complex.sub_re,hz] at hEmp
  have hReference := (hRef (S j) (hS j) t ht' E hE η hη).trans
    (div_le_div_of_nonneg_right hd (by positivity))
  have hAt : |(stieltjesVector (x ω (S j)) z).re-m (S j) E η| ≤ W*N^ε/(N*η) :=
    le_of_not_gt fun h => hNodes j ⟨E,hE,η,hη,h⟩
  have hLocal : |(stieltjesVector (x ω t) z).re-m t E η| ≤
      W*N^ε/(N*η)+((N^3)⁻¹+τ/η)/η^2 := by
    have hEq : (stieltjesVector (x ω t) z).re-m t E η =
      ((stieltjesVector (x ω t) z).re-(stieltjesVector (x ω (S j)) z).re) +
       ((stieltjesVector (x ω (S j)) z).re-m (S j) E η)+(m (S j) E η-m t E η) := by ring
    rw [hEq]
    have hRef' : |m (S j) E η-m t E η| ≤ τ/η^3 := by rw [abs_sub_comm]; exact hReference
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hEmp hAt)) hRef')).trans_eq ?_
    field_simp [hη₀.ne']
    ring
  have hSmall := interpolationTraceMesh_error_le_inv_height hN₄ (hI η hη)
    (τ := τ) le_rfl (C₀ := (N^3)⁻¹) le_rfl (C₁ := 0) (by positivity) (X := 0) (by positivity)
  simp only [add_zero] at hSmall
  have hPow : 1 ≤ N^ε := Real.one_le_rpow hN₁ hε
  have hFinal := hLocal.trans (add_le_add le_rfl
    (hSmall.trans (div_le_div_of_nonneg_right hPow (by positivity : 0 ≤ N*η))))
  exact (not_lt_of_ge (hFinal.trans_eq (by ring))) hBad

/-- The actual common Brownian motion gives an arbitrary-power exceptional
probability for the full endpoint trace, from pointwise Gaussian tails.
The path horizon only needs to cover one additional mesh cell. -/
theorem eventually_measureReal_dyson_endpointRealTrace_of_stepRoom
    {ε D : ℝ} (hε : 0 ≤ ε) :
    let Q := D+20
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Fin n → ℝ≥0 → Ω → ℝ} (_hW : ∀ i, IsBrownianReal (W i) P)
      (x : Ω → ℝ → Fin n → ℝ) (m : ℝ → ℝ → ℝ → ℝ) (J I : Set ℝ)
      {T R σ K : ℝ} (_hT : 0 ≤ T) (_hT₁ : T ≤ 1) (_hR : T+((n:ℝ)^16)⁻¹ ≤ R) (_hσ : 0 ≤ σ) (_hσ₁ : σ ≤ 1)
      (_hGraph : ∀ᵐ ω ∂P, DysonPathOn R (fun t i => σ*W i t.toNNReal ω) (x ω))
      (_hI : ∀ η ∈ I, (n : ℝ)⁻¹ ≤ η),
      let τ := ((n : ℝ)^16)⁻¹
      (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc s (s+τ), ∀ E ∈ J, ∀ η ∈ I,
        |m t E η-m s E η| ≤ (t-s)/η^3) →
      (∀ s ∈ Icc (0 : ℝ) T, P.real {ω | ∃ E ∈ J, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
        K*(n : ℝ)^ε/((n : ℝ)*η) < |(stieltjesVector (x ω s) z).re-m s E η|} ≤ (n : ℝ)^(-Q)) →
      P.real {ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ E ∈ J, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
        (K+1)*(n : ℝ)^ε/((n : ℝ)*η) < |(stieltjesVector (x ω t) z).re-m t E η|} ≤ (n : ℝ)^(-D) := by
  intro Q
  filter_upwards [eventually_ge_atTop (4 : ℕ),eventually_measureReal_dyson_polynomialTimeMesh_bad_le_of_stepRoom Q] with n hn hM
  intro Ω _ P _ W hW x m J I T R σ K hT hT₁ hR hσ hσ₁ hGraph hI τ hRef hNode
  have hGraph' := hGraph.mono fun _ h => fun _ : Unit => h
  have hM := hM hW hT hT₁ hR hσ hσ₁ hGraph'
  have hMotion : P.real {ω | ∃ j : Fin (n^16+1), ∃ t ∈ Icc (intervalGridPoint 0 T (n^16) j)
      (intervalGridPoint 0 T (n^16) j+τ), ∃ i : Fin n, ((n : ℝ)^3)⁻¹ <
        |x ω t i-x ω (intervalGridPoint 0 T (n^16) j) i|} ≤ (n : ℝ)^(-Q) := by
    refine (measureReal_mono ?_).trans hM
    rintro ω ⟨j,t,ht,i,h⟩
    exact ⟨j,(),t,ht,i,h⟩
  have hBound := measureReal_endpointRealTrace_bad_le_of_timeGrid hn x m J I hT hT₁ hε hI hMotion hRef hNode
  refine hBound.trans ?_
  let N : ℝ := n
  have hN : 0 < N := Nat.cast_pos.mpr (by omega)
  have hN₄ : 4 ≤ N := by unfold N; exact_mod_cast hn
  have hN₁ : 1 ≤ N := by linarith only [hN₄]
  have hM : ((n^16+1 : ℕ) : ℝ) ≤ 2*N^16 := by
    push_cast
    change N^16+1 ≤ 2*N^16
    linarith only [show 1 ≤ N^16 from one_le_pow₀ hN₁]
  have hTail : 0 ≤ N^(-Q) := by positivity
  have hScale : N^16*N^(-Q) = N^(-D)/N^4 := by
    rw [← Real.rpow_natCast,← Real.rpow_add hN,
      show ((16 : ℕ) : ℝ)+ -Q = -D-4 by unfold Q; push_cast; ring,
      Real.rpow_sub hN,show N^(4:ℝ)=N^4 by norm_num]
  have hTerms : N^(-Q)+((n^16+1 : ℕ) : ℝ)*N^(-Q) ≤ 3*(N^16*N^(-Q)) := by
    have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ N^16 from one_le_pow₀ hN₁) hTail
    have h2 := mul_le_mul_of_nonneg_right hM hTail
    nlinarith only [h1,h2]
  refine hTerms.trans ?_
  rw [hScale,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < N^4)]
  have hR : (3 : ℝ) ≤ N^4 := (by norm_num : (3 : ℝ) ≤ 4^4).trans
    (pow_le_pow_left₀ (by norm_num) hN₄ 4)
  simpa only [mul_comm (N^4)] using mul_le_mul_of_nonneg_right hR (show 0 ≤ N^(-D) by positivity)


set_option linter.unusedVariables false in
/-- The actual common Brownian motion gives an arbitrary-power exceptional
probability for the full endpoint trace, from pointwise Gaussian tails. -/
theorem eventually_measureReal_dyson_endpointRealTrace_uniform
    {ε D : ℝ} (hε : 0 ≤ ε) :
    let Q := D+20
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P)
      (x : Ω → ℝ → Fin n → ℝ) (m : ℝ → ℝ → ℝ → ℝ) (J I : Set ℝ)
      {T R σ K : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hR : T+1 ≤ R) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
      (hGraph : ∀ᵐ ω ∂P, DysonPathOn R (fun t i => σ*W i t.toNNReal ω) (x ω))
      (hI : ∀ η ∈ I, (n : ℝ)⁻¹ ≤ η),
      let τ := ((n : ℝ)^16)⁻¹
      (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc s (s+τ), ∀ E ∈ J, ∀ η ∈ I,
        |m t E η-m s E η| ≤ (t-s)/η^3) →
      (∀ s ∈ Icc (0 : ℝ) T, P.real {ω | ∃ E ∈ J, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
        K*(n : ℝ)^ε/((n : ℝ)*η) < |(stieltjesVector (x ω s) z).re-m s E η|} ≤ (n : ℝ)^(-Q)) →
      P.real {ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ E ∈ J, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
        (K+1)*(n : ℝ)^ε/((n : ℝ)*η) < |(stieltjesVector (x ω t) z).re-m t E η|} ≤ (n : ℝ)^(-D) := by
  intro Q
  filter_upwards [eventually_measureReal_dyson_endpointRealTrace_of_stepRoom (D:=D) hε,
    eventually_ge_atTop (1:ℕ)] with n hStep hn
  intro Ω _ P _ W hW x m J I T R σ K hT hT₁ hR hσ hσ₁ hGraph hI
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hτ : ((n:ℝ)^16)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN)
  exact hStep hW x m J I hT hT₁ ((add_le_add_right hτ T).trans hR) hσ hσ₁ hGraph hI

end LevyProbe
