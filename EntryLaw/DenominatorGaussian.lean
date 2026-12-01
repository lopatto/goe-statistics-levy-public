module

public import EntryLaw.DenominatorLaplace
public import EntryLaw.GaussianDiagonal
public import EntryLaw.GaussianConcentration

/-! Gaussian lower bounds for the inductive fixed-minor estimates. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped Topology

namespace LevyProbe

/-- The diagonal covariance has the lower bound used in the two diagonal
denominator events, uniformly over the allowed dimension and height. -/
theorem eventually_diagonalGaussian_denominator_lower {α ϖ ε : ℝ}
    (hα : α ∈ Ioo 1 2) (hϖ : ϖ < 1/2) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ η : ℝ, 0 < η → (N : ℝ)^(-ϖ) ≤ η →
      η ≤ (Real.log N)^(-20/(1-(2/α-1))) →
      ∀ u < denominatorInductionDepth N, ∀ n ≤ N, ∀ d : Fin n → ℝ,
      (∀ j, 0 ≤ d j) → (∀ j, d j ≤ η⁻¹) →
      (∀ j, d j ≤ (denominatorThreshold α N η (u+1))⁻¹) →
      ε*(N : ℝ) ≤ ∑ j, d j →
      (multivariateGaussian 0 (Matrix.diagonal d)).real
        {w : EuclideanSpace ℝ (Fin n) | (∑ j, |w j|^α) <
          κ*(N : ℝ)*(denominatorThreshold α N η (u+1))^(1-α/2)} ≤
        2*Real.exp (-(Real.log N)^2/6560) := by
  have hα' : α ∈ Ioo 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  let p := α/2
  have hp : p ∈ Ioo 0 1 := by
    change 0 < α/2 ∧ α/2 < 1
    exact ⟨by linarith [hα'.1], by linarith [hα.2]⟩
  let m := ∫ x : ℝ, |x|^α ∂gaussianReal 0 1
  have hm : 0 < m := (standardGaussian_absPower_integrable_and_pos hα').2
  let κ := m*ε/2
  have hκ : 0 < κ := div_pos (mul_pos hm hε) (by norm_num)
  refine ⟨κ, hκ, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_denominatorGaussian_scale_le 4 hϖ hκ, hLog.eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℕ)] with N hScale hL₂ hN
  intro η hη hHeight hRange u hu n hn d hd₀ hdη hdCap hTrace
  let L := Real.log N
  let σ := denominatorThreshold α N η (u+1)
  let B := σ^(1-p)
  let Δ := L^4/(Real.sqrt N*η^p)
  have hNpos : 0 < N := Nat.succ_le_iff.mp hN
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hL : 0 < L := zero_lt_two.trans_le hL₂
  have hσ : 0 < σ := (denominatorThreshold_bounds hα hL hη (u+1)).1
  have hB : 0 < B := Real.rpow_pos_of_pos hσ _
  have hησ : η ≤ σ := ((denominatorThreshold_bounds hα hL hη (u+1)).2.2 hRange).1
  have hΔ : Δ ≤ κ*B := by
    apply (div_le_iff₀ hB).mp
    have h := gaussianDeviation_div_threshold_le (L := L) hp hη hησ (Real.sqrt_pos.mpr hNr)
    have he : Δ/B = L^4/((Real.sqrt N*η^p)*σ^(1-p)) := by dsimp only [Δ, B]; rw [div_div]
    rw [he]
    exact h.trans (hScale η hη hHeight)
  have hMean : 2*κ*B ≤ m*(∑ j, (d j)^p)/(N : ℝ) := by
    have hPower := denominator_diagonal_power_sum_lower hp hσ d hd₀ hdCap
    have hSum : B*(ε*(N : ℝ)) ≤ ∑ j, (d j)^p :=
      (mul_le_mul_of_nonneg_left hTrace hB.le).trans hPower
    calc
      _ = m*(B*(ε*(N : ℝ)))/(N : ℝ) := by dsimp only [κ]; field_simp [hNr.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hm.le) hNr.le
  have hLower : κ*B ≤ m*(∑ j, (d j)^p)/(N : ℝ) - Δ := by linarith only [hMean,hΔ]
  have hG := measureReal_diagonalGaussian_absPower_small_le hα' hη hNpos
    (by simpa only [Fintype.card_fin] using hn) hL₂ d hd₀ hdη
  refine (measureReal_mono ?_).trans hG
  intro w hw
  change (∑ j, |w j|^α) / (N : ℝ) < m*(∑ j, (d j)^p)/(N : ℝ) - Δ
  refine ((div_lt_iff₀ hNr).mpr ?_).trans_le hLower
  have heq : (κ*(N : ℝ)*σ^(1-α/2)) = (κ*B)*(N : ℝ) := by dsimp only [B, p]; ring
  exact (show (∑ j, |w j|^α) < κ*(N : ℝ)*σ^(1-α/2) from hw).trans_eq heq


/-- The two diagonal denominator events satisfy the manuscript's fixed-minor
probability estimate when the active trace and coordinate cap hold. -/
theorem eventually_diagonal_denominator_failure_le {α ϖ ε K : ℝ}
    (hα : α ∈ Ioo 1 2) (p : Cutoffs α) (law : EntryLaw α)
    (hϖ₀ : 0 ≤ ϖ) (hϖ : ϖ < 1/2) (hϖν : ϖ < p.ν) (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ η : ℝ, 0 < η → (N : ℝ)^(-ϖ) ≤ η →
      ∀ u < denominatorInductionDepth N, ∀ n ≤ N, ∀ d : Fin n → ℝ,
      (∀ j, 0 ≤ d j) → (∀ j, d j ≤ η⁻¹) →
      (∀ j, d j ≤ (denominatorThreshold α N η (u+1))⁻¹) →
      ε*(N : ℝ) ≤ (∑ j, d j) → (∑ j, d j) ≤ K*N →
      let s := denominatorThreshold α N η u
      let A := Matrix.diagonal d
      let removed := Measure.pi (fun _ : Fin n => (scaledEntryLaw law N).map (middlePart ((N : ℝ)^(-p.ν))))
      let stable := Measure.pi (fun _ : Fin n => law.joint.map (stableEntryValue α N))
      removed.real {x | η + x ⬝ᵥ (A *ᵥ x) < s} ≤ C*Real.exp (-(Real.log N)^2/C) ∧
      stable.real {x | η + x ⬝ᵥ (A *ᵥ x) < s} ≤ C*Real.exp (-(Real.log N)^2/C) := by
  obtain ⟨κ,hκ,hG⟩ := eventually_diagonalGaussian_denominator_lower hα hϖ hε
  obtain ⟨C,hC,hTail⟩ := eventually_removed_and_stable_denominator_lt_le hα p law hϖ₀ hϖν hκ hK
    (D := 6560) (loss := 0) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  have hL := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hG,hTail,hL.eventually_ge_atTop 2] with N hG hTail hLog
  intro η hη hHeight u hu n hn d hd₀ hdη hCap hTrace₁ hTrace₂ s A removed stable
  let _ : IsProbabilityMeasure law.joint := law.probability
  let _ : IsProbabilityMeasure (law.joint.map (stableEntryValue α N)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_stableEntryValue α N).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure stable := by dsimp only [stable]; infer_instance
  have hLpos : 0 < Real.log N := zero_lt_two.trans_le hLog
  have hA : A.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hd₀
  have hTrace : A.trace ≤ K*N := by simpa [A, Matrix.trace] using hTrace₂
  by_cases hr : η ≤ (Real.log N)^(-20/(1-(2/α-1)))
  · have hLow := hG η hη hHeight hr u hu n hn d hd₀ hdη hCap hTrace₁
    have hLow' :
        (multivariateGaussian 0 A).real
          {w : EuclideanSpace ℝ (Fin n) | (∑ j, |w j|^α) <
            κ*(N : ℝ)*(denominatorThreshold α N η (u+1))^(1-α/2)/(Real.log N)^(0 : ℝ)} ≤
          6560*Real.exp (-(Real.log N)^2/6560) := by
      simp only [Real.rpow_zero, div_one]
      exact hLow.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
    have ht := hTail η hη hHeight hr u hu n hn hA hTrace hLow'
    have hSub : {x : Fin n → ℝ | η + x ⬝ᵥ A *ᵥ x < s} ⊆ {x | x ⬝ᵥ A *ᵥ x < s} := by
      intro x hx
      have hh : η + x ⬝ᵥ A *ᵥ x < s := hx
      exact (le_add_of_nonneg_left hη.le).trans_lt hh
    exact ⟨(measureReal_mono hSub).trans ht.1, (measureReal_mono hSub).trans ht.2⟩
  · have hs : s ≤ η := (denominatorThreshold_bounds hα hLpos hη u).2.1 (le_of_not_ge hr)
    have hempty : {x : Fin n → ℝ | η + x ⬝ᵥ A *ᵥ x < s} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false]
      have hx : 0 ≤ x ⬝ᵥ A *ᵥ x := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x
      exact iff_false_intro (not_lt.mpr (hs.trans (le_add_of_nonneg_right hx)))
    rw [hempty]
    simp only [measureReal_empty]
    exact ⟨by positivity, by positivity⟩


/-- The correlated Gaussian lower bound for the full imaginary resolvent form.
The Frobenius hypothesis is the deterministic Ward bound at positive height. -/
theorem eventually_correlatedGaussian_denominator_lower {α ϖ ε K : ℝ}
    (hα : α ∈ Ioo 1 2) (hϖ : ϖ < 1/2) (hε : 0 < ε) (hK : 0 < K) :
    ∃ κ D : ℝ, 0 < κ ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ η : ℝ, 0 < η → (N : ℝ)^(-ϖ) ≤ η →
      ∀ u < denominatorInductionDepth N, ∀ n ≤ N, (N : ℝ)/2 ≤ (n : ℝ) →
      ∀ {A : Matrix (Fin n) (Fin n) ℝ}, A.PosSemidef →
      (∀ j, A j j ≤ (denominatorThreshold α N η (u+1))⁻¹) →
      ε*(N : ℝ) ≤ A.trace → A.trace ≤ K*(N : ℝ) →
      (∑ j, ∑ k, (A j k)^2) ≤ (N : ℝ)/η^2 →
      (multivariateGaussian 0 A).real
        {w : EuclideanSpace ℝ (Fin n) | (∑ j, |w j|^α) <
          κ*(N : ℝ)*(denominatorThreshold α N η (u+1))^(1-α/2)/(Real.log N)^8} ≤
        D*Real.exp (-(Real.log N)^2/D) := by
  have hα' : α ∈ Ioo 0 2 := ⟨zero_lt_one.trans hα.1,hα.2⟩
  let a := 4-α
  let β := α/2
  have ha : a ∈ Ioc 2 4 := by
    change 2 < 4-α ∧ 4-α ≤ 4
    exact ⟨by linarith [hα.2], by linarith [hα'.1]⟩
  have hβ : β ∈ Ioo 0 1 := by
    change 0 < α/2 ∧ α/2 < 1
    exact ⟨by linarith [hα'.1], by linarith [hα.2]⟩
  obtain ⟨C,hC,hGauss⟩ := measureReal_gaussian_small_absPower_le hα' ha
  let κ := ε^2/(4*K*C)
  let D := max C 8
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hD : 0 < D := hC.trans_le (le_max_left _ _)
  refine ⟨κ,D,hκ,hD,?_⟩
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hSize := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_denominatorGaussian_scale_le 10 hϖ (div_pos hε (by norm_num : 0 < (400 : ℝ))),
    hLog.eventually_ge_atTop (2*Real.log 2), hSize.eventually_ge_atTop (2*Real.exp 2),
    eventually_ge_atTop (1 : ℕ)] with N hScale hLogN hSizeN hNat
  intro η hη hHeight u hu n hn hActive A hA hCap hTrace₁ hTrace₂ hWard
  let L := Real.log N
  let l := Real.log n
  let σ := denominatorThreshold α N η (u+1)
  let F := ∑ j, ∑ k, (A j k)^2
  let V := A.trace/(n : ℝ)
  let U := F/(n : ℝ)^2
  let X := (∑ j, (A j j)^(a/2))/(n : ℝ)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hNat)
  have hnreal : 0 < (n : ℝ) := (div_pos hN (by norm_num : 0 < (2 : ℝ))).trans_le hActive
  have hnpos : 0 < n := Nat.cast_pos.mp hnreal
  have hnrle : (n : ℝ) ≤ N := Nat.cast_le.mpr hn
  have hl₂ : 2 ≤ l := (Real.le_log_iff_exp_le hnreal).mpr
    (show Real.exp 2 ≤ (n : ℝ) by linarith [show 2*Real.exp 2 ≤ (N : ℝ) from hSizeN])
  have hlL : l ≤ L := Real.log_le_log hnreal hnrle
  have hL₂ : 2 ≤ L := hl₂.trans hlL
  have hL : 0 < L := zero_lt_two.trans_le hL₂
  have hσ : 0 < σ := (denominatorThreshold_bounds hα hL hη (u+1)).1
  have hTracePos : 0 < A.trace := (mul_pos hε hN).trans_le hTrace₁
  have hV₁ : ε ≤ V := by
    apply (le_div_iff₀ hnreal).mpr
    exact (mul_le_mul_of_nonneg_left hnrle hε.le).trans hTrace₁
  have hV₂ : V ≤ 2*K := by
    apply (div_le_iff₀ hnreal).mpr
    exact hTrace₂.trans ((mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ 2*(n : ℝ) by linarith) hK.le).trans_eq (by ring))
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hU : Real.sqrt U ≤ 2/(Real.sqrt N*η) := by
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    have hS : Real.sqrt F ≤ Real.sqrt N / η := by
      refine (Real.sqrt_le_sqrt hWard).trans_eq ?_
      rw [Real.sqrt_div hN.le, Real.sqrt_sq_eq_abs, abs_of_pos hη]
    dsimp only [U]
    rw [Real.sqrt_div hF, Real.sqrt_sq_eq_abs, abs_of_pos hnreal]
    calc
      _ ≤ (Real.sqrt N/η)/(n : ℝ) := div_le_div_of_nonneg_right hS hnreal.le
      _ ≤ (Real.sqrt N/η)/((N : ℝ)/2) :=
        div_le_div_of_nonneg_left (div_nonneg hs.le hη.le) (by positivity) hActive
      _ = _ := by field_simp [hN.ne', hs.ne', hη.ne']; rw [Real.sq_sqrt hN.le]
  have hCond : 100*l^10*Real.sqrt U < V := by
    have hLpow : l^10 ≤ L^10 := pow_le_pow_left₀ (zero_lt_two.trans_le hl₂).le hlL _
    calc
      _ ≤ (100*L^10)*(2/(Real.sqrt N*η)) := mul_le_mul
        (mul_le_mul_of_nonneg_left hLpow (by norm_num)) hU (Real.sqrt_nonneg _) (by positivity)
      _ = 200 * (L^10/(Real.sqrt N*η)) := by ring
      _ ≤ ε/2 := by
        have h := mul_le_mul_of_nonneg_left (hScale η hη hHeight) (by norm_num : 0 ≤ (200 : ℝ))
        linarith
      _ < V := (by linarith : ε/2 < ε).trans_le hV₁
  have hX₁ : 0 < X := by
    obtain ⟨j,hj⟩ : ∃ j : Fin n, 0 < A j j := by
      by_contra hh
      push Not at hh
      have h : A.trace ≤ 0 := Finset.sum_nonpos fun j _ => hh j
      linarith
    refine div_pos ((Real.rpow_pos_of_pos hj (a / 2)).trans_le ?_) hnreal
    exact Finset.single_le_sum (f := fun j => (A j j)^(a/2))
      (fun _ _ => Real.rpow_nonneg hA.diag_nonneg _) (Finset.mem_univ _)
  have hExp : a/2 = 2-β := by dsimp only [a, β]; ring
  have hX₂ : X ≤ 2*K*σ^(-(1-β)) := by
    have h := denominator_diagonal_power_sum_upper hβ hσ (fun j => A j j)
      (fun j => hA.diag_nonneg) hCap
    dsimp only [X]
    rw [hExp]
    calc
      _ ≤ (σ^(-(1-β)) * A.trace)/(n : ℝ) := div_le_div_of_nonneg_right h hnreal.le
      _ = V*σ^(-(1-β)) := by dsimp only [V]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hV₂ (Real.rpow_nonneg hσ.le _)
  have hpq : (a-α)/(a-2) = 2 ∧ (a-α)/(2-α) = 2 := by
    have hzero : 2-α ≠ 0 := (sub_pos.mpr hα.2).ne'
    constructor
    · exact (div_eq_iff (sub_pos.mpr ha.1).ne').mpr (by dsimp only [a]; ring)
    · exact (div_eq_iff hzero).mpr (by dsimp only [a]; ring)
  have hLimit := hGauss n hnpos hl₂ hA hCond
  change (multivariateGaussian 0 A).real
    {w : EuclideanSpace ℝ (Fin n) | (∑ j, |w j|^α)/(n : ℝ) ≤
      V^((a-α)/(a-2)) / (C*(X*l^8)^(((a-α)/(a-2))/((a-α)/(2-α))))} ≤
      C*Real.exp (-l^2/2) at hLimit
  have hT : (multivariateGaussian 0 A).real
    {w : EuclideanSpace ℝ (Fin n) | (∑ j, |w j|^α)/(n : ℝ) ≤ V^2/(C*(X*l^8))} ≤
      C*Real.exp (-l^2/2) := by
    have hpx : (2 : ℝ)/2 = 1 := by norm_num
    simp only [hpq.1,hpq.2,hpx,Real.rpow_one,Real.rpow_two] at hLimit
    exact hLimit
  have hDen : 0 < C*(X*l^8) := mul_pos hC (mul_pos hX₁ (pow_pos (zero_lt_two.trans_le hl₂) _))
  have hDenCap : C*(X*l^8) ≤ C*(2*K*σ^(-(1-β))*L^8) := by
    have hPow : l^8 ≤ L^8 := pow_le_pow_left₀ (zero_lt_two.trans_le hl₂).le hlL _
    exact mul_le_mul_of_nonneg_left (mul_le_mul hX₂ hPow (by positivity) (by positivity)) hC.le
  have hThreshold : (κ*(N : ℝ)*σ^(1-β)/L^8)/(n : ℝ) ≤ V^2/(C*(X*l^8)) := by
    have hRatio : (N : ℝ)/(n : ℝ) ≤ 2 := (div_le_iff₀ hnreal).mpr (by linarith)
    calc
      _ = (κ*((N : ℝ)/(n : ℝ)))*σ^(1-β)/L^8 := by ring
      _ ≤ (κ*2)*σ^(1-β)/L^8 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRatio hκ.le) (Real.rpow_nonneg hσ.le _)) (by positivity)
      _ = ε^2/(C*(2*K*σ^(-(1-β))*L^8)) := by
        dsimp only [κ]
        rw [Real.rpow_neg hσ.le]
        field_simp [hK.ne', hC.ne', (Real.rpow_pos_of_pos hσ (1-β)).ne', hL.ne']
        ring
      _ ≤ ε^2/(C*(X*l^8)) := div_le_div_of_nonneg_left (sq_nonneg _) hDen hDenCap
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hε.le hV₁ _) hDen.le
  have hSub :
      {w : EuclideanSpace ℝ (Fin n) | (∑ j, |w j|^α) < κ*(N : ℝ)*σ^(1-β)/L^8} ⊆
      {w | (∑ j, |w j|^α)/(n : ℝ) ≤ V^2/(C*(X*l^8))} := by
    intro w hw
    exact (div_le_div_of_nonneg_right
      (show (∑ j, |w j|^α) ≤ κ*(N : ℝ)*σ^(1-β)/L^8 from hw.le) hnreal.le).trans hThreshold
  have hLogHalf : L/2 ≤ l := by
    have h := Real.log_le_log (div_pos hN (by norm_num : 0 < (2 : ℝ))) hActive
    rw [Real.log_div hN.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h
    linarith [show 2*Real.log 2 ≤ L from hLogN]
  have hTailExp : Real.exp (-l^2/2) ≤ Real.exp (-L^2/8) := by
    apply Real.exp_le_exp.mpr
    nlinarith [pow_le_pow_left₀ (show 0 ≤ L/2 by positivity) hLogHalf (2 : ℕ)]
  have hDexp : Real.exp (-L^2/8) ≤ Real.exp (-L^2/D) := by
    apply Real.exp_le_exp.mpr
    simp only [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (le_max_right C 8)
  change (multivariateGaussian 0 A).real
      {w : EuclideanSpace ℝ (Fin n) | (∑ j, |w j|^α) < κ*(N : ℝ)*σ^(1-β)/L^8} ≤ _
  calc
    _ ≤ _ := (measureReal_mono hSub).trans hT
    _ ≤ D*Real.exp (-L^2/D) := mul_le_mul (le_max_left _ _) (hTailExp.trans hDexp)
      (Real.exp_pos _).le hD.le


/-- `lambda3`: the fixed-minor failure bound for the full covariance form. -/
theorem eventually_correlated_denominator_failure_le {α ϖ ε K : ℝ}
    (hα : α ∈ Ioo 1 2) (p : Cutoffs α) (law : EntryLaw α)
    (hϖ₀ : 0 ≤ ϖ) (hϖ : ϖ < 1/2) (hϖν : ϖ < p.ν) (hε : 0 < ε) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ η : ℝ, 0 < η → (N : ℝ)^(-ϖ) ≤ η →
      ∀ u < denominatorInductionDepth N, ∀ n ≤ N, (N : ℝ)/2 ≤ (n : ℝ) →
      ∀ {A : Matrix (Fin n) (Fin n) ℝ}, A.PosSemidef →
      (∀ j, A j j ≤ (denominatorThreshold α N η (u+1))⁻¹) →
      ε*(N : ℝ) ≤ A.trace → A.trace ≤ K*(N : ℝ) →
      (∑ j, ∑ k, (A j k)^2) ≤ (N : ℝ)/η^2 →
      let s := denominatorThreshold α N η u
      let removed := Measure.pi (fun _ : Fin n => (scaledEntryLaw law N).map (middlePart ((N : ℝ)^(-p.ν))))
      removed.real {x | η + x ⬝ᵥ (A *ᵥ x) < s} ≤ C*Real.exp (-(Real.log N)^2/C) := by
  obtain ⟨κ, D, hκ, hD, hG⟩ := eventually_correlatedGaussian_denominator_lower hα hϖ hε hK
  obtain ⟨C, hC, hTail⟩ := eventually_removed_and_stable_denominator_lt_le hα p law hϖ₀ hϖν hκ hK.le
    (D := D) (loss := 8) hD le_rfl
  refine ⟨C, hC, ?_⟩
  have hL := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hG, hTail, hL.eventually_ge_atTop 2] with N hG hTail hLog
  intro η hη hHeight u hu n hn hnHalf A hA hCap hTrace₁ hTrace₂ hWard s removed
  have hLpos : 0 < Real.log N := zero_lt_two.trans_le hLog
  by_cases hr : η ≤ (Real.log N)^(-20/(1-(2/α-1)))
  · have hLow := hG η hη hHeight u hu n hn hnHalf hA hCap hTrace₁ hTrace₂ hWard
    have hLow' :
        (multivariateGaussian 0 A).real
          {w : EuclideanSpace ℝ (Fin n) | (∑ j, |w j|^α) <
            κ*(N : ℝ)*(denominatorThreshold α N η (u+1))^(1-α/2)/(Real.log N)^(8 : ℝ)} ≤
          D*Real.exp (-(Real.log N)^2/D) := by
      rw [Real.rpow_ofNat]
      exact hLow
    have ht := hTail η hη hHeight hr u hu n hn hA hTrace₂ hLow'
    have hSub : {x : Fin n → ℝ | η + x ⬝ᵥ A *ᵥ x < s} ⊆ {x | x ⬝ᵥ A *ᵥ x < s} := by
      intro x hx
      have hh : η + x ⬝ᵥ A *ᵥ x < s := hx
      exact (le_add_of_nonneg_left hη.le).trans_lt hh
    exact (measureReal_mono hSub).trans ht.1
  · have hs : s ≤ η := (denominatorThreshold_bounds hα hLpos hη u).2.1 (le_of_not_ge hr)
    have hempty : {x : Fin n → ℝ | η + x ⬝ᵥ A *ᵥ x < s} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false]
      have hx : 0 ≤ x ⬝ᵥ A *ᵥ x := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x
      exact iff_false_intro (not_lt.mpr (hs.trans (le_add_of_nonneg_right hx)))
    rw [hempty, measureReal_empty]
    positivity

end LevyProbe
