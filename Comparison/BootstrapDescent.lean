module

public import Comparison.BootstrapNet
import Comparison.BootstrapTails
import Comparison.ResolventHeight
import EntryLaw.GOETails
import EntryLaw.GaussianTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Descending to the nearly microscopic height

At a fixed parameter, high moments give arbitrarily small tail probabilities
except for a polynomial times the bad-event probability at a larger height.
A finite descent then transfers the deterministic height-one bound to the
entire nearly microscopic rectangle.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace LevyProbe

private theorem pointwiseInterpolationBad_shiftHeight_le {α : ℝ} {n : ℕ} (hn : 0 < n)
    (p : Cutoffs α) (law : EntryLaw α) (E : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    (jointWithGOE law n).real (pointwiseInterpolationBad p law E η ε) ≤
      (jointWithGOE law n).real (pointwiseInterpolationBad p law E ((n : ℝ)^(ε/4) * η) (ε/2)) := by
  let N := (n : ℝ)
  have hN₁ : 1 ≤ N := by change (1:ℝ) ≤ (n:ℝ); exact_mod_cast hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hlarge : η ≤ N^(ε/4)*η := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_rpow hN₁ (by positivity : 0 ≤ ε/4)) hη.le
  have hratio : (N^(ε/4)*η)/η * N^(ε/2) ≤ N^ε := by
    rw [mul_div_cancel_right₀ _ hη.ne', ← Real.rpow_add hN]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact comparisonBad_subset_of_height_ratio p law (fun _ : Fin 1 => E)
    (fun _ => η) (fun _ => N^(ε/4)*η) (fun _ => hη) (fun _ => hlarge) (fun _ => hratio)

private theorem high_moment_tail_arithmetic {N C A D q Q : ℝ} (hN : 1 ≤ N)
    (hC : 0 < C) (hA : 0 < A) (hD : 0 < D) (hQ : 0 ≤ Q) (hq : D+13 ≤ q) :
    (N^8+1) * (2*N^2) * ((A*N^3 + C*N^C*Q) / N^q) + N^(-D) ≤
      (4*A+1)*N^(-D) + (4*C)*N^(C+10)*Q := by
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hq₀ : 0 ≤ q := by linarith
  have hsmall : (A*N^3 + C*N^C*Q) / N^q ≤ A*N^(-(D+10)) + C*N^C*Q := by
    rw [add_div]
    refine add_le_add ?_ (div_le_self (by positivity) (Real.one_le_rpow hN hq₀))
    rw [mul_div_assoc, ← Real.rpow_natCast N 3, ← Real.rpow_sub hN']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by norm_num; linarith)) hA.le
  have hcard : (N^8+1) * (2*N^2) ≤ 4*N^10 := by
    have hle : N^8+1 ≤ 2*N^8 := by linarith [one_le_pow₀ hN (n := 8)]
    calc
      _ ≤ (2*N^8) * (2*N^2) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = _ := by ring
  have hpow (a : ℝ) : N^(10:ℕ) * N^a = N^(10+a) := by
    rw [← Real.rpow_natCast N 10, ← Real.rpow_add hN']
    norm_num
  calc
    _ ≤ (4*N^10)*(A*N^(-(D+10)) + C*N^C*Q)+N^(-D) :=
      add_le_add (mul_le_mul hcard hsmall (by positivity) (by positivity)) le_rfl
    _ = (4*A)*(N^(10:ℕ)*N^(-(D+10))) + (4*C)*(N^(10:ℕ)*N^C)*Q + N^(-D) := by ring
    _ = _ := by
      rw [hpow, hpow, show 10 + -(D+10) = -D by ring, show 10+C = C+10 by ring]
      ring

/-- `pdeltaetaincrease`: one step of the height descent, with constants whenever
both chosen exponents are fixed. -/
theorem exists_interpolation_descent_step (green : GreenComparison) (α : ℝ)
    (p : Cutoffs α) (law : EntryLaw α) (hα : 0 < α) (hα₂ : α < 2)
    (K : Set ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (near : NearEntries (perturbedLaw p law) K σ) :
    ∃ ε > 0, ∀ δ D : ℝ, 0 < δ → 0 < D → ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
      ∀ E η : ℝ, E ∈ K → (n : ℝ)^(σ-1) ≤ η →
        (jointWithGOE law n).real (pointwiseInterpolationBad p law E η δ) ≤
          C * (n : ℝ)^C * (jointWithGOE law n).real
            (pointwiseInterpolationBad p law E ((n : ℝ)^(ε/4)*η) (ε/2)) + C*(n : ℝ)^(-D) := by
  classical
  obtain ⟨ε, hε, hmom⟩ := interpolation_powerMoment_comparison green α p law hα hα₂
  refine ⟨ε, hε, fun δ D hδ hD => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((D+13)/δ)
  have hk0 : 0 < k := Nat.cast_pos.mp ((show 0 < (D+13)/δ by positivity).trans hk)
  have hq : D+13 ≤ δ*(k : ℝ) := by
    simpa only [mul_comm (k : ℝ) δ] using ((div_lt_iff₀ hδ).1 hk).le
  obtain ⟨C, hC, n₁, hMoment⟩ := hmom k hk0
  obtain ⟨C₀, hC₀, n₂, hInitial⟩ := initial_powerMoment_le_dimension p law K hσ near k hk0
  obtain ⟨n₃, hnoise⟩ := jointWithGOE_gaussianSup_tail hD law
  have ht := eventually_gaussianTime_pos_and_lt_one (show α ∈ Ioo 0 2 from ⟨hα,hα₂⟩) p law
  have hLim : Tendsto (fun n : ℕ => (n : ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ/2)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, n₁ ≤ n ∧ n₂ ≤ n ∧ n₃ ≤ n ∧
      gaussianTime p law n ≤ 1 ∧ 4 ≤ (n : ℝ)^(δ/2) := by
    filter_upwards [eventually_ge_atTop n₁, eventually_ge_atTop n₂, eventually_ge_atTop n₃,
      ht, hLim.eventually (eventually_ge_atTop (4:ℝ))] with n h₁ h₂ h₃ hT h₄
    exact ⟨h₁,h₂,h₃,hT.2.le,h₄⟩
  obtain ⟨n₀, hthreshold⟩ := eventually_atTop.1 hev
  let A := 2*C₀+C
  have hA : 0 < A := by dsimp [A]; positivity
  let B := 4*A+1 + 4*C + C+10
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, n₀, fun n hn hnpos E η hE hheight => ?_⟩
  obtain ⟨hn₁,hn₂,hn₃,htime,hX₄⟩ := hthreshold n hn
  let N := (n : ℝ)
  have hN₁ : 1 ≤ N := by change (1:ℝ) ≤ (n:ℝ); exact_mod_cast hnpos
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hηN : N⁻¹ ≤ η := by
    have h := Real.rpow_le_rpow_of_exponent_le hN₁ (show (-1:ℝ) ≤ σ-1 by linarith)
    exact (by simpa [Real.rpow_neg hN.le, Real.rpow_one] using h : N⁻¹ ≤ N^(σ-1)).trans hheight
  have hη : 0 < η := (inv_pos.mpr hN).trans_le hηN
  let X := N^(δ/2)
  let μ := jointWithGOE law n
  let Q := μ.real (pointwiseInterpolationBad p law E η ε)
  let M := A*N^3 + C*N^C*Q
  have hQ : 0 ≤ Q := measureReal_nonneg
  have hX : 0 < X := by dsimp [X]; positivity
  have hXpow : X^(2*k) = N^(δ*(k:ℝ)) := by
    dsimp [X]
    rw [← Real.rpow_mul_natCast hN.le, Nat.cast_mul]
    norm_num
    congr 1
    ring
  have hGap : 2*X+5 ≤ N^δ := by
    have hsq : X^2 = N^δ := by
      dsimp [X]
      rw [← Real.rpow_mul_natCast hN.le, show δ/2 * ((2:ℕ):ℝ) = δ by norm_num]
    change 4 ≤ X at hX₄
    rw [← hsq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hX₄) hX.le]
  have hMom (proj : Bool) (i j : Fin n) (γ : ℝ) (hγ : γ ∈ Icc (0:ℝ) 1) :
      (∫ xw, resolventPowerValue k proj (interpolate p law γ xw) i j E η ∂μ) ≤ M := by
    have h := hMoment n hn₁ hnpos E η hηN proj i j γ hγ
    have h₀ : (∑ a : Fin n, ∑ b : Fin n,
        ∫ xw, resolventPowerValue k proj (interpolate p law 0 xw) a b E η ∂μ) ≤ C₀*N^3 := by
      calc
        _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, C₀*N := Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun b _ => hInitial n hn₂ hnpos E η hE hheight proj a b
        _ = _ := by simp [N,nsmul_eq_mul]; ring
    have hNpow3 : 1 ≤ N^3 := one_le_pow₀ hN₁
    change _ ≤ A*N^3 + C*N^C*Q
    change _ ≤ 2 * (∑ a : Fin n, ∑ b : Fin n,
      ∫ xw, resolventPowerValue k proj (interpolate p law 0 xw) a b E η ∂μ) + C*(1+N^C*Q) at h
    dsimp [A]
    linarith [mul_le_mul_of_nonneg_left hNpow3 hC.le]
  have hGrid := pointwiseInterpolationBad_measure_le_grid hnpos p law E hηN htime hGap
    (fun γ hγ => interpolated_entry_tail_le_of_powerMoments p law k E γ hη hX (fun b i j => hMom b i j γ hγ))
  have hGauss : μ.real {xw | ∃ i : UpperIndex n, 2 < |xw.2 i|} ≤ N^(-D) := hnoise n hn₃ hnpos
  have hstep : μ.real (pointwiseInterpolationBad p law E η δ) ≤
      (4*A+1)*N^(-D) + (4*C)*N^(C+10)*Q := by
    refine hGrid.trans ?_
    rw [hXpow]
    calc
      _ ≤ (N^8+1)*((2*N^2)*(M/N^(δ*(k:ℝ)))) + N^(-D) := add_le_add le_rfl hGauss
      _ = (N^8+1)*(2*N^2)*((A*N^3 + C*N^C*Q)/N^(δ*(k:ℝ))) + N^(-D) := by dsimp [M]; ring
      _ ≤ _ := high_moment_tail_arithmetic hN₁ hC hA hD hQ hq
  have hQ' : Q ≤ μ.real (pointwiseInterpolationBad p law E (N^(ε/4)*η) (ε/2)) :=
    pointwiseInterpolationBad_shiftHeight_le hnpos p law E hη hε
  have hB₁ : 4*A+1 ≤ B := by dsimp [B]; linarith
  have hB₂ : 4*C ≤ B := by dsimp [B]; linarith
  have hB₃ : C+10 ≤ B := by dsimp [B]; linarith
  refine hstep.trans ?_
  rw [add_comm]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hB₁ (by positivity))
  refine mul_le_mul ?_ hQ' hQ (by positivity)
  exact mul_le_mul hB₂ (Real.rpow_le_rpow_of_exponent_le hN₁ hB₃) (by positivity) hB.le

private theorem pointwiseNearInterpolation_of_descentStep {α : ℝ} (p : Cutoffs α)
    (law : EntryLaw α) (K : Set ℝ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (step : ∀ δ D : ℝ, 0 < δ → 0 < D → ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
      ∀ E η : ℝ, E ∈ K → (n : ℝ)^(σ-1) ≤ η →
        (jointWithGOE law n).real (pointwiseInterpolationBad p law E η δ) ≤
          C * (n : ℝ)^C * (jointWithGOE law n).real
            (pointwiseInterpolationBad p law E ((n : ℝ)^(ε/4)*η) (ε/2)) + C*(n : ℝ)^(-D)) :
    PointwiseNearInterpolation p law K σ := by
  let s := ε/4
  have hs : 0 < s := by dsimp [s]; positivity
  let height (n k : ℕ) := max ((n : ℝ)^(σ-1)) ((n : ℝ)^(-s*k))
  have hlevel (k : ℕ) (δ D : ℝ) (hδ : 0 < δ) (hD : 0 < D) :
      ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ∀ E η, E ∈ K → height n k ≤ η →
        (jointWithGOE law n).real (pointwiseInterpolationBad p law E η δ) ≤ C*(n : ℝ)^(-D) := by
    induction k generalizing δ D with
    | zero =>
      refine ⟨1, zero_lt_one, 1, fun n _ hn E η _ hη => ?_⟩
      have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have hbase : 1 ≤ η := by
        have h := (le_max_right ((n : ℝ)^(σ-1)) ((n : ℝ)^(-s*(0:ℕ)))).trans hη
        simpa [height] using h
      have hempty : pointwiseInterpolationBad (n := n) p law E η δ = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        rintro xw ⟨_,i,j,γ,_,hbad⟩
        have hcap := norm_resolventEntry_le_inv_height (interpolate p law γ xw) i j E
          (zero_lt_one.trans_le hbase)
        exact (not_le_of_gt hbad) (hcap.trans ((inv_le_one_of_one_le₀ hbase).trans
          (Real.one_le_rpow hN hδ.le)))
      rw [hempty, measureReal_empty]
      positivity
    | succ k ih =>
      obtain ⟨C, hC, n₁, h₁⟩ := step δ D hδ hD
      obtain ⟨B, hB, n₂, h₂⟩ := ih (ε/2) (D+C) (by positivity) (by positivity)
      refine ⟨C*B+C, by positivity, max n₁ n₂, fun n hn hnpos E η hE hη => ?_⟩
      let N := (n : ℝ)
      have hN₁ : 1 ≤ N := by change (1:ℝ) ≤ (n:ℝ); exact_mod_cast hnpos
      have hN : 0 < N := zero_lt_one.trans_le hN₁
      have hBase : N^(σ-1) ≤ η := (le_max_left _ _).trans hη
      have hη₀ : 0 < η := (Real.rpow_pos_of_pos hN _).trans_le hBase
      have hCoarse : height n k ≤ N^s*η := by
        apply max_le
        · refine hBase.trans ?_
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_rpow hN₁ hs.le) hη₀.le
        · have hScale : N^(-s*(k : ℝ)) = N^s * N^(-s*((k+1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hN]
            congr 1
            push_cast
            ring
          change N^(-s*(k : ℝ)) ≤ _
          rw [hScale]
          exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hη) (by positivity)
      let μ := jointWithGOE law n
      have hStep := h₁ n ((le_max_left _ _).trans hn) hnpos E η hE hBase
      have hPrev := h₂ n ((le_max_right _ _).trans hn) hnpos E (N^s*η) hE hCoarse
      have hPow : N^C * N^(-(D+C)) = N^(-D) := by
        rw [← Real.rpow_add hN]
        congr 1
        ring
      calc
        _ ≤ C*N^C*μ.real (pointwiseInterpolationBad p law E (N^s*η) (ε/2)) + C*N^(-D) := hStep
        _ ≤ C*N^C*(B*N^(-(D+C))) + C*N^(-D) := add_le_add
          (mul_le_mul_of_nonneg_left hPrev (by positivity)) le_rfl
        _ = C*B*(N^C*N^(-(D+C))) + C*N^(-D) := by ring
        _ = _ := by rw [hPow]; ring
  obtain ⟨k, hk⟩ := exists_nat_gt ((1-σ)/s)
  have hExp : -s*(k : ℝ) ≤ σ-1 := by
    have h := (div_lt_iff₀ hs).1 hk
    nlinarith
  intro δ D hδ hD
  obtain ⟨C, hC, n₀, h⟩ := hlevel k δ D hδ hD
  refine ⟨C, hC, n₀, fun n hn hnpos E η hE hη => ?_⟩
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hnpos
  exact h n hn hnpos E η hE (max_le hη ((Real.rpow_le_rpow_of_exponent_le hN hExp).trans hη))

/-- `decreaseetasum`: the conditional Green comparison transfers all nearly
microscopic entry bounds from the perturbed removal to the full interpolation. -/
theorem nearInterpolation_of_greenComparison (green : GreenComparison) (α : ℝ)
    (p : Cutoffs α) (law : EntryLaw α) (lo hi σ : ℝ) (hα : 0 < α) (hα₂ : α < 2)
    (hσ : 0 ≤ σ) (near : NearEntries (perturbedLaw p law) (Icc lo hi) σ) :
    NearInterpolation p law (Icc lo hi) σ := by
  by_cases hσ₁ : σ ≤ 1
  · obtain ⟨ε, hε, step⟩ :=
      exists_interpolation_descent_step green α p law hα hα₂ (Icc lo hi) σ hσ near
    exact nearInterpolation_of_pointwise p law lo hi σ hσ hσ₁
      (pointwiseNearInterpolation_of_descentStep p law (Icc lo hi) σ hε step)
  · have hσ₁' : 1 < σ := lt_of_not_ge hσ₁
    intro δ D hδ hD
    refine ⟨1, zero_lt_one, 0, fun n _ hn => ?_⟩
    let N := (n : ℝ)
    let bad : Set (UpperEntries n × UpperEntries n) :=
      {xw | ∃ E η i j γ, E ∈ Icc lo hi ∧ 0 < η ∧ N^(σ-1) ≤ η ∧
        γ ∈ Icc (0 : ℝ) 1 ∧
        ‖resolventEntry (interpolate p law γ xw) i j E η‖ > N^δ}
    have hN : 1 ≤ N := by
      change (1 : ℝ) ≤ (n : ℝ)
      exact_mod_cast (show 1 ≤ n by omega)
    have hempty : bad = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro xw ⟨E,η,i,j,γ,_,hη,hheight,_,hexceed⟩
      have hη₁ : 1 ≤ η := (Real.one_le_rpow hN (sub_nonneg.mpr hσ₁'.le)).trans hheight
      have hG :=
        (norm_resolventEntry_le_inv_height (interpolate p law γ xw) i j E hη).trans
          (inv_le_one_of_one_le₀ hη₁)
      exact (not_lt_of_ge (hG.trans (Real.one_le_rpow hN hδ.le))) hexceed
    change ((jointWithGOE law n) bad).toReal ≤ _
    rw [hempty, measure_empty, ENNReal.toReal_zero, one_mul]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _

end LevyProbe
