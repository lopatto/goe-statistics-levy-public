module

public import Reduction.Contracts
import EntryLaw.ScaledTails

/-! Operator norm and measurability bounds on deterministic starts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace LevyProbe

/-- `eta0rregular`: the Euclidean operator norm of the reflected array is continuous. -/
theorem continuous_symmetricFill_opNorm (n : ℕ) : Continuous (fun x : UpperEntries n =>
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖) := by
  change Continuous (fun x : UpperEntries n => ‖symmetricFill x‖)
  exact (continuous_pi fun _ => continuous_pi fun _ => continuous_apply _).norm

/-- `eta0rregular`: a polynomial entry bound suffices for a polynomial operator norm bound. -/
theorem norm_symmetricFill_le_of_entryBound {n : ℕ} (hn : 0 < n) (x : UpperEntries n) {M : ℝ}
    (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ M) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖ ≤ (n : ℝ) ^ 2 * M := by
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  refine T.opNorm_le_bound (by positivity) fun v => ?_
  let L := (n : ℝ) * M * ‖v‖
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcoord (i : Fin n) : ‖(T v).ofLp i‖ ≤ L := by
    dsimp only [T]
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ j : Fin n, ‖symmetricFill x i j * v.ofLp j‖) ≤ ∑ _ : Fin n, M * ‖v‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hx _) (PiLp.norm_apply_le v j) (norm_nonneg _) hM
      _ = L := by simp [L, mul_assoc]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    (∑ i, ‖(T v).ofLp i‖ ^ 2) ≤ ∑ _ : Fin n, L ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
    _ = (n : ℝ) * L ^ 2 := by simp
    _ ≤ (n : ℝ) ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
    _ = ((n : ℝ) ^ 2 * M * ‖v‖) ^ 2 := by dsimp [L]; ring

/-- `estimatetij1201`: after removal, the probability of violating a polynomial operator
norm bound decays at any fixed power by adjusting the exponent. -/
theorem removedLaw_opNorm_tail {α : ℝ} (hα : 0 < α) (p : Cutoffs α) (law : EntryLaw α)
    (D : ℝ) (hD : 0 < D) : ∃ A > 1, ∃ C > 0, ∀ n : ℕ, 0 < n →
      (removedLaw p law n).real {x | Real.rpow n A <
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖} ≤ C * Real.rpow n (-D) := by
  classical
  obtain ⟨_, C, _, hC, htail⟩ := scaledEntryLaw_tail_bounds hα law
  let B := (D + 1) / α
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B + 2, by linarith, C, hC, ?_⟩
  intro n hn
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let b := (n : ℝ) ^ B
  have hb : 0 < b := Real.rpow_pos_of_pos hn₀ _
  let failure : Set (UpperEntries n) := {x | Real.rpow n (B + 2) <
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖}
  have hfail : MeasurableSet failure := measurableSet_lt measurable_const (continuous_symmetricFill_opNorm n).measurable
  let bad (i : UpperIndex n) : Set (UpperEntries n) := {x | b ≤ |x i|}
  have hsubset : removed p ⁻¹' failure ⊆ ⋃ i, bad i := by
    intro x hx
    by_contra h
    have he (i : UpperIndex n) : |(removed p x) i| ≤ b := by
      have hxi : |x i| < b := lt_of_not_ge fun hi => h (mem_iUnion.2 ⟨i, hi⟩)
      unfold removed
      split
      · exact hxi.le
      · simpa only [abs_zero] using hb.le
    have hnorm := norm_symmetricFill_le_of_entryBound hn (removed p x) hb.le he
    have hexp : (n : ℝ) ^ 2 * b = Real.rpow n (B + 2) := by
      change (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ B = (n : ℝ) ^ (B + 2)
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn₀]
      congr 1
      norm_num [add_comm]
    rw [hexp] at hnorm
    exact (not_lt_of_ge hnorm) hx
  have htailcoord (i : UpperIndex n) : (levySequence law n).real (bad i) ≤ C / ((n : ℝ) * b ^ α + 1) := by
    have hmap : (levySequence law n).map (Function.eval i) = scaledEntryLaw law n := by
      unfold levySequence
      rw [Measure.pi_map_eval]
      simp
    have htailMeas : MeasurableSet {y : ℝ | b ≤ |y|} := measurableSet_le measurable_const (by fun_prop)
    have heval : Measurable (Function.eval i : UpperEntries n → ℝ) := measurable_pi_apply i
    have hpre : Function.eval i ⁻¹' {y : ℝ | b ≤ |y|} = bad i := rfl
    simpa only [← hmap, Measure.real, Measure.map_apply heval htailMeas, hpre] using
      (htail n hn b hb.le).2
  have hnum : (Fintype.card (UpperIndex n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h := Fintype.card_le_of_injective (Subtype.val : UpperIndex n → Fin n × Fin n)
      Subtype.val_injective
    simpa [pow_two] using (show (Fintype.card (UpperIndex n) : ℝ) ≤
      (Fintype.card (Fin n × Fin n) : ℝ) by exact_mod_cast h)
  change (removedLaw p law n).real failure ≤ _
  unfold removedLaw Measure.real
  rw [Measure.map_apply (measurable_removed p n) hfail]
  change (levySequence law n).real (removed p ⁻¹' failure) ≤ _
  calc
    _ ≤ (levySequence law n).real (⋃ i, bad i) := measureReal_mono hsubset
    _ ≤ ∑ i, (levySequence law n).real (bad i) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _ : UpperIndex n, C / ((n : ℝ) * b ^ α + 1) := Finset.sum_le_sum fun i _ => htailcoord i
    _ = (Fintype.card (UpperIndex n) : ℝ) * (C / ((n : ℝ) * b ^ α + 1)) := by simp
    _ ≤ (n : ℝ) ^ 2 * (C / ((n : ℝ) * b ^ α + 1)) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ (n : ℝ) ^ 2 * (C / ((n : ℝ) * b ^ α)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC.le (by positivity) (by linarith))
        (sq_nonneg (n : ℝ))
    _ = C * Real.rpow n (-D) := by
      have hpow : (n : ℝ) * b ^ α = (n : ℝ) ^ (D + 2) := by
        dsimp [b, B]
        rw [← Real.rpow_mul hn₀.le, div_mul_cancel₀ _ hα.ne']
        calc
          (n : ℝ) * (n : ℝ) ^ (D + 1) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (D + 1) := by
            rw [Real.rpow_one]
          _ = (n : ℝ) ^ (D + 2) := by rw [← Real.rpow_add hn₀]; congr 1; ring
      rw [hpow]
      have hexp : (n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ (D + 2) = (n : ℝ) ^ (-D) := by
        rw [← Real.rpow_sub hn₀]
        congr 1; ring
      change (n : ℝ) ^ (2 : ℕ) * (C / (n : ℝ) ^ (D + 2)) = C * (n : ℝ) ^ (-D)
      rw [← hexp, ← Real.rpow_natCast (n : ℝ) 2]
      norm_num
      ring

/-- `mn`: at a fixed positive height the normalized trace is continuous in the matrix. -/
theorem continuous_traceResolvent {n : ℕ} (u η : ℝ) (hη : η ≠ 0) :
    Continuous (fun x : UpperEntries n => traceResolvent x u η) := by
  unfold traceResolvent diagonalResolvent
  exact (continuous_finsetSum _ fun i _ => continuous_resolventEntry i i u η hη).div_const _

/-- `universalityperturbation3`: the common good starts for the full local-law rectangle. -/
def traceGoodStarts {n : ℕ} (α : ℝ) (K : Set ℝ) (low high err A : ℝ) : Set (UpperEntries n) :=
  {x | ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖ ≤ Real.rpow n A ∧
    ∀ u η, InRectangle K low high u η →
      ‖traceResolvent x u η - stieltjes α ((u : ℂ) + Complex.I * (η : ℂ))‖ ≤ err}

/-- `universalityperturbation3`: the simultaneous trace and operator norm good event is Borel. -/
theorem isClosed_traceGoodStarts {n : ℕ} (α : ℝ) (K : Set ℝ) (low high err A : ℝ) :
    IsClosed (traceGoodStarts (n := n) α K low high err A) := by
  let rectangle := {z : ℝ × ℝ // InRectangle K low high z.1 z.2}
  let slice (z : rectangle) : Set (UpperEntries n) :=
    {x | ‖traceResolvent x z.1.1 z.1.2 - stieltjes α ((z.1.1 : ℂ) + Complex.I * (z.1.2 : ℂ))‖ ≤ err}
  have hrepr : traceGoodStarts (n := n) α K low high err A =
      {x | ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖ ≤ Real.rpow n A} ∩
        ⋂ z, slice z := by
    ext x
    simp only [traceGoodStarts, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hnorm, htrace⟩
      exact ⟨hnorm, fun z => htrace z.1.1 z.1.2 z.2⟩
    · rintro ⟨hnorm, htrace⟩
      exact ⟨hnorm, fun u η h => htrace ⟨(u, η), h⟩⟩
  rw [hrepr]
  apply (isClosed_le (continuous_symmetricFill_opNorm n) continuous_const).inter
  apply isClosed_iInter
  intro z
  exact isClosed_le (((continuous_traceResolvent z.1.1 z.1.2 z.2.2.1.ne').sub continuous_const).norm)
    continuous_const

/-- `eta0rregular`: convert trace closeness on a contained rectangle to regularity. -/
theorem regularAt_of_mem_traceGoodStarts {n : ℕ} {α E r low high err A low' high' B : ℝ}
    {K : Set ℝ} {x : UpperEntries n} (hx : x ∈ traceGoodStarts α K low high err A)
    (hn : 1 ≤ (n : ℝ)) (hAB : A ≤ B) (hB : 1 < B) (hK : Icc (E-r) (E+r) ⊆ K)
    (hlow : low ≤ low') (hhigh : high' ≤ high)
    (htrace : ∀ u η, InRectangle (Icc (E-r) (E+r)) low' high' u η →
      1 / B + err < (stieltjes α ((u : ℂ) + Complex.I * (η : ℂ))).im ∧
      (stieltjes α ((u : ℂ) + Complex.I * (η : ℂ))).im + err ≤ B) :
    RegularAt x E r low' high' B := by
  refine ⟨hB, hx.1.trans (Real.rpow_le_rpow_of_exponent_le hn hAB), ?_⟩
  intro u η h
  obtain ⟨hl, hu⟩ := htrace u η h
  have herr := hx.2 u η ⟨hK h.1, h.2.1, hlow.trans h.2.2.1, h.2.2.2.trans hhigh⟩
  have him := (Complex.abs_im_le_norm (traceResolvent x u η -
    stieltjes α ((u : ℂ) + Complex.I * (η : ℂ)))).trans herr
  rw [Complex.sub_im] at him
  have hbounds := abs_le.mp him
  constructor <;> linarith

/-- `universalityperturbation3`: a norm bound and the removal trace estimate fail with
arbitrarily small polynomial probability, using the bound required for the selected test. -/
theorem exists_traceGoodStarts_of_removalLocalLaw {α : ℝ} (hα : 0 < α)
    {p : Cutoffs α} {law : EntryLaw α} {K : Set ℝ} {q high rate : ℝ} {power : ℝ → ℝ}
    (hlocal : RemovalLocalLaw p law K q high rate power) (D : ℝ) (hD : 0 < D) :
    ∃ A > 1, ∃ C > 0, ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      (removedLaw p law n).real
        (traceGoodStarts α K (Real.rpow n (-q)) high (C * Real.rpow n (-rate)) A)ᶜ ≤
          B * Real.rpow n (-D) := by
  obtain ⟨C, hC, N, hN⟩ := hlocal
  obtain ⟨A, hA, Cₙ, hCₙ, hnorm⟩ := removedLaw_opNorm_tail hα p law D hD
  refine ⟨A, hA, C, hC, Cₙ + C, by positivity, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, C * D ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop N, hlog] with n hn hnN hnlog
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let normBad : Set (UpperEntries n) := {x | Real.rpow n A <
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖}
  let traceBad : Set (UpperEntries n) := {x | ∃ u η, InRectangle K (Real.rpow n (-q)) high u η ∧
    ‖traceResolvent x u η - stieltjes α ((u : ℂ) + Complex.I * (η : ℂ))‖ > C * Real.rpow n (-rate)}
  have hsubset : (traceGoodStarts (n := n) α K (Real.rpow n (-q)) high (C * Real.rpow n (-rate)) A)ᶜ ⊆
      normBad ∪ traceBad := by
    intro x hx
    by_contra h
    simp only [mem_union, not_or, normBad, traceBad, mem_ofPred_eq, not_lt, not_exists] at h
    exact hx ⟨h.1, fun u η hrect => le_of_not_gt fun hgt => h.2 u η ⟨hrect, hgt⟩⟩
  have hpower : Real.exp (-(Real.log n)^2 / C) ≤ Real.rpow n (-D) := by
    change Real.exp (-(Real.log n)^2 / C) ≤ (n : ℝ) ^ (-D)
    rw [Real.rpow_def_of_pos hn₀, Real.exp_le_exp]
    apply (div_le_iff₀ hC).2
    have hlogpos : 0 ≤ Real.log n := (mul_nonneg hC.le hD.le).trans hnlog
    nlinarith [mul_le_mul_of_nonneg_right hnlog hlogpos]
  calc
    _ ≤ (removedLaw p law n).real (normBad ∪ traceBad) := measureReal_mono hsubset
    _ ≤ (removedLaw p law n).real normBad + (removedLaw p law n).real traceBad :=
      measureReal_union_le _ _
    _ ≤ Cₙ * Real.rpow n (-D) + C * Real.rpow n (-D) :=
      add_le_add (hnorm n hn) ((hN n hnN hn).1.trans (mul_le_mul_of_nonneg_left hpower hC.le))
    _ = (Cₙ + C) * Real.rpow n (-D) := by ring

end LevyProbe
