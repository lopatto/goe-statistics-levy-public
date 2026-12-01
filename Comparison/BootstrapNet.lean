module

public import Comparison.InterpolationEvent
import Comparison.ResolventHeight
import Comparison.ResolventVariation
import Comparison.UniformGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Finite nets for the interpolation and spectral windows

A mesh of n^-8 in the interpolation parameter and a mesh of order n^-4
in the spectral parameters suffice at heights at least n^-1. The resulting
error is bounded by a fixed constant, which can be absorbed into the slack
between two positive powers of the dimension.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace LevyProbe

private theorem inv_height_le_dimension {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : (n : ℝ)⁻¹ ≤ η) :
    0 < η ∧ η⁻¹ ≤ (n : ℝ) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hη' := (inv_pos.mpr hN).trans_le hη
  refine ⟨hη', ?_⟩
  rw [← inv_inv (n : ℝ)]
  exact (inv_le_inv₀ hη' (inv_pos.mpr hN)).2 hη

private theorem resolvent_interpolation_grid_diff_le {α : ℝ} {n : ℕ} (hn : 0 < n) (p : Cutoffs α)
    (law : EntryLaw α) (xw : UpperEntries n × UpperEntries n) (i j : Fin n) (E : ℝ) {η s t : ℝ}
    (hη : (n : ℝ)⁻¹ ≤ η) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (htime : gaussianTime p law n ≤ 1) (hw : ∀ k, |xw.2 k| ≤ 2)
    (hd : |s-t| ≤ 1 / ((n : ℝ) ^ (8:ℕ))) :
    ‖resolventEntry (interpolate p law s xw) i j E η - resolventEntry (interpolate p law t xw) i j E η‖ ≤ 5 := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hη', hinv⟩ := inv_height_le_dimension hn hη
  have hpow : 1 / ((n : ℝ)^8) = (((n : ℝ)^4)⁻¹)^2 := by field_simp
  have hroot : Real.sqrt |s-t| ≤ ((n : ℝ)^4)⁻¹ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (abs_nonneg _), ← hpow]
    exact hd
  calc
    _ ≤ (n : ℝ)^2 * η⁻¹ * η⁻¹ * ((1+2*2) * Real.sqrt |s-t|) :=
      norm_resolventEntry_interpolate_sub_le hn p law xw i j E hη' hs ht htime (by norm_num) hw
    _ ≤ (n : ℝ)^2 * (n : ℝ) * (n : ℝ) * ((1+2*2) * ((n : ℝ)^4)⁻¹) := by gcongr
    _ = 5 := by field_simp; norm_num

/-- `probabilitygijgammaestimate`: convert a bound at each interpolation parameter
into a bound for the whole interpolation, with one Gaussian-tail error. -/
theorem pointwiseInterpolationBad_measure_le_grid {α : ℝ} {n : ℕ} (hn : 0 < n)
    (p : Cutoffs α) (law : EntryLaw α) (E : ℝ) {η δ B P : ℝ} (hη : (n : ℝ)⁻¹ ≤ η)
    (htime : gaussianTime p law n ≤ 1) (hgap : B + 5 ≤ (n : ℝ)^δ)
    (hP : ∀ γ ∈ Icc (0 : ℝ) 1, (jointWithGOE law n).real
      {xw | ∃ i j, B < ‖resolventEntry (interpolate p law γ xw) i j E η‖} ≤ P) :
    (jointWithGOE law n).real (pointwiseInterpolationBad p law E η δ) ≤
      ((n : ℝ)^8+1)*P + (jointWithGOE law n).real {xw | ∃ k : UpperIndex n, 2 < |xw.2 k|} := by
  classical
  let μ := jointWithGOE law n
  let M := n^8
  have hM : 0 < M := pow_pos hn _
  let grid (a : Fin (M+1)) := intervalGridPoint 0 1 M a
  let S (a : Fin (M+1)) := {xw : UpperEntries n × UpperEntries n |
    ∃ i j, B < ‖resolventEntry (interpolate p law (grid a) xw) i j E η‖}
  let T := {xw : UpperEntries n × UpperEntries n | ∃ k : UpperIndex n, 2 < |xw.2 k|}
  have hS : pointwiseInterpolationBad (n := n) p law E η δ ⊆ (⋃ a, S a) ∪ T := by
    rintro xw ⟨_, i, j, γ, hγ, hBad⟩
    by_cases hT : xw ∈ T
    · exact Or.inr hT
    · refine Or.inl ?_
      obtain ⟨a, ha⟩ := exists_intervalGridPoint_dist_le hγ hM
      have hgrid : grid a ∈ Icc (0 : ℝ) 1 := intervalGridPoint_mem_Icc zero_le_one hM a
      have hmesh : |γ-grid a| ≤ 1 / ((n : ℝ)^8) := by simpa [grid, M] using ha
      have hw (k : UpperIndex n) : |xw.2 k| ≤ 2 := le_of_not_gt fun hw => hT ⟨k, hw⟩
      have hdiff := resolvent_interpolation_grid_diff_le hn p law xw i j E hη hγ hgrid htime hw hmesh
      let G := resolventEntry (interpolate p law γ xw) i j E η
      let G' := resolventEntry (interpolate p law (grid a) xw) i j E η
      have htri : ‖G‖ ≤ ‖G-G'‖+‖G'‖ := by simpa only [sub_add_cancel] using norm_add_le (G-G') G'
      have hB : B < ‖G'‖ := by
        change (n : ℝ)^δ < ‖G‖ at hBad
        change ‖G-G'‖ ≤ 5 at hdiff
        linarith
      exact mem_iUnion.2 ⟨a, i, j, hB⟩
  calc
    _ ≤ μ.real ((⋃ a, S a) ∪ T) := measureReal_mono hS
    _ ≤ μ.real (⋃ a, S a) + μ.real T := measureReal_union_le _ _
    _ ≤ (∑ a : Fin (M+1), μ.real (S a)) + μ.real T :=
      add_le_add (measureReal_iUnion_fintype_le S) le_rfl
    _ ≤ (∑ _a : Fin (M+1), P) + μ.real T := by
      exact add_le_add (Finset.sum_le_sum fun a _ => hP (grid a) (intervalGridPoint_mem_Icc zero_le_one hM a)) le_rfl
    _ = _ := by simp [M, T, μ, nsmul_eq_mul]

/-- `e:unioninput`: a uniform probability bound for each fixed spectral parameter. -/
def PointwiseNearInterpolation {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    (K : Set ℝ) (σ : ℝ) : Prop :=
  ∀ δ D : ℝ, 0 < δ → 0 < D → ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
    ∀ E η : ℝ, E ∈ K → (n : ℝ)^(σ-1) ≤ η →
      (jointWithGOE law n).real (pointwiseInterpolationBad p law E η δ) ≤ C*(n : ℝ)^(-D)

private theorem norm_resolventEntry_spectral_grid_diff_le {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    (i j : Fin n) {E E' η η' R : ℝ} (hη : (n : ℝ)⁻¹ ≤ η) (hη' : (n : ℝ)⁻¹ ≤ η')
    (hmesh : |E-E'|+|η-η'| ≤ R / ((n : ℝ)^4)) :
    ‖resolventEntry x i j E η - resolventEntry x i j E' η'‖ ≤ R := by
  obtain ⟨hη₀, hη₁⟩ := inv_height_le_dimension hn hη
  obtain ⟨hη'₀, hη'₁⟩ := inv_height_le_dimension hn hη'
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    _ ≤ (n : ℝ)^2 * η⁻¹ * (η')⁻¹ * (|E-E'|+|η-η'|) :=
      norm_resolventEntry_sub_spectral_le x i j E E' hη₀ hη'₀
    _ ≤ (n : ℝ)^2 * (n : ℝ) * (n : ℝ) * (R / ((n : ℝ)^4)) := by gcongr
    _ = _ := by field_simp

/-- `bddeltaprobabilityestimate2`: a pair of polynomial-size interval grids
upgrades the pointwise estimate to the whole spectral rectangle. -/
theorem nearInterpolation_of_pointwise {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    (lo hi σ : ℝ) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hpoint : PointwiseNearInterpolation p law (Icc lo hi) σ) : NearInterpolation p law (Icc lo hi) σ := by
  classical
  intro δ D hδ hD
  by_cases hlo : lo ≤ hi
  · let R := hi-lo+1
    have hR : 0 < R := by dsimp [R]; linarith
    have hlim : Tendsto (fun n : ℕ => (n : ℝ)^(δ/2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < δ/2)).comp tendsto_natCast_atTop_atTop
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually (eventually_ge_atTop (R+2)))
    obtain ⟨C, hC, N₂, hN₂⟩ := hpoint (δ/2) (D+8) (by positivity) (by positivity)
    refine ⟨4*C, by positivity, max N₁ N₂, fun n hn hnpos => ?_⟩
    let N := (n : ℝ)
    have hN : 0 < N := Nat.cast_pos.mpr hnpos
    have hN' : 1 ≤ N := by change (1 : ℝ) ≤ (n : ℝ); exact_mod_cast hnpos
    let η₀ := N^(σ-1)
    have hη : 0 < η₀ := by dsimp [η₀]; positivity
    have hη₁ : η₀ ≤ 1 := by
      simpa only [Real.rpow_zero] using
        (Real.rpow_le_rpow_of_exponent_le hN' (show σ-1 ≤ 0 by linarith))
    have hηN : N⁻¹ ≤ η₀ := by
      simpa [Real.rpow_neg hN.le, Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hN' (show (-1:ℝ) ≤ σ-1 by linarith))
    have hX := hN₁ n ((le_max_left _ _).trans hn)
    have hgap : N^(δ/2) + R ≤ N^δ := by
      have hsquare : (N^(δ/2))^2 = N^δ := by
        rw [← Real.rpow_mul_natCast hN.le, show δ/2 * ((2:ℕ):ℝ) = δ by norm_num]
      rw [← hsquare]
      change R+2 ≤ N^(δ/2) at hX
      nlinarith [mul_nonneg (show 0 ≤ N^(δ/2)-2 by linarith) (show 0 ≤ N^(δ/2) by positivity)]
    let M := n^4
    have hM : 0 < M := pow_pos hnpos _
    let e (a : Fin (M+1)) := intervalGridPoint lo hi M a
    let y (b : Fin (M+1)) := intervalGridPoint η₀ 1 M b
    let μ := jointWithGOE law n
    let U := {xw : UpperEntries n × UpperEntries n | ∃ E η i j γ,
      E ∈ Icc lo hi ∧ 0 < η ∧ η₀ ≤ η ∧ γ ∈ Icc (0 : ℝ) 1 ∧
      (N^δ) < ‖resolventEntry (interpolate p law γ xw) i j E η‖}
    let S (a b : Fin (M+1)) := pointwiseInterpolationBad (n := n) p law (e a) (y b) (δ/2)
    have hsubset : U ⊆ ⋃ a, ⋃ b, S a b := by
      rintro xw ⟨E, η, i, j, γ, hE, hη', hη₀, hγ, hbad⟩
      have hηlim : η ≤ 1 := by
        by_contra! hηlim
        have hcap : ‖resolventEntry (interpolate p law γ xw) i j E η‖ ≤ 1 :=
          (norm_resolventEntry_le_inv_height _ i j E hη').trans
            (inv_le_one_of_one_le₀ hηlim.le)
        exact (not_le_of_gt hbad) (hcap.trans (Real.one_le_rpow hN' hδ.le))
      obtain ⟨a, ha⟩ := exists_intervalGridPoint_dist_le hE hM
      obtain ⟨b, hb⟩ := exists_intervalGridPoint_dist_le (show η ∈ Icc η₀ 1 from ⟨hη₀,hηlim⟩) hM
      have hy : η₀ ≤ y b := (intervalGridPoint_mem_Icc hη₁ hM b).1
      have hmesh : |E-e a|+|η-y b| ≤ R/N^4 := by
        have hA : |E-e a| ≤ (hi-lo)/N^4 := by simpa [e, M, N] using ha
        have hB : |η-y b| ≤ (1-η₀)/N^4 := by simpa [y, M, N] using hb
        exact (add_le_add hA hB).trans (by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by dsimp [R]; linarith) (by positivity))
      have hdiff := norm_resolventEntry_spectral_grid_diff_le hnpos (interpolate p law γ xw) i j
        (hηN.trans hη₀) (hηN.trans hy) hmesh
      let G := resolventEntry (interpolate p law γ xw) i j E η
      let G' := resolventEntry (interpolate p law γ xw) i j (e a) (y b)
      have htri : ‖G‖ ≤ ‖G-G'‖+‖G'‖ := by simpa only [sub_add_cancel] using norm_add_le (G-G') G'
      have hB : N^(δ/2) < ‖G'‖ := by
        change N^δ < ‖G‖ at hbad
        change ‖G-G'‖ ≤ R at hdiff
        linarith
      exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨b, 0, i, j, γ, hγ, hB⟩⟩
    have hprob (a b : Fin (M+1)) : μ.real (S a b) ≤ C*N^(-(D+8)) :=
      hN₂ n ((le_max_right _ _).trans hn) hnpos (e a) (y b)
        (intervalGridPoint_mem_Icc hlo hM a) ((intervalGridPoint_mem_Icc hη₁ hM b).1)
    change μ.real U ≤ 4*C*N^(-D)
    calc
      _ ≤ μ.real (⋃ a, ⋃ b, S a b) := measureReal_mono hsubset
      _ ≤ ∑ a : Fin (M+1), ∑ b : Fin (M+1), μ.real (S a b) :=
        (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun _ _ => measureReal_iUnion_fintype_le _)
      _ ≤ ∑ _a : Fin (M+1), ∑ _b : Fin (M+1), C*N^(-(D+8)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hprob a b
      _ = ((N^4+1)^2)*(C*N^(-(D+8))) := by
        simp [M, N, nsmul_eq_mul]
        ring
      _ ≤ ((2*N^4)^2)*(C*N^(-(D+8))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by linarith [one_le_pow₀ hN' (n := 4)]) 2) (by positivity)
      _ = _ := by
        have heq : (2 * N^4)^2 * (C * N^(-(D+8))) = 4*C*(N^(8:ℕ)*N^(-(D+8))) := by ring
        rw [heq, ← Real.rpow_natCast N 8, ← Real.rpow_add hN]
        congr 2
        ring
  · refine ⟨1, zero_lt_one, 0, fun n _ hn => ?_⟩
    have he : Icc lo hi = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hlo)
    simp [he]
    positivity

end LevyProbe
