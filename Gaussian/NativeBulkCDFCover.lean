module

public import Gaussian.NativeInitialRankBracketing
import Gaussian.GOEFlow
import Comparison.UniformGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The absolute CDF and density estimates throughout the LSY bulk window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix

namespace LevyProbe

private theorem regularAt_centeredEntries_of_norm {n : ℕ} (hn : 2 ≤ n)
    {u : UpperEntries n} {a r η₀ A : ℝ} (ha : |a| ≤ 1)
    (hreg : RegularAt u a r η₀ 1 A) :
    RegularAt (centeredEntries a u) 0 r η₀ 1 (A+1) := by
  have hA := hreg.1
  have hN : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr ((by norm_num : (1 : ℕ) ≤ 2).trans hn)
  have hNpos := zero_lt_one.trans_le hN
  have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hNorm : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (symmetricFill (centeredEntries a u))‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill u)‖+|a| := by
    have hScalar : Matrix.scalar (Fin n) a = a • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.scalar_apply,h]
    rw [symmetricFill_centeredEntries,hScalar,map_sub,map_smul,map_one]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    have hId : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg a) hId)
  have hPlus : (n : ℝ)^A+|a| ≤ (n : ℝ)^(A+1) := by
    rw [Real.rpow_add hNpos,Real.rpow_one]
    have hB : 1 ≤ (n : ℝ)^A := Real.one_le_rpow hN (by linarith)
    have hN' : 1 ≤ (n : ℝ)-1 := by linarith only [h₂]
    have hProduct : |a| ≤ (n : ℝ)^A*((n : ℝ)-1) :=
      ha.trans (hB.trans (le_mul_of_one_le_right (by positivity) hN'))
    linarith only [hProduct]
  refine ⟨by linarith, hNorm.trans ((add_le_add hreg.2.1 (le_refl |a|)).trans hPlus), ?_⟩
  intro E η hE
  rw [traceResolvent_centeredEntries]
  have hLocal : E+a ∈ Icc (a-r) (a+r) :=
    ⟨by linarith only [hE.1.1],by linarith only [hE.1.2]⟩
  obtain ⟨hlo,hhi⟩ := hreg.2.2 (E+a) η ⟨hLocal,hE.2⟩
  exact ⟨(one_div_le_one_div_of_le (by linarith : 0 < A) (by linarith : A ≤ A+1)).trans_lt hlo,
    hhi.trans (by linarith)⟩

private theorem symmetricFill_centeredEntries_offdiag {n : ℕ} (a : ℝ) (u : UpperEntries n)
    (h : ∀ i j, i ≠ j → symmetricFill u i j = 0) :
    ∀ i j, i ≠ j → symmetricFill (centeredEntries a u) i j = 0 := by
  intro i j hij
  rw [symmetricFill_centeredEntries,Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply_ne _ hij,
    h i j hij,sub_zero]

private theorem measurableEmbedding_centeredEntries {n : ℕ} (a : ℝ) :
    MeasurableEmbedding (centeredEntries (n := n) a) := by
  have h := (Homeomorph.addRight (-diagonalEntries (fun _ : Fin n => a))).isClosedEmbedding.measurableEmbedding
  change MeasurableEmbedding (fun x : UpperEntries n =>
    x + -diagonalEntries (fun _ : Fin n => a)) at h
  have he : centeredEntries (n := n) a = fun x =>
      x + -diagonalEntries (fun _ : Fin n => a) := by
    funext x
    unfold centeredEntries
    exact sub_eq_add_neg _ _
  rw [he]
  exact h

/-- Under the LSY time scales, the absolute CDF has error at most
N to the power ε−1 uniformly throughout any fixed interior fraction of
the regularity window. The boundary density has a deterministic lower bound. -/
theorem eventually_gaussianFrom_bulk_absolute_cdf_and_density
    {δ A ε q D : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hε : 0 < ε)
    (hq : 0 < q) (hq' : q < 1) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ → RegularAt u 0 r η₀ 10 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      (∀ E ∈ Icc (-(q*r)) (q*r), (1/A)/Real.pi ≤ freeDensity u s E) ∧
      (gaussianFrom u s).real {x | ∃ E ∈ Icc (-(q*r)) (q*r),
        (n : ℝ)^(ε-1) < |empiricalSpectralCDF (ascendingGOEEigenvalue x) E -
          (∫ t in Iic E, freeDensity u s t)|} ≤ (n : ℝ)^(-D) := by
  let d := δ/2
  let κ := (1-q)/2
  have hd : 0 < d := half_pos hδ
  have hδd : d ≤ δ := half_le_self hδ.le
  have hκ : 0 < κ := half_pos (sub_pos.mpr hq')
  have hκ₁ : κ ≤ 1 := by dsimp [κ]; linarith only [hq]
  obtain ⟨M,hMsize⟩ := exists_nat_gt (4/κ)
  have hM : 0 < M := Nat.cast_pos.mp ((by positivity : 0 < 4/κ).trans hMsize)
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMesh : 4 ≤ κ*(M : ℝ) := by
    have h := (div_lt_iff₀ hκ).mp hMsize
    simpa only [mul_comm] using h.le
  have hCDF := eventually_gaussianFrom_centered_native_absolute_cdf_le_rpow
    hd (show 1 < A+1 by linarith) hε (show 0 ≤ D+1 by positivity)
  obtain ⟨C,hC,hDensity⟩ := eventually_freeDensity_and_freeStieltjes_native_bounds hd hA
  have hSmall : ∀ᶠ n : ℕ in atTop, (n : ℝ)^(-d) < κ :=
    ((tendsto_rpow_neg_atTop hd).comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds hκ)
  filter_upwards [eventually_ge_atTop (max 2 (M+1)),hCDF,hDensity,hSmall]
    with n hn hCDF hDensity hSmall
  intro u r η₀ s hr hr₁ hη₀ hreg hs₀ hs₁ hDiag
  let N := (n : ℝ)
  let r' := κ*r
  let E := fun j : Fin (M+1) => intervalGridPoint (-(q*r)) (q*r) M j
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hnPos : 0 < n := (by norm_num : 0 < (2 : ℕ)).trans_le hn₂
  letI : Nonempty (Fin n) := ⟨⟨0,hnPos⟩⟩
  let _ : IsProbabilityMeasure (gaussianFrom u s) := gaussianFrom_probability u s
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hnPos
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hη₀pos : 0 < η₀ := (Real.rpow_pos_of_pos hN _).trans_le hη₀
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN _) hη₀pos).trans_le hs₀
  have hr' : 0 < r' := mul_pos hκ hr
  have hr'₁ : r' ≤ 1 := (mul_le_of_le_one_left hr.le hκ₁).trans hr₁
  have hη₀' : N^(d-1) ≤ η₀ :=
    (Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right hδd _)).trans hη₀
  have hs₀' : N^d*η₀ ≤ s :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN₁ hδd) hη₀pos.le).trans hs₀
  have hExp : N^(-δ) ≤ N^(-d) := Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hδd)
  have hSq : r^2 ≤ r := by nlinarith only [mul_le_of_le_one_right hr.le hr₁]
  have hs₁' : s ≤ N^(-d)*r' := by
    have hFactor : N^(-δ) = N^(-d)*N^(-d) := by
      rw [← Real.rpow_add hN]
      congr 1
      dsimp [d]
      ring
    change s ≤ N^(-δ)*r^2 at hs₁
    rw [hFactor] at hs₁
    refine hs₁.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (show N^(-d) ≤ κ from hSmall.le) hSq (sq_nonneg r) hκ.le)
      (Real.rpow_nonneg hN.le _)
  have hScale : N^(2*d)*η₀ < r' := by
    rw [show 2*d=δ by dsimp [d]; ring]
    refine hs₀.trans_lt (hs₁.trans_lt ?_)
    exact (mul_le_mul_of_nonneg_left hSq (Real.rpow_nonneg hN.le _)).trans_lt
      (mul_lt_mul_of_pos_right (hExp.trans_lt hSmall) hr)
  have hEs (j : Fin (M+1)) : E j ∈ Icc (-(q*r)) (q*r) :=
    intervalGridPoint_mem_Icc (by linarith only [mul_nonneg hq.le hr.le]) hM j
  have hLocalReg (j : Fin (M+1)) : RegularAt u (E j) r' η₀ 1 A := by
    refine ⟨hreg.1,hreg.2.1,?_⟩
    intro a b hab
    have hLoc : a ∈ Icc (0-r) (0+r) := by
      have hc : q+κ ≤ 1 := by dsimp [κ]; linarith only [hq']
      have h := mul_le_mul_of_nonneg_right hc hr.le
      rw [add_mul,one_mul] at h
      have hj := hEs j
      exact ⟨by linarith only [hab.1.1,hj.1,h],
        by linarith only [hab.1.2,hj.2,h]⟩
    exact hreg.2.2 a b ⟨hLoc,hab.2.1,hab.2.2.1,hab.2.2.2.trans (by norm_num)⟩
  have hCover (a : ℝ) (ha : a ∈ Icc (-(q*r)) (q*r)) :
      ∃ j : Fin (M+1), a-E j ∈ Icc (-r'/2) (r'/2) := by
    obtain ⟨j,hj⟩ := exists_intervalGridPoint_dist_le ha hM
    have hBound : (q*r-(-(q*r)))/(M : ℝ) ≤ r'/2 := by
      apply (div_le_iff₀ hM').2
      have h := mul_le_mul_of_nonneg_right hMesh hr.le
      have hqr := mul_le_of_le_one_left hr.le hq'.le
      unfold r'
      nlinarith only [h,hqr]
    have hA := abs_le.mp (hj.trans hBound)
    refine ⟨j,?_⟩
    change -r'/2 ≤ a-E j ∧ a-E j ≤ r'/2
    simpa only [neg_div] using hA
  constructor
  · intro a ha
    obtain ⟨j,hj⟩ := hCover a ha
    exact (hDensity u (E j) r' η₀ s hr' hr'₁ hη₀' hScale (hLocalReg j) hs₀' hs₁' hDiag a
      ⟨by linarith only [hj.1],by linarith only [hj.2]⟩).1
  let bad := fun j : Fin (M+1) => {y : UpperEntries n | ∃ a ∈ Icc (-r'/2) (r'/2),
    N^(ε-1) < |empiricalSpectralCDF (ascendingGOEEigenvalue y) a -
      (∫ t in Iic a, freeDensity (centeredEntries (E j) u) s t)|}
  let S := fun j => centeredEntries (E j) ⁻¹' bad j
  have hSub : {x : UpperEntries n | ∃ a ∈ Icc (-(q*r)) (q*r),
      N^(ε-1) < |empiricalSpectralCDF (ascendingGOEEigenvalue x) a -
        (∫ t in Iic a, freeDensity u s t)|} ⊆ ⋃ j, S j := by
    rintro x ⟨a,ha,hbad⟩
    obtain ⟨j,hj⟩ := hCover a ha
    apply mem_iUnion.mpr
    refine ⟨j,a-E j,hj,?_⟩
    rw [empiricalSpectralCDF_centeredEntries,
      ← freeBranchCDF_eq_integral_Iic_freeDensity hnPos _ hs,
      freeBranchCDF_centeredEntries,
      freeBranchCDF_eq_integral_Iic_freeDensity hnPos _ hs]
    exact hbad
  refine (measureReal_mono hSub).trans ((measureReal_iUnion_fintype_le S).trans ?_)
  have hMass (j : Fin (M+1)) : (gaussianFrom u s).real (S j) ≤ N^(-(D+1)) := by
    have hEa : |E j| ≤ 1 := (abs_le.mpr (hEs j)).trans
      ((mul_le_of_le_one_left hr.le hq'.le).trans hr₁)
    have hReg := regularAt_centeredEntries_of_norm hn₂ hEa (hLocalReg j)
    have h := hCDF (centeredEntries (E j) u) r' η₀ s hr' hr'₁ hη₀' hScale hReg hs₀' hs₁'
      (symmetricFill_centeredEntries_offdiag (E j) u hDiag)
    change (gaussianFrom (centeredEntries (E j) u) s).real (bad j) ≤ _ at h
    rw [← gaussianFrom_map_centeredEntries, Measure.real,
      (measurableEmbedding_centeredEntries (E j)).map_apply] at h
    exact h
  calc
    _ ≤ ∑ _j : Fin (M+1), N^(-(D+1)) := Finset.sum_le_sum fun j _ => hMass j
    _ = (M+1 : ℕ)*(N^(-(D+1))) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ N^(-D) := by
      have hMle : ((M+1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
      rw [show -(D+1) = -D+(-1) by ring,Real.rpow_add hN,Real.rpow_neg_one]
      have he : N*(N^(-D)*N⁻¹) = N^(-D) := by
        rw [mul_left_comm,mul_inv_cancel₀ hN.ne',mul_one]
      exact (mul_le_mul_of_nonneg_right hMle (by positivity)).trans_eq he

end LevyProbe
