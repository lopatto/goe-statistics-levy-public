module

public import Gaussian.WeakDiagonalStep
import Local.BulkSpectralVariation
import Gaussian.Subordination

/-! Deterministic initialization for the diagonal Gaussian continuation. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

private theorem gaussianPole_norm_le_inv_height {d : ℝ} {w : ℂ} (hw : 0 < w.im) :
    ‖((d : ℂ)-w)⁻¹‖ ≤ w.im⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ hw
  have h := Complex.abs_im_le_norm ((d : ℂ)-w)
  rwa [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hw] at h

private theorem diagonalPole_mean_le_inv_height_sq {n : ℕ} (hn : 0 < n)
    (d : Fin n → ℝ) {w : ℂ} {η : ℝ} (hη : 0 < η) (hHeight : η ≤ w.im) :
    (n : ℝ)⁻¹ * ∑ i, Complex.normSq (inversePole d w i) ≤ (η⁻¹)^2 := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw := hη.trans_le hHeight
  have hT (i : Fin n) : Complex.normSq (inversePole d w i) ≤ (η⁻¹)^2 := by
    rw [← Complex.sq_norm]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (gaussianPole_norm_le_inv_height (d := d i) hw).trans (inv_anti₀ hη hHeight)
  calc
    _ ≤ (n : ℝ)⁻¹*(∑ _i : Fin n, (η⁻¹)^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hT i) (by positivity)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
        inv_mul_cancel₀ hN.ne',one_mul]

private theorem sqrt_stieltjesVector_im_ratio_le_inv_height {n : ℕ} (hn : 0 < n)
    (d : Fin n → ℝ) {w : ℂ} {η : ℝ} (hη : 0 < η) (hHeight : η ≤ w.im) :
    Real.sqrt ((stieltjesVector d w).im/w.im) ≤ η⁻¹ := by
  have hw := hη.trans_le hHeight
  have hEq : (stieltjesVector d w).im/w.im =
      (n : ℝ)⁻¹*∑ i, Complex.normSq (inversePole d w i) := by
    rw [stieltjesVector_im,Fintype.card_fin]
    simp only [inversePole,map_inv₀,div_eq_mul_inv]
    rw [← Finset.mul_sum]
    field_simp [hw.ne']
  rw [hEq]
  exact Real.sqrt_le_iff.2 ⟨by positivity,diagonalPole_mean_le_inv_height_sq hn d hη hHeight⟩

/-- At a fixed positive height the Stieltjes map is contractive once the time is
small, initializing the trace without an a priori neighborhood hypothesis. -/
theorem deformedDiagonal_seed_of_small_time {n : ℕ} (hn : 0 < n) (u y : UpperEntries n)
    (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E η B : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hTime : s ≤ η^2/2) (hB : 0 ≤ B)
    (hSmall : B ≤ η/4) (hErr : ∀ i, ‖deformedDiagonalSchurError u y s i E η‖ ≤ B) :
    ‖traceResolvent y E η-freeStieltjes u s E η‖ ≤ 8*B/η^2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let d := fun i => symmetricFill u i i
  let m := traceResolvent y E η
  let m₀ := freeStieltjes u s E η
  let z := (E : ℂ)+(η : ℂ)*Complex.I
  let w := z+(s : ℂ)*m
  let w₀ := subordinatePoint u s E η
  obtain ⟨hv₀,hFix⟩ := stieltjesVector_diagonal_subordinatePoint hn u hDiag (E := E) hs hη
  have hm : 0 ≤ m.im := by
    unfold m
    rw [traceResolvent_eq_stieltjesVector,stieltjesVector_im]
    simp only [Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_im,Complex.I_im,
      Complex.I_re,Complex.ofReal_re,mul_one,mul_zero,add_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => div_nonneg hη.le (Complex.normSq_nonneg _))
  have hHeight : η ≤ w.im := by
    have h : w.im = η+s*m.im := by simp [w,z,Complex.mul_im]
    rw [h]
    exact le_add_of_nonneg_right (mul_nonneg hs hm)
  have hHeight₀ : η ≤ w₀.im := by
    change η ≤ (subordinatePoint u s E η).im
    rw [subordinatePoint_im]
    exact le_add_of_nonneg_right (mul_nonneg hs
      (freeStieltjes_isSubordination hn u (E := E) hs hη).1.le)
  have hv := hη.trans_le hHeight
  have hClose : ‖w-w‖ ≤ w.im/4 := by rw [sub_self,norm_zero]; positivity
  have hSmall' : B ≤ w.im/4 := hSmall.trans (by linarith only [hHeight])
  have hResidual := (deformedDiagonalTraceResidual_le_average hn u y hη w hv
    hClose (fun i => (hErr i).trans hSmall') hErr).1
  have hR : ‖m-stieltjesVector d w‖ ≤ 4*B*(η⁻¹)^2 := by
    refine hResidual.trans ?_
    have h := diagonalPole_mean_le_inv_height_sq hn d hη hHeight
    rw [show 4*B/(n : ℝ) = (4*B)*(n : ℝ)⁻¹ by rw [div_eq_mul_inv],mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hShift : ‖w-w₀‖ = s*‖m-m₀‖ := by
    rw [show w-w₀ = (s : ℂ)*(m-m₀) by unfold w w₀ subordinatePoint z m₀; ring,
      norm_mul,Complex.norm_of_nonneg hs]
  have hScale : s*(η⁻¹)^2 ≤ 1/2 := by
    rw [inv_pow,← div_eq_mul_inv]
    apply (div_le_iff₀ (sq_pos_of_pos hη)).2
    linarith only [hTime]
  have hContract : ‖stieltjesVector d w-m₀‖ ≤ ‖m-m₀‖/2 := by
    have hFix' : stieltjesVector d w₀ = m₀ := hFix
    have h := freeConv_stieltjesVector_sub_le d hv (show 0 < w₀.im from hv₀)
    have hBound : ‖stieltjesVector d w-m₀‖ ≤
        ‖w-w₀‖*Real.sqrt ((stieltjesVector d w).im/w.im)*
          Real.sqrt ((stieltjesVector d w₀).im/w₀.im) := by
      calc
        _ = ‖stieltjesVector d w-stieltjesVector d w₀‖ := by rw [hFix']
        _ ≤ _ := h
    refine hBound.trans ?_
    rw [hShift]
    calc
      _ ≤ s*‖m-m₀‖*η⁻¹*η⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (sqrt_stieltjesVector_im_ratio_le_inv_height hn d hη hHeight) (by positivity))
          (sqrt_stieltjesVector_im_ratio_le_inv_height hn d hη hHeight₀)
          (Real.sqrt_nonneg _) (by positivity)
      _ = (s*(η⁻¹)^2)*‖m-m₀‖ := by ring
      _ ≤ (1/2)*‖m-m₀‖ := mul_le_mul_of_nonneg_right hScale (norm_nonneg _)
      _ = _ := by ring
  have hT : ‖m-m₀‖ ≤ 4*B*(η⁻¹)^2+‖m-m₀‖/2 := by
    calc
      _ = ‖(m-stieltjesVector d w)+(stieltjesVector d w-m₀)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hR hContract)
  change ‖m-m₀‖ ≤ _
  rw [div_eq_mul_inv,← inv_pow]
  linarith only [hT]

/-- The original Gaussian Schur good event initializes the weak law
at any fixed positive height where the time is sufficiently small. -/
theorem deformedDiagonal_seed_of_schur_good {n : ℕ} (hn : 0 < n) (u y : UpperEntries n)
    (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0) {s E η L : ℝ}
    (hs : 0 ≤ s) (hη : 0 < η) (hTime : s ≤ η^2/2) (hNη : 1 ≤ (n : ℝ)*η) (hL : 1 ≤ L) :
    let C := 10+200000*Real.sqrt (3/η)
    let B := C*L^2*(η+s)/Real.sqrt ((n : ℝ)*η)
    B ≤ η/4 →
    (∀ i, ‖deformedDiagonalSchurError u y s i E η‖ ≤ deformedDiagonalSchurThreshold y s i E η L) →
    ‖traceResolvent y E η-freeStieltjes u s E η‖ ≤ 8*B/η^2 := by
  intro C B hSmall hGood
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hMinor (i : Fin n) : (normalizedMinorResolventTrace y i E η).im ≤ 3/η := by
    let m₁ := normalizedMinorResolventTrace y i E η
    let m := traceResolvent y E η
    have h := norm_traceResolvent_sub_active_le hn y {i} E η hη
    rw [← normalizedMinorResolventTrace_eq_activeTrace y i E η hη.ne'] at h
    simp only [Finset.card_singleton,Nat.cast_one,mul_one] at h
    have hDiff : ‖m₁-m‖ ≤ 2/η := by
      rw [norm_sub_rev]
      exact h.trans (div_le_div_of_nonneg_left (by norm_num) hη
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hN₁ hη.le))
    have hImDiff := (Complex.im_le_norm (m₁-m)).trans hDiff
    rw [Complex.sub_im] at hImDiff
    have hIm := (Complex.im_le_norm m).trans (norm_traceResolvent_le_inv_height hn y E η hη)
    change m₁.im ≤ 3/η
    rw [show 3/η = 2/η+η⁻¹ by ring]
    linarith only [hIm,hImDiff]
  have hErr (i : Fin n) : ‖deformedDiagonalSchurError u y s i E η‖ ≤ B := by
    refine (hGood i).trans ?_
    have h := deformedDiagonalSchurThreshold_le hN hη hs (show 0 < (1 : ℝ) by norm_num)
      hL hNη (show η+1*s ≤ η+s by simp) (hMinor i)
    refine h.trans_eq ?_
    unfold B C
    ring
  exact deformedDiagonal_seed_of_small_time hn u y hDiag hs hη hTime
    (by unfold B C; positivity) hSmall hErr

end LevyProbe
