module

public import Gaussian.CharacteristicSlope
public import Gaussian.NativeRegularity
public import Local.Resolvent

/-! The diagonal initial resolvent and its finite physical characteristic. -/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators Ring

namespace LevyProbe

/-- The resolvent of a diagonal input in its fixed coordinates has the
actual inverse poles on the diagonal. -/
theorem resolventEntry_eq_diag_inversePole {n : ℕ} (x : UpperEntries n)
    (hDiag : ∀ i j, i ≠ j → symmetricFill x i j = 0)
    {w : ℂ} (hw : 0 < w.im) (i j : Fin n) :
    resolventEntry x i j w.re w.im =
      if i = j then inversePole (fun k => symmetricFill x k k) w i else 0 := by
  have hx : complexifiedMatrix x = Matrix.diagonal (fun i => (symmetricFill x i i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [complexifiedMatrix]
    · simp [complexifiedMatrix,Matrix.diagonal_apply_ne _ hij,hDiag i j hij]
  have harg : (w.re : ℂ)+(w.im : ℂ)*Complex.I = w := Complex.re_add_im w
  rw [resolventEntry_eq_inv_sub_scalar x i j w.re w.im hw.ne',hx,harg,
    Matrix.smul_one_eq_diagonal,Matrix.diagonal_sub,Matrix.inv_diagonal]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    let f (j : Fin n) := (symmetricFill x j j : ℂ)-w
    have hUnit : IsUnit f := Pi.isUnit_iff.2 fun j => isUnit_iff_ne_zero.2 (by
      intro h
      have hIm := congrArg Complex.im h
      simp [f,hw.ne'] at hIm)
    have hEval := hUnit.map_ringInverse (Pi.evalRingHom (fun _ : Fin n => ℂ) i)
    change f⁻¹ʳ i = (f i)⁻¹ʳ at hEval
    rw [Ring.inverse_eq_inv] at hEval
    simp only [eq_self,ite_true]
    change f⁻¹ʳ i = (f i)⁻¹
    exact hEval
  · rw [Matrix.diagonal_apply_ne _ hij,ite_eq_right hij]

/-- A diagonal deterministic input has the empirical Stieltjes transform of its actual
diagonal entries, even when the eigenvalue enumeration orders them differently. -/
theorem traceResolvent_eq_diagonalStieltjesVector {n : ℕ} (x : UpperEntries n)
    (hDiag : ∀ i j, i ≠ j → symmetricFill x i j = 0)
    {w : ℂ} (hw : 0 < w.im) :
    traceResolvent x w.re w.im = stieltjesVector (fun i => symmetricFill x i i) w := by
  have hEntry (i : Fin n) :
      diagonalResolvent x i w.re w.im = inversePole (fun i => symmetricFill x i i) w i := by
    simpa only [diagonalResolvent,eq_self,ite_true] using
      resolventEntry_eq_diag_inversePole x hDiag hw i i
  unfold traceResolvent stieltjesVector
  simp_rw [hEntry]
  rw [Fintype.card_fin]
  simp only [div_eq_mul_inv,inversePole]
  ring

/-- Exact fixed-point identity in the diagonal-entry enumeration. -/
theorem stieltjesVector_diagonal_subordinatePoint {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill x i j = 0)
    {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    let w := subordinatePoint x s E η
    0 < w.im ∧ stieltjesVector (fun i => symmetricFill x i i) w = freeStieltjes x s E η := by
  intro w
  have hFix := freeStieltjes_isSubordination hn x (E := E) hs hη
  have hW : 0 < w.im := by
    change 0 < (subordinatePoint x s E η).im
    rw [subordinatePoint_im]
    exact add_pos_of_pos_of_nonneg hη (mul_nonneg hs hFix.1.le)
  refine ⟨hW,?_⟩
  rw [← traceResolvent_eq_diagonalStieltjesVector x hDiag hW,show w.re = _ from subordinatePoint_re _ _ _ _,
    show w.im = _ from subordinatePoint_im _ _ _ _]
  exact hFix.2.symm

/-- The physical characteristic of a diagonal regular input has stable slope up to
the height at which the Poisson comparison remains in the input rectangle. -/
theorem diagonalCharacteristic_regular_slope {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill x i j = 0)
    {s E η E₀ r η₀ A : ℝ} (hs : 0 < s) (hη : 0 < η) (hA : 1 < A)
    (hreg : RegularAt x E₀ r η₀ 1 A)
    (hmem : subordinatePoint x s E η ∈ characteristicInput E₀ r η₀)
    (hheight : 4*A^2*(subordinatePoint x s E η).im ≤ 1) :
    let d := fun i => symmetricFill x i i
    let w := subordinatePoint x s E η
    let c := 1/A
    let L := 4*A^2
    c ≤ (freeStieltjes x s E η).im ∧ (freeStieltjes x s E η).im ≤ A ∧
    characteristicMass d s w ≤ 1 ∧
    min 1 (c/(A*(1+L^2))) ≤ (characteristicSlope d s w).re := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro d w c L
  obtain ⟨hw,hFix⟩ := stieltjesVector_diagonal_subordinatePoint hn x hDiag hs.le hη
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hL : 0 < L := by unfold L; positivity
  have hL₁ : 1 ≤ L := by unfold L; nlinarith only [hA,sq_nonneg (A-1)]
  have hChar : characteristic d s w = (E : ℂ)+(η : ℂ)*Complex.I := by
    unfold characteristic
    rw [hFix]
    unfold w subordinatePoint
    ring
  have hZI : ((E : ℂ)+(η : ℂ)*Complex.I).im = η := by simp [Complex.mul_im]
  have hB := hreg.2.2 w.re w.im ⟨hmem.1,hw,hmem.2.1,hmem.2.2⟩
  rw [traceResolvent_eq_diagonalStieltjesVector x hDiag hw] at hB
  have hLv : 0 < L*w.im := mul_pos hL hw
  have hLv₀ : η₀ ≤ L*w.im :=
    hmem.2.1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL₁ hw.le)
  let w' : ℂ := (w.re : ℂ)+(L*w.im : ℝ)*Complex.I
  have hR : w'.re = w.re := by simp [w',Complex.mul_re]
  have hI : w'.im = L*w.im := by simp [w',Complex.mul_im]
  have hH := hreg.2.2 w'.re w'.im ⟨hR ▸ hmem.1, hI ▸ hLv,hI ▸ hLv₀,hI ▸ hheight⟩
  rw [traceResolvent_eq_diagonalStieltjesVector x hDiag (hI ▸ hLv)] at hH
  have hTail : 2*A/L ≤ c/2 := by unfold L c; field_simp [hA₀.ne']; norm_num
  have hMass := (mem_closedCharacteristicDomain_of_upper hs hw (by rw [hChar,hZI]; exact hη)).2
  have hSlope := re_characteristicSlope_pos_of_poisson_bounds d hs hw
    (hZI.symm ▸ hη.le) hChar (div_pos one_pos hA₀) hA₀ hL hB.1.le hB.2 hH.2 hTail
  rw [hFix] at hB
  exact ⟨hB.1.le,hB.2,hMass,hSlope⟩

end LevyProbe
