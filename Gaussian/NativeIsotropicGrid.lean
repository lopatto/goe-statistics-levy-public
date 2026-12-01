module

public import Gaussian.IsotropicGaussianGrid
public import Gaussian.NativeGaussianSlope
public import Gaussian.WeakDiagonalGrid
import Local.BulkMinorPowerMean

/-! The full native diagonal-start Gaussian isotropic estimate on the finite grid. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology BigOperators

namespace LevyProbe

private theorem nativeIsotropic_grid_tail_le {n : ℕ} (hn : 1 ≤ n)
    {D : ℝ} (hExp : Real.exp (-(Real.log n)^2) ≤ (n : ℝ)^(-(D+21))) :
    let M := n^5
    let N := (n : ℝ)
    let ζ := Real.exp (-(Real.log n)^2)
    let P := ((M : ℝ)+1)^2*N*4*ζ
    ((M : ℝ)+1)^2*(2*(P+N^2*4*ζ)+2*ζ) ≤ 168*(n : ℝ)^(-D) := by
  intro M N ζ P
  have hN : 1 ≤ N := Nat.one_le_cast.2 hn
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hζ : 0 ≤ ζ := Real.exp_nonneg _
  have hM : (M : ℝ)+1 ≤ 2*N^5 := by
    unfold M N
    push_cast
    have h := one_le_pow₀ hN (n := 5)
    linarith only [h]
  have hM₂ : ((M : ℝ)+1)^2 ≤ 4*N^10 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (M : ℝ)+1) hM 2
    exact h.trans_eq (by ring)
  have hN₂ : N^2 ≤ N^11 := pow_le_pow_right₀ hN (by omega)
  have hN₁₁ : 1 ≤ N^11 := one_le_pow₀ hN
  have hP : P ≤ 16*N^11*ζ := by
    unfold P
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM₂ hN₀.le) (by norm_num)) hζ).trans_eq (by ring)
  have hLin : N^2*4*ζ ≤ 4*N^11*ζ := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN₂ (by norm_num)) hζ).trans_eq (by ring)
  have hSig : 2*ζ ≤ 2*N^11*ζ := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN₁₁ (by norm_num : 0 ≤ (2 : ℝ))) hζ
    rw [mul_one] at h
    exact h
  have hSum : 2*(P+N^2*4*ζ)+2*ζ ≤ 42*N^11*ζ :=
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hP hLin) (by norm_num)) hSig).trans_eq (by ring)
  calc
    _ ≤ (4*N^10)*(42*N^11*ζ) := mul_le_mul hM₂ hSum (by unfold P; positivity) (by positivity)
    _ = 168*N^21*ζ := by ring
    _ ≤ 168*N^21*N^(-(D+21)) := mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast N 21,mul_assoc,← Real.rpow_add hN₀]
      congr 2
      ring

/-- The native spectral grid for each diagonal regular start obeys the
directional BHY comparison within one eighth of the final allowance. -/
theorem eventually_gaussianFrom_native_isotropic_grid {δ κ D A : ℝ}
    (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hκ : 0 < κ) (hκ₁ : κ < 1) (hA : 1 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r η₀ s : ℝ) (q : Fin n → ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt u E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      let M := n^5
      let floor := (n : ℝ)^(4*δ-1)
      let H := 1-κ*r
      let E := fun a : Fin (M+1) => intervalGridPoint (E₀-(1-κ)*r) (E₀+(1-κ)*r) M a
      let η := fun k : Fin (M+1) => bulkMeshHeight floor H M k
      let R := fun k => (n : ℝ)^(2*δ)/(8*Real.sqrt ((n : ℝ)*η k))
      (gaussianFrom u s).real {y | ∃ a k,
        R k*(comparisonQuadraticForm u s (E a) (η k) q).im <
          ‖directionalResolvent y (E a) (η k) q-comparisonQuadraticForm u s (E a) (η k) q‖} ≤
        168*(n : ℝ)^(-D) := by
  let c := 1/A
  let b := min 1 (c/(A*(1+(4*A^2)^2)))
  let ρ := min (c/4) (b*c/4)
  let C := 4*(1+1/c)+200000*Real.sqrt (A+ρ+2)/c+2/c
  let A₁ := (2*(8*A/(b*c)+1))*C
  let H₁ := 1-κ
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hH₁ : 0 < H₁ := sub_pos.mpr hκ₁
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := by unfold b; exact lt_min zero_lt_one (by positivity)
  have hρ : 0 < ρ := by unfold ρ; exact lt_min (by positivity) (by positivity)
  have hC : 0 ≤ C := by unfold C; positivity
  have hA₁ : 0 ≤ A₁ := by unfold A₁; positivity
  obtain ⟨nChar,hChar⟩ := eventually_diagonalCharacteristic_regular_native hδ hκ hκ₁ hA
  have hTail : ∀ᶠ n : ℕ in atTop, Real.exp (-(Real.log n)^2) ≤ (n : ℝ)^(-(D+21)) := by
    simpa only [div_one] using eventually_exp_neg_logSq_div_le_nat_rpow one_pos (D+21)
  filter_upwards [eventually_ge_atTop nChar,eventually_ge_atTop (1 : ℕ),hTail,
    eventually_weakDiagonal_mesh_budgets hδ hδ₄ hH₁ hρ hA₀ hb hC,
    eventually_weakDiagonal_native_seed_budgets hH₁ hρ,
    eventually_isotropicGaussian_grid_rate hδ hc hA₁]
    with n hnChar hn hExp hBudgets hSeed hRates
  intro u E₀ r η₀ s q hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag M floor H E η R
  have hn₀ : 0 < n := Nat.succ_le_iff.mp hn
  let N := (n : ℝ)
  let L := Real.log n
  have hN : 1 ≤ N := Nat.one_le_cast.2 hn
  have hH : H ∈ Icc H₁ (1 : ℝ) := by
    constructor
    · unfold H H₁
      have h := mul_le_mul_of_nonneg_left hr₁ hκ.le
      linarith only [h]
    · unfold H
      exact sub_le_self _ (mul_nonneg hκ.le hr.le)
  have hH₀ := hH₁.trans_le hH.1
  obtain ⟨hFloor,hFloor₁,hL,_,_,hMesh,hBudget⟩ := hBudgets
  have hFloorH := hFloor₁.trans hH.1
  have hfloorInv : N⁻¹ ≤ floor := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hδ])
  obtain ⟨hs,hTime,hStab⟩ := hChar n hnChar hn₀ u E₀ r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag
  have hTime' : s ≤ H^2/2 := by
    have h := pow_le_pow_left₀ hH₁.le hH.1 2
    exact hTime.trans (by linarith only [h])
  let lo := E₀-(1-κ)*r
  let hi := E₀+(1-κ)*r
  have hLoHi : lo ≤ hi := by
    have h := mul_nonneg (sub_nonneg.mpr hκ₁.le) hr.le
    unfold lo hi
    linarith only [h]
  obtain ⟨hSeed₁,hSeed₂⟩ := hSeed H hH
  have hW := measureReal_gaussianFrom_weakDiagonal_on_grid hn₀ u hDiag hs hc hb hL
    hLoHi hFloor hFloorH hfloorInv hH.2 hTime'
    (fun e h he hh hHi => hStab e h ⟨he,hh,hh.le,hHi⟩) hSeed₁ hSeed₂ hMesh hBudget
  let J := Fin (M+1) × Fin (M+1)
  let e (j : J) := A₁*L^2/Real.sqrt (N*η j.2)
  let P := ((M : ℝ)+1)^2*N*4*Real.exp (-L^2)
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  have hM : 0 < M := pow_pos hn₀ _
  have hv (k : Fin (M+1)) : η k ∈ Icc floor H :=
    bulkMeshHeight_mem_Icc hFloorH hM (Nat.le_of_lt_succ k.isLt)
  have hv₀ (k : Fin (M+1)) : 0 < η k := hFloor.trans_le (hv k).1
  have hParam (j : J) :
      c ≤ (freeStieltjes u s (E j.1) (η j.2)).im ∧ e j ≤ 1 ∧
      Real.sqrt (256*L^2/c/(N*η j.2)) ≤ 1 ∧
      e j+200000*L^2*Real.sqrt (256*L^2/c/(N*η j.2)) ≤ R j.2 := by
    have he := intervalGridPoint_mem_Icc hLoHi hM j.1
    have hf := (hStab (E j.1) (η j.2) ⟨he,hv₀ j.2,(hv₀ j.2).le,(hv j.2).2⟩).1
    obtain ⟨_,hE₁,hK,hRate⟩ := hRates (η j.2) (hv j.2).1
    exact ⟨hf,hE₁,hK,hRate⟩
  have hWeak : μ.real {y | ∃ (j : J) (i : Fin n),
      e j*(inversePole (fun i => symmetricFill u i i) (subordinatePoint u s (E j.1) (η j.2)) i).im <
      ‖diagonalResolvent y i (E j.1) (η j.2)-
        inversePole (fun i => symmetricFill u i i) (subordinatePoint u s (E j.1) (η j.2)) i‖} ≤ P := by
    refine (measureReal_mono ?_).trans hW
    rintro y ⟨j,i,hij⟩
    refine ⟨j.1,j.2,Or.inr ⟨i,?_⟩⟩
    refine lt_of_eq_of_lt ?_ hij
    unfold e A₁ C ρ c b
    ring
  have hGrid := measureReal_gaussianFrom_relativeDirectional_on_grid hn₀ u hDiag q hs hc hL
    (fun j : J => E j.1) (fun j : J => η j.2) e (fun j : J => R j.2)
    (fun j => hv₀ j.2) hParam hWeak
  have hCard : (Fintype.card J : ℝ) = ((M : ℝ)+1)^2 := by
    simp only [J,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_two]
  rw [hCard] at hGrid
  have hEvt : {y | ∃ a k,
      R k*(comparisonQuadraticForm u s (E a) (η k) q).im <
        ‖directionalResolvent y (E a) (η k) q-comparisonQuadraticForm u s (E a) (η k) q‖} =
      {y | ∃ j : J, R j.2*(comparisonQuadraticForm u s (E j.1) (η j.2) q).im <
        ‖directionalResolvent y (E j.1) (η j.2) q-comparisonQuadraticForm u s (E j.1) (η j.2) q‖} := by
    ext y
    constructor
    · rintro ⟨a,k,h⟩
      exact ⟨(a,k),h⟩
    · rintro ⟨⟨a,k⟩,h⟩
      exact ⟨a,k,h⟩
  rw [hEvt]
  exact hGrid.trans (nativeIsotropic_grid_tail_le hn hExp)

end LevyProbe
