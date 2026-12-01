module

public import Gaussian.IsotropicSpectralVariation
import Gaussian.CharacteristicVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Extend the exact relative Gaussian estimate from the spectral net. -/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

/-- `gijt1`: the original relative factor at a spectral point follows from
its stronger factor at a mesh point within `3 N⁻⁵`. -/
theorem eventually_isotropicRelative_mesh_extension {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (u y : UpperEntries n) (s E η E' η' : ℝ) (q : Fin n → ℝ),
      0 ≤ s → s ≤ 1 → (n:ℝ)^(-1:ℝ) ≤ η → η ≤ 1 → (n:ℝ)^(4*δ-1) ≤ η' →
      ‖((E:ℂ)+(η:ℂ)*Complex.I)-((E':ℂ)+(η':ℂ)*Complex.I)‖ ≤ 3*(n:ℝ)^(-5:ℝ) →
      ‖directionalResolvent y E' η' q - comparisonQuadraticForm u s E' η' q‖ ≤
        (n:ℝ)^(2*δ)/(8*Real.sqrt ((n:ℝ)*η'))*(comparisonQuadraticForm u s E' η' q).im →
      ‖directionalResolvent y E η q - comparisonQuadraticForm u s E η q‖ ≤
        (n:ℝ)^(2*δ)/Real.sqrt ((n:ℝ)*η)*(comparisonQuadraticForm u s E η q).im := by
  have hPow {a : ℝ} (ha : 0 < a) : Tendsto (fun n : ℕ => (n:ℝ)^(-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (hPow (by norm_num : (0:ℝ)<2)).eventually_lt_const (show 0 < (1/24:ℝ) by norm_num),
    (hPow (by norm_num : (0:ℝ)<3/2)).eventually_lt_const (show 0 < (1/80:ℝ) by norm_num)]
    with n hn h₂ h₃
  intro u y s E η E' η' q hs hs₁ hη hη₁ hη' hNear hGrid
  let N := (n:ℝ)
  let Z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
  let Z' : ℂ := (E':ℂ)+(η':ℂ)*Complex.I
  let W := subordinatePoint u s E η
  let W' := subordinatePoint u s E' η'
  let P := N^(2*δ)
  let a := Real.sqrt (N*η)
  let a' := Real.sqrt (N*η')
  let b := P/a
  let e := P/(8*a')
  have hn₀ : 0 < n := by omega
  have hN : 0 < N := Nat.cast_pos.mpr hn₀
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hFloor : 0 < N^(-1:ℝ) := Real.rpow_pos_of_pos hN _
  have hη'₁ : N^(-1:ℝ) ≤ η' := (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)).trans hη'
  have hηpos := hFloor.trans_le hη
  have hη'pos := hFloor.trans_le hη'₁
  have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos hN hηpos)
  have ha' : 0 < a' := Real.sqrt_pos.mpr (mul_pos hN hη'pos)
  have hP : 0 < P := Real.rpow_pos_of_pos hN _
  have hP₁ : 1 ≤ P := Real.one_le_rpow hN₁ (by positivity)
  have he : 0 ≤ e := by unfold e; positivity
  have hRatioZ : ‖Z-Z'‖/η' ≤ 3*N^(-4:ℝ) := by
    calc
      _ ≤ (3*N^(-5:ℝ))/(N^(-1:ℝ)) :=
        (div_le_div_of_nonneg_right hNear hη'pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hFloor hη'₁)
      _ = _ := by rw [mul_div_assoc,← Real.rpow_sub hN]; norm_num
  have hFourTwo : N^(-4:ℝ) ≤ N^(-2:ℝ) := Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
  have hNearZ : ‖Z-Z'‖ ≤ η'/2 := by
    have ht := hRatioZ.trans (mul_le_mul_of_nonneg_left hFourTwo (by norm_num : (0:ℝ) ≤ 3))
    have hh : ‖Z-Z'‖ / η' ≤ 1/2 := by linarith only [ht,h₂]
    exact (div_le_iff₀ hη'pos).mp hh |>.trans_eq (by ring)
  have hProd : N^(-2:ℝ) ≤ η*η' := by
    rw [show (-2:ℝ) = -1+(-1) by norm_num,Real.rpow_add hN]
    exact mul_le_mul hη hη'₁ hFloor.le hηpos.le
  have hFree := norm_freeStieltjes_sub_spectral_le hn₀ u hs E E' η η' hηpos hη'pos
  have hFree' : ‖freeStieltjes u s E η-freeStieltjes u s E' η'‖ ≤ 3*N^(-3:ℝ) := by
    refine hFree.trans <| (div_le_div_of_nonneg_right hNear (mul_pos hηpos hη'pos).le).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN _) hProd).trans_eq ?_
    rw [mul_div_assoc,← Real.rpow_sub hN]
    norm_num
  have hWle : ‖W-W'‖ ≤ 6*N^(-3:ℝ) := by
    have hEq : W-W' = (Z-Z')+(s:ℂ)*(freeStieltjes u s E η-freeStieltjes u s E' η') := by
      dsimp [W,W',Z,Z',subordinatePoint]; ring
    rw [hEq]
    have hMul := (norm_add_le (Z-Z') ((s:ℂ)*(freeStieltjes u s E η-freeStieltjes u s E' η')))
    rw [norm_mul,Complex.norm_of_nonneg hs] at hMul
    have he' := mul_le_mul hs₁ hFree' (norm_nonneg _) zero_le_one
    have hFiveThree := Real.rpow_le_rpow_of_exponent_le hN₁ (show (-5:ℝ) ≤ -3 by norm_num)
    linarith only [hMul,he',hNear,mul_le_mul_of_nonneg_left hFiveThree (by norm_num : (0:ℝ) ≤ 3)]
  have hWbase (x v : ℝ) (hv : 0 < v) : v ≤ (subordinatePoint u s x v).im := by
    rw [subordinatePoint_im]
    linarith only [mul_nonneg hs (freeStieltjes_isSubordination hn₀ u hs hv (E := x)).1.le]
  have hW' : 0 < W'.im := hη'pos.trans_le (hWbase E' η' hη'pos)
  have hRatioW : ‖W-W'‖/W'.im ≤ 6*N^(-2:ℝ) := by
    refine (div_le_div_of_nonneg_right hWle hW'.le).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) hFloor (hη'₁.trans (hWbase E' η' hη'pos))).trans_eq ?_
    rw [mul_div_assoc,← Real.rpow_sub hN]
    norm_num
  have hNearW : ‖W-W'‖ ≤ W'.im/4 := by
    have hh : ‖W-W'‖ / W'.im ≤ 1/4 := by linarith only [hRatioW,h₂]
    exact (div_le_iff₀ hW').mp hh |>.trans_eq (by ring)
  have haNear : a ≤ 2*a' := by
    have him : η-η' ≤ ‖Z-Z'‖ := by
      have h := Complex.im_le_norm (Z-Z')
      simpa [Z,Z',Complex.sub_im,Complex.mul_im] using h
    have hηle : η ≤ 4*η' := by linarith only [him,hNearZ,hη'pos]
    have hsq : a^2 ≤ (2*a')^2 := by
      have h := mul_le_mul_of_nonneg_left hηle hN.le
      dsimp [a,a']
      rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      linarith only [h]
    exact (sq_le_sq₀ ha.le (by positivity)).mp hsq
  have heB : e ≤ b/4 := by
    unfold e b
    rw [div_div]
    exact div_le_div_of_nonneg_left hP.le (by positivity) (by linarith only [haNear])
  have he₁ : e ≤ 1/8 := by
    have hbase : P^2 ≤ a'^2 := by
      dsimp [P,a']
      rw [← Real.rpow_two,← Real.rpow_mul hN.le,Real.sq_sqrt (by positivity),
        show 2*δ*2 = 1+(4*δ-1) by ring,Real.rpow_add hN,Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hη' hN.le
    have hh := (sq_le_sq₀ hP.le ha'.le).mp hbase
    change P/(8*a') ≤ 1/8
    apply (div_le_iff₀ (by positivity : 0 < 8*a')).2
    linarith only [hh]
  have hb : N^(-(1/2):ℝ) ≤ b := by
    have haN : a ≤ N^(1/2:ℝ) := by
      change Real.sqrt (N*η) ≤ _
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_left hη₁ hN.le])
    calc
      _ = (N^(1/2:ℝ))⁻¹ := Real.rpow_neg hN.le _
      _ ≤ a⁻¹ := inv_anti₀ ha haN
      _ ≤ b := by unfold b; rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (inv_nonneg.mpr ha.le) hP₁
  have hSmall : 40*N^(-2:ℝ) ≤ b/2 := by
    have hp : 80*N^(-(3/2):ℝ) ≤ 1 := by linarith only [h₃]
    have h := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hN.le (-(1/2)))
    rw [mul_assoc,← Real.rpow_add hN,show -(3/2:ℝ)+ -(1/2:ℝ) = -2 by norm_num,one_mul] at h
    linarith only [h,hb]
  have hQ : 0 ≤ (comparisonQuadraticForm u s E η q).im := by
    rw [comparisonQuadraticForm_eq_weightedPoleSum]
    exact weightedPoleSum_im_nonneg _ _ (directionalSpectralWeight_nonneg _ _) (hηpos.le.trans (hWbase E η hηpos))
  refine (norm_directionalResolvent_sub_comparisonQuadraticForm_of_nearby_mesh u y s E η E' η' q
    hη'pos he hW' hNearZ hNearW hGrid).trans ?_
  apply mul_le_mul_of_nonneg_right _ hQ
  have hRz : 2*‖Z-Z'‖/η' ≤ 6*N^(-2:ℝ) := by
    rw [mul_div_assoc]
    linarith only [hRatioZ,hFourTwo]
  have hRw : 2*‖W-W'‖/W'.im ≤ 12*N^(-2:ℝ) := by rw [mul_div_assoc]; linarith only [hRatioW]
  have hZT := mul_le_mul hRz (show 1+e ≤ 9/8 by linarith only [he₁]) (by linarith only [he]) (by positivity)
  have hNZ : 0 ≤ N^(-2:ℝ) := Real.rpow_nonneg hN.le _
  change 2*(e+(2*‖Z-Z'‖/η')*(1+e)+2*‖W-W'‖/W'.im) ≤ b
  nlinarith only [heB,hZT,hRw,hSmall,hNZ]

end LevyProbe
