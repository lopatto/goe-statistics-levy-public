module

public import Gaussian.ShortRangeComparisonHomogeneousRanks
public import Gaussian.ShortRangeComparisonNativeGood
public import Gaussian.ShortRangeComparisonActualPathData
public import Gaussian.ShortRangeHomogeneousRankTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true three-part comparison table for the differentiated shortened flow. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1050000

open Filter Set
open scoped NNReal Matrix

namespace LevyProbe

/-- One actual kernel supplies the near comparison entries, the
intermediate inverse-square row mass, and the arbitrary-power
exterior row mass for every causal restart. The near truncation
exponent is independent of the entry estimate's gain. -/
theorem exists_eventually_shortRangeComparison_homogeneous_rows
    {ω₁ ωℓ ωA ε₂ εb εcut εB η ρ floor cap rigidWide rigidFlat Dfar : ℝ}
    (hω₁ : 0 < ω₁) (hℓ : ω₁+3*η < ωℓ) (hA : ωℓ+2*η < ωA) (hA₁ : ωA < 1)
    (hε₂ : 0 < ε₂) (hε₂₀ : ω₁-ε₂ ≥ 9*ω₁/10) (hη : 0 < η) (hη₀ : η ≤ 9*ω₁/10)
    (hB : 0 < εB) (hεb : 0 ≤ εb) (hCut : εb < εcut) (hCutℓ : ω₁+εcut < ωℓ)
    (hSrc : ω₁+εcut ≤ ωA-εB) (hThreshold : 3*η < εcut)
    (hFloor : 0 < floor) (hCap : 0 < cap) (hRigidWide : 0 ≤ rigidWide) :
    ∃ Kmid > 0, ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let ell := ⌊N^ωℓ⌋₊
      let centerCore := ⌊N^ωA⌋₊
      let observed := ⌊N^(ω₁+εb)⌋₊
      let near := ⌊N^(ω₁+εcut)⌋₊
      let sourceWidth := ⌊N^(ωA-εB)⌋₊
      let speed := ⌊N^(ωℓ+η)⌋₊
      let t₁ := N^(ω₁-1)
      let t₂ := N^(-ε₂)*t₁
      ∀ {T : ℝ≥0} (_hT : 2*t₁ ≤ (T:ℝ)) (X : DysonWindowPath n T) (r force reference : ℝ → Fin n → ℝ)
        (left right center : Fin n) (_hCenter : center.val = (n-1)/2) (outerLeft outerRight : ℕ),
      left.val ≤ center.val-centerCore → center.val+centerCore ≤ right.val →
      outerLeft+ell ≤ left.val → right.val+ell ≤ outerRight → outerRight < n →
      ShortRangeComparisonNativeGood X r force reference left right center outerLeft outerRight
        ω₁ ωℓ ωA ε₂ η ρ floor cap rigidWide rigidFlat →
      let U := shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val ell N⁻¹ X)
      let nearBlock := shortRangeIndexBlock center near
      let core := shortRangeIndexBlock center centerCore
      ShortRangeDirectedTailOn 0 T ell center.val centerCore speed (N^(-(Dfar+1))) U →
      ∀ (target : Matrix (Fin n) (Fin n) ℝ) (entry : ℝ),
      (∀ a : Fin n, Nat.dist a.val center.val ≤ sourceWidth → ∀ i : Fin n, Nat.dist i.val a.val ≤ ell/10 →
        ∀ t ∈ Icc (t₁-t₂) (t₁+t₂), |U 0 t i a-target i a| ≤ entry) →
      nearBlock ⊆ core ∧ nearBlock.card ≤ 3*near ∧
      ∀ i : Fin n, Nat.dist i.val center.val ≤ observed → ∀ t ∈ Icc (t₁-t₂) (t₁+t₂),
        (∀ a ∈ nearBlock, |U 0 t i a-target i a| ≤ entry) ∧
        ((∑ j ∈ core\nearBlock, |U 0 t i j|) ≤ Kmid*N^(-εcut)) ∧
        ∀ u ∈ Icc (0:ℝ) t, (∑ j ∈ Finset.univ\core, |U u t i j|) ≤ N^(-Dfar) := by
  let v := shortRangeComparisonClockExponent ω₁ ε₂
  have hℓ₀ : 0 < ωℓ := by linarith only [hω₁,hℓ,hη]
  have hℓ₁ : ωℓ < 1 := (show ωℓ < ωA by linarith only [hA,hη]).trans hA₁
  have hClockBand (j : Fin 3) : v j ∈ Icc (9*ω₁/10) ω₁ := by
    fin_cases j
    · change 9*ω₁/10 ∈ Icc (9*ω₁/10) ω₁
      exact ⟨le_rfl,by linarith only [hω₁]⟩
    · change ω₁ ∈ Icc (9*ω₁/10) ω₁
      exact ⟨by linarith only [hω₁],le_rfl⟩
    · change ω₁-ε₂ ∈ Icc (9*ω₁/10) ω₁
      exact ⟨hε₂₀,sub_le_self _ hε₂.le⟩
  have hExponents (j : Fin 3) : 0 < v j ∧ η ≤ v j ∧ v j+3*η < ωℓ := by
    refine ⟨(show 0 < 9*ω₁/10 by positivity).trans_le (hClockBand j).1,hη₀.trans (hClockBand j).1,?_⟩
    have h := (hClockBand j).2
    linarith only [h,hℓ]
  obtain ⟨peak,hPeak,tail,hTail,hProfiles⟩ := exists_eventually_shortRange_native_cutoff_profiles
    v hη hℓ₁.le hFloor hCap hRigidWide hExponents
  refine ⟨32*tail,by positivity,?_⟩
  have hObs := eventually_shortRangeComparison_homogeneous_ranks hω₁ hεb hCut hCutℓ hSrc hThreshold
  have hRank := eventually_shortRangeComparison_native_rank_windows hℓ₀ hη hB hA hA₁
  have hClock := eventually_shortRangeDuhamel_native_window (δ := η) (timeLo := 1/2) (timeHi := 2)
    (meshLo := 1) (rigidC := 0) (rateC := 1) hω₁ hη hℓ hℓ₁.le
    (by linarith only [hη₀,hω₁]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
  filter_upwards [eventually_ge_atTop (2:ℕ),hObs,hRank,hClock,hProfiles,
    eventually_shortRangeConstant_le_nat_rpow 2 hε₂] with n hn hObs hRank hClock hProfiles hSize
  intro N ell centerCore observed near sourceWidth speed t₁ t₂ T hT X r force reference left right center
    hCenter outerLeft outerRight hL hR hOL hOR hOut hGood U nearBlock core hStrong target entry hEntry
  obtain ⟨hON,hNS,hNear,hRad,hRoom,hRadiusLo,hSeparation,hCard⟩ := hObs
  obtain ⟨_,_,hNash,_,hGrid,hCoreRoom,hCenterRoom⟩ := hRank
  obtain ⟨hCenterL,hCenterR,_⟩ := hCenterRoom center hCenter
  let radius := ⌊N^(ω₁+εcut)/4⌋₊
  let focus := sourceWidth+ell/5
  let inner := focus+2*speed
  let nash := inner+2*speed
  let growth := N^η
  change observed ≤ near at hON
  change near ≤ sourceWidth at hNS
  change observed+near ≤ ell/10 at hNear
  change observed+radius ≤ near at hRoom
  change nash ≤ centerCore at hNash
  change sourceWidth+ell/8 ≤ centerCore at hGrid
  change centerCore+ell ≤ center.val at hCenterL
  change center.val+(centerCore+ell) < n at hCenterR
  have hNC : near ≤ centerCore := hNS.trans ((Nat.le_add_right _ _).trans hGrid)
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast (one_le_two.trans hn)
  have hN := zero_lt_one.trans_le hN₁
  have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos hN _
  have ht₂ : t₂ ≤ t₁/2 := by
    have hSize' : (2:ℝ) ≤ N^ε₂ := hSize
    have q := (inv_le_inv₀ (Real.rpow_pos_of_pos hN _) (by norm_num : (0:ℝ) < 2)).mpr hSize'
    unfold t₂
    rw [Real.rpow_neg hN.le]
    simpa only [div_eq_mul_inv,mul_comm t₁] using mul_le_mul_of_nonneg_right q ht₁.le
  let pos (u : ℝ) := extendDysonWindowPath (NNReal.coe_nonneg T) X u
  have hEval (u : Icc (0:ℝ) (T:ℝ)) : pos u.val = X u := extendDysonWindowPath_of_mem _ X u.property
  have hMaskBand (i : Fin n) (hi : Nat.dist i.val center.val ≤ nash) : i ∈ Icc left right := by
    have hi := hi.trans hNash
    change left.val ≤ i.val ∧ i.val ≤ right.val
    unfold Nat.dist at hi
    omega
  have hLarge : ShortRangeDirectedTailOn 0 (T:ℝ) ell center.val centerCore speed (N^(-(4:ℝ))) U :=
    fun s t hst hLen i j hij => (hGood.largeTail s t hst hLen i j hij).trans
      (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num))
  have hKernels := hProfiles X hGood.distinct pos reference hEval
    (fun i => ((continuous_apply i).comp (continuous_extendDysonWindowPath _ X)).continuousOn)
    (fun t ht => by rw [hEval ⟨t,ht⟩]; exact hGood.order ⟨t,ht⟩)
    left right center.val focus inner nash centerCore outerLeft outerRight le_rfl le_rfl hNash hOut hOL hOR hMaskBand
    (fun t ht i hi => by rw [hEval ⟨t,ht⟩]; exact hGood.wideRigid ⟨t,ht⟩ i hi)
    (fun t ht => hGood.spacing ⟨t,ht⟩) hLarge hGood.smallTail
  have hKernel : ShortRangeKernelOn (fun u => shortRangeIndexRate left.val right.val ell N⁻¹ (pos u)) 0 T U :=
    shortRangeParticleKernel_spec left.val right.val ell N⁻¹ hGood.distinct pos hEval
  have hPos {s t : ℝ} (hs : s ∈ Icc (0:ℝ) (T:ℝ)) (ht : t ∈ Icc s (T:ℝ)) (i j : Fin n) : 0 ≤ U s t i j :=
    hKernel.nonneg (fun u _ => shortRangeIndexRate_comm left.val right.val ell N⁻¹ (pos u))
      (fun u _ => shortRangeIndexRate_nonneg left.val right.val ell (inv_nonneg.mpr hN.le) (pos u)) hs ht i j
  have hClockCount (t : ℝ) (ht : t ∈ Icc (t₁/2) (2*t₁)) : N*t ≤ (ell:ℝ) := by
    have hInv := inv_le_one_of_one_le₀ hN₁
    have hMin : (1/2)*N^(ω₁-1) ≤ t := by
      change (1/2)*t₁ ≤ t
      linarith only [ht.1]
    have h := hClock.2.2.2.2 t 1 0 hMin ht.2 (by simpa only [one_div] using hInv) (by simp)
      (by simpa only [one_pow,div_one,one_mul] using hInv.trans hN₁)
    exact h.2.2.2.2.2.1
  have hSum : N*t₁ = N^ω₁ := by
    unfold t₁
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN,show (1:ℝ)+(ω₁-1)=ω₁ by ring]
  have hNearL : near ≤ center.val := hNC.trans ((Nat.le_add_right _ _).trans hCenterL)
  have hCenterC : center.val+centerCore < n :=
    (Nat.add_le_add_left (Nat.le_add_right centerCore ell) center.val).trans_lt hCenterR
  have hNearR : center.val+near < n := (Nat.add_le_add_left hNC center.val).trans_lt hCenterC
  have hCard₀ : nearBlock.card ≤ 3*near := hCard center hNearL hNearR
  refine ⟨?_,hCard₀,?_⟩
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.trans hNC⟩
  intro i hi t ht
  have hObsFocus : observed ≤ focus := (hON.trans hNS).trans (Nat.le_add_right _ _)
  have hFocus : Nat.dist i.val center.val ≤ focus := hi.trans hObsFocus
  have htWindow : t ∈ Icc (t₁/2) (2*t₁) :=
    ⟨by linarith only [ht.1,ht₂],by linarith only [ht.2,ht₂,ht₁]⟩
  have ht₀ : 0 ≤ t := (half_pos ht₁).le.trans htWindow.1
  have hCount := hClockCount t htWindow
  have hCausal : (0,t) ∈ shortRangeTimeTriangle 0 (T:ℝ) := ⟨le_rfl,ht₀,htWindow.2.trans hT⟩
  have hNext : t-0 ∈ Icc (N^(v 1-1)/2) (2*N^(v 1-1)) := by
    change t-0 ∈ Icc (t₁/2) (2*t₁)
    rw [sub_zero]
    exact htWindow
  have hnBlock (j : Fin n) (hj : j ∈ nearBlock) : Nat.dist j.val center.val ≤ near := by
    rw [Nat.dist_comm]
    exact (Finset.mem_filter.mp hj).2
  constructor
  · intro j hj
    exact hEntry j ((hnBlock j hj).trans hNS) i ((Nat.dist.triangle_inequality i.val center.val j.val).trans
      ((add_le_add hi (by rw [Nat.dist_comm]; exact hnBlock j hj)).trans hNear)) t ht
  · constructor
    · let S := core\nearBlock
      have ho (j : Fin n) (hj : j ∈ S) : near < Nat.dist center.val j.val := by
        exact lt_of_not_ge (fun hj' => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩))
      have hTailEntry (j : Fin n) (hj : j ∈ S) : |U 0 t i j| ≤ (tail*(N*t))*((Nat.dist i.val j.val:ℝ)^2)⁻¹ := by
        have hDist := Nat.dist.triangle_inequality center.val i.val j.val
        have hi' : Nat.dist center.val i.val ≤ observed := by rw [Nat.dist_comm]; exact hi
        have hFar : radius < Nat.dist i.val j.val := by have h := ho j hj; omega
        have hFar' : growth^3*(N*(t-0)) < (Nat.dist i.val j.val:ℝ) := by
          rw [sub_zero]
          refine ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htWindow.2 hN.le)
            (by positivity : 0 ≤ growth^3)).trans hSeparation).trans_lt ?_
          exact_mod_cast hFar
        have hStep := hKernels.2 1 0 t hCausal hNext i j (Or.inl hFocus) hFar'
        rw [abs_of_nonneg (hPos ⟨le_rfl,ht₀.trans (htWindow.2.trans hT)⟩ ⟨ht₀,htWindow.2.trans hT⟩ i j)]
        simpa only [sub_zero,div_eq_mul_inv] using hStep
      have hMid := sum_abs_shortRangeKernel_le_of_rank_tail (center := center) (i := i)
        (radius := radius) (observed := observed) (outer := near) hRad (by rw [Nat.dist_comm]; exact hi)
        hRoom S ho (U 0 t) (by positivity : 0 ≤ tail*(N*t)) hTailEntry
      refine hMid.trans ?_
      have hp : 0 < N^(ω₁+εcut)/8 := by positivity
      calc
        _ ≤ (2*(tail*(N*t)))/(N^(ω₁+εcut)/8) := div_le_div_of_nonneg_left (by positivity) hp hRadiusLo
        _ ≤ (2*(tail*(N*(2*t₁))))/(N^(ω₁+εcut)/8) :=
          div_le_div_of_nonneg_right (by gcongr; exact htWindow.2) hp.le
        _ = 32*tail*(N^ω₁/N^(ω₁+εcut)) := by
          rw [show N*(2*t₁)=2*(N*t₁) by ring,hSum,div_div_eq_mul_div]
          simp only [div_eq_mul_inv]
          ring
        _ = _ := by rw [← Real.rpow_sub hN,show ω₁-(ω₁+εcut) = -εcut by ring]
    · intro u hu
      have hSpeed : observed+2*speed ≤ centerCore :=
        (Nat.add_le_add_right hObsFocus (2*speed)).trans ((Nat.le_add_right _ _).trans hNash)
      have hU : u ∈ Icc (0:ℝ) (T:ℝ) := ⟨hu.1,hu.2.trans (htWindow.2.trans hT)⟩
      have hT' : t ∈ Icc u (T:ℝ) := ⟨hu.2,htWindow.2.trans hT⟩
      have hLength : N*(t-u) ≤ (ell:ℝ) :=
        (mul_le_mul_of_nonneg_left (sub_le_self _ hu.1) hN.le).trans hCount
      have hOne (j : Fin n) (hj : j ∈ Finset.univ\core) : |U u t i j| ≤ N^(-(Dfar+1)) := by
        have hOut : centerCore < Nat.dist j.val center.val := by
          refine lt_of_not_ge (fun hj' => (Finset.mem_sdiff.mp hj).2 ?_)
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _,by rw [Nat.dist_comm]; exact hj'⟩
        have hDist := Nat.dist.triangle_inequality j.val i.val center.val
        rw [abs_of_nonneg (hPos hU hT' i j)]
        exact hStrong u t ⟨hU.1,hT'.1,hT'.2⟩ hLength i j
          (Or.inr (Or.inl ⟨hi.trans (by omega),by omega⟩))
      calc
        _ ≤ ∑ _j ∈ Finset.univ\core, N^(-(Dfar+1)) := Finset.sum_le_sum hOne
        _ ≤ N*N^(-(Dfar+1)) := by
          rw [Finset.sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          change ((Finset.univ\core).card:ℝ) ≤ (n:ℝ)
          exact_mod_cast (show (Finset.univ\core).card ≤ n by simpa using Finset.card_le_univ (Finset.univ\core))
        _ = _ := by
          nth_rw 1 [← Real.rpow_one N]
          rw [← Real.rpow_add hN,show (1:ℝ)+(-(Dfar+1)) = -Dfar by ring]

end LevyProbe
