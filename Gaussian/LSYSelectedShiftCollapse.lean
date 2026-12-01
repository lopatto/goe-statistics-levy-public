module

public import Gaussian.TruncatedCauchySelectedPrimitiveShift
public import Gaussian.LSYSelectedShiftReference
public import Gaussian.LSYSelectedShiftCutoffPowers
public import Gaussian.LSYActualNativeInitialDisplacement
public import Gaussian.ShortRangeIndexSobolev

/-! The same actual initial pair gives a common fixed-energy shift on every microscopic label. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators NNReal

namespace LevyProbe

set_option maxHeartbeats 500000 in
/-- The selected near row, the two matched classical charts, and the
initial rigidity give one common physical primitive difference for every
microscopic label. This applies to a native or padded pair in its own
single dimension. The cutoff exponent may be any positive gain strictly
below the near truncation gain. -/
theorem exists_eventually_lsy_selectedShift_collapse
    {ρ : ℝ≥0} (hρ : 0 < ρ)
    {B₁ τ M ω₀ ω₁ ωℓ κ εcut ξ εobs : ℝ}
    (hB₁ : 0 ≤ B₁) (hτ : 0 < τ) (hM : 0 ≤ M)
    (hω₁ : 0 < ω₁) (hDrift : ω₁ < ωℓ) (hκ : 0 < κ) (hCut : κ < εcut)
    (hξ : 0 ≤ ξ) (hTail : ξ < κ) (hObs : ξ+εobs < ω₁)
    (hQuad : κ+2*ξ < ω₁) (hRefs : κ < ω₀-2*(ω₁+κ))
    (hWindow : 2*(ω₁+εcut) ≤ ω₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let time := Real.toNNReal (N^(ω₁-1))
      let cutoff := Real.toNNReal (N^ωℓ*(N*(ρ:ℝ))⁻¹)
      let r := N^(ω₁+κ)/N
      let outer := ⌊N^(ω₁+εcut)⌋₊
      ∀ (origin lo hi : Fin n), outer ≤ origin.val → origin.val+outer < n →
      ∀ {t₀ l L B₂ : ℝ} (ψ : ℝ → ℝ → ℝ),
      LSYMixedInterpolationChartData lo hi origin ψ t₀ l L B₁ B₂ (ρ:ℝ) →
      τ*N^(ω₀-1) ≤ t₀ →
      ∀ (x y a b : Fin n → ℝ), Monotone x → Monotone y → Monotone a → Monotone b →
      let near := shortRangeIndexBlock origin outer
      let p := truncatedCauchyLabelDensity time ρ cutoff
      let f := cutoffShiftPrimitive (fun u => scaledShiftCutoff r ((ρ:ℝ)*u))
        (truncatedCauchyLebesgueDensity time ρ cutoff)
      let ζ := ∑ j : Fin n, ((f (x j)-f (a j))-(f (y j)-f (b j)))
      (∀ j ∈ near, (j:ℝ) ∈ Ioo (lo:ℝ) (hi:ℝ) ∧ a j = ψ 1 j ∧ b j = ψ 0 j ∧
        |x j-a j| ≤ M*N^(ξ-1) ∧ |y j-b j| ≤ M*N^(ξ-1)) →
      ∀ i : Fin n, |(i:ℝ)-(origin:ℝ)| ≤ N^εobs →
      |(N*(ρ:ℝ))*(∑ j ∈ near, (N⁻¹*p (((i:ℝ)-(j:ℝ))/N))*(x j-y j))-ζ| ≤ C*N^(-c) := by
  obtain ⟨Ctail,Cheight,Cslope,hCtail,hCheight,hCslope,hCombine⟩ :=
    exists_abs_truncatedCauchySelectedShift_sub_primitives_le hρ
  obtain ⟨Crow,hCrow,hRow⟩ := exists_abs_truncatedCauchySelectedRow_sub_center_le hρ
  let W := 2*M+2*B₁/τ
  let Ref := (ρ:ℝ)*B₁*4^2/τ
  let D := (ρ:ℝ)*M+Ref
  let R := 2*Ref
  let μ := ω₀-2*(ω₁+κ)
  let c := min (ω₁-ξ-εobs) (min (κ-ξ) (min (ω₁-κ-2*ξ) (μ-κ)))
  let C := (ρ:ℝ)*Crow*W+2*(ρ:ℝ)*Ctail*W+(4*9*Cslope*D^2+9*Cheight*R)+1
  have hm : 0 < μ := hκ.trans hRefs
  have hc : 0 < c := lt_min (by linarith only [hObs])
    (lt_min (sub_pos.mpr hTail) (lt_min (by linarith only [hQuad]) (sub_pos.mpr hRefs)))
  have hW : 0 ≤ W := by unfold W; positivity
  have hRef : 0 ≤ Ref := by unfold Ref; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow (ρ:ℝ) (sub_pos.mpr hDrift),
    eventually_lsy_selectedShift_cutoff_powers (ξ:=ξ) (C:=D) hω₁ hκ hCut
      (by linarith only [hTail,hω₁])] with
    n hn hClockCut hGuard
  intro N time cutoff r outer origin lo hi hFitsLo hFitsHi t₀ l L B₂ ψ hChart hSource x y a b hx hy ha hb
    near p f ζ hMatch i hObsI
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hρ' : 0 < (ρ:ℝ) := hρ
  let size := N^(ω₁+κ)
  let inner := ⌊size⌋₊
  let guard := ⌊4*size⌋₊
  let sites := shortRangeIndexBlock origin guard
  let grid (j : Fin n) := ((j:ℝ)-(origin:ℝ))/N
  obtain ⟨hr,htr,hInner,hInnerLo,hInnerHi,hIG,hGuardLo,hGO,hGuardHi,hDsmall⟩ := hGuard
  have hTime : (time:ℝ) = N^(ω₁-1) := Real.coe_toNNReal _ (Real.rpow_nonneg hN.le _)
  have ht' : 0 < (time:ℝ) := by rw [hTime]; exact Real.rpow_pos_of_pos hN _
  have ht : 0 < time := NNReal.coe_pos.mp ht'
  have hTimeWidth : N*(time:ℝ) = N^ω₁ := by
    rw [hTime,Real.rpow_sub hN,Real.rpow_one]
    field_simp
  have hMeshTime : N⁻¹ ≤ (time:ℝ) := by
    have h := Real.one_le_rpow hN₁ hω₁.le
    rw [← hTimeWidth] at h
    rw [← one_div]
    exact (div_le_iff₀ hN).mpr (by simpa only [mul_comm] using h)
  have htc : time ≤ cutoff := by
    apply NNReal.coe_le_coe.mp
    rw [hTime]
    unfold cutoff
    rw [Real.coe_toNNReal _ (by positivity),← div_eq_mul_inv]
    apply (le_div_iff₀ (mul_pos hN hρ')).mpr
    have h := mul_le_mul_of_nonneg_right hClockCut (Real.rpow_nonneg hN.le ω₁)
    rw [← Real.rpow_add hN,sub_add_cancel] at h
    have hEq : N^(ω₁-1)*(N*(ρ:ℝ)) = (ρ:ℝ)*N^ω₁ := by rw [← hTime,← hTimeWidth]; ring
    rwa [hEq]
  have hIcc j : j ∈ sites ↔ Nat.dist origin.val j.val ≤ guard := by simp [sites,shortRangeIndexBlock]
  have hNear j : j ∈ near ↔ Nat.dist origin.val j.val ≤ outer := by simp [near,shortRangeIndexBlock]
  have hSiteNear : sites ⊆ near := fun j hj => (hNear j).mpr ((hIcc j).mp hj |>.trans hGO)
  have hGLo : guard ≤ origin.val := hGO.trans hFitsLo
  have hGHi : origin.val+guard < n := (Nat.add_le_add_left hGO _).trans_lt hFitsHi
  let jlo : Fin n := ⟨origin.val-guard,(Nat.sub_le ..).trans_lt origin.isLt⟩
  let jhi : Fin n := ⟨origin.val+guard,hGHi⟩
  have hjlo : jlo ∈ sites := (hIcc jlo).mpr (by dsimp only [jlo]; unfold Nat.dist; omega)
  have hjhi : jhi ∈ sites := (hIcc jhi).mpr (by dsimp only [jhi]; unfold Nat.dist; omega)
  have hCollar : Finset.Icc jlo jhi ⊆ sites := by
    intro j hj
    have hJ := Finset.mem_Icc.mp hj
    change origin.val-guard ≤ j.val ∧ j.val ≤ origin.val+guard at hJ
    apply (hIcc j).mpr
    unfold Nat.dist
    omega
  have hAbs (j : Fin n) : |(j:ℝ)-(origin:ℝ)| = (Nat.dist origin.val j.val:ℝ) := by
    simpa only [flatParticleGrid,zero_add,mul_one,one_mul,Nat.dist_comm] using
      abs_flatParticleGrid_sub (0:ℝ) 1 zero_le_one j origin
  have hGridAbs (j : Fin n) : |grid j| = N⁻¹*(Nat.dist origin.val j.val:ℝ) := by
    unfold grid
    rw [abs_div,abs_of_pos hN,hAbs,div_eq_mul_inv,mul_comm]
  have hKLo : 3*r ≤ (guard:ℝ)/N := by
    unfold r
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hGuardLo hN.le
  have hInnerScale : N⁻¹*(inner:ℝ) ≤ r := by
    unfold r
    rw [mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hInnerHi hN.le
  have hOuterScale : 2*r ≤ N⁻¹*(outer:ℝ) := by
    have hG : (guard:ℝ) ≤ (outer:ℝ) := by exact_mod_cast hGO
    exact (show 2*r ≤ 3*r by linarith only [hr]).trans <|
      hKLo.trans ((div_le_div_of_nonneg_right hG hN.le).trans_eq (by rw [div_eq_mul_inv,mul_comm]))
  have hCutSites (j : Fin n) (hj : j ∉ sites) : 2*r ≤ |grid j| := by
    have hFar : guard ≤ Nat.dist origin.val j.val := (lt_of_not_ge fun hh => hj ((hIcc j).mpr hh)).le
    have hFar' : (guard:ℝ) ≤ (Nat.dist origin.val j.val:ℝ) := by exact_mod_cast hFar
    rw [hGridAbs]
    exact (show 2*r ≤ 3*r by linarith only [hr]).trans <|
      hKLo.trans ((div_le_div_of_nonneg_right hFar' hN.le).trans_eq (by rw [div_eq_mul_inv,mul_comm]))
  have hSiteCard : (sites.card:ℝ) ≤ 9*N^(ω₁+κ) := by
    have hCard : sites.card = 2*guard+1 := card_shortRangeIndexBlock origin guard hGLo hGHi
    rw [hCard]
    push_cast
    have hSize : 1 ≤ size := Real.one_le_rpow hN₁ (add_nonneg hω₁.le hκ.le)
    linarith only [hGuardHi,hSize]
  have hCenter := (hMatch origin (center_mem_shortRangeIndexBlock origin outer)).1
  have hOne : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hZero : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hAmp (j : Fin n) (hj : j ∈ near) : |x j-y j| ≤ W*N^(ξ-1) := by
    obtain ⟨hJ,ha',hb',hXa,hYb⟩ := hMatch j hj
    have hRank : |(j:ℝ)-(origin:ℝ)| ≤ N^(ω₁+εcut) := by
      rw [hAbs]
      exact (show (Nat.dist origin.val j.val:ℝ) ≤ (outer:ℝ) by exact_mod_cast (hNear j).mp hj).trans
        (Nat.floor_le (Real.rpow_nonneg hN.le _))
    have hPair : |a j-b j| ≤ (2*B₁/τ)/N := by
      rw [ha',hb']
      exact abs_lsyMatchedChart_endpoints_sub_le_of_source_clock hChart hτ hB₁ hWindow hSource hCenter hJ hRank
    have hPair' : |a j-b j| ≤ (2*B₁/τ)*N^(ξ-1) := hPair.trans (by
      rw [Real.rpow_sub hN,Real.rpow_one,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hN₁ hξ)) hN.le)
    have hTri := (abs_sub_le (x j) (a j) (y j)).trans
      (add_le_add le_rfl (abs_sub_le (a j) (b j) (y j)))
    rw [abs_sub_comm (b j) (y j)] at hTri
    exact hTri.trans ((add_le_add hXa (add_le_add hPair' hYb)).trans_eq (by unfold W; ring))
  have hSiteRef (j : Fin n) (hj : j ∈ sites) :
      |(ρ:ℝ)*a j-grid j| ≤ Ref*N^(-1-μ) ∧ |(ρ:ℝ)*b j-grid j| ≤ Ref*N^(-1-μ) := by
    obtain ⟨hJ,hA,hB,_,_⟩ := hMatch j (hSiteNear hj)
    have hRank : |(j:ℝ)-(origin:ℝ)| ≤ 4*N^(ω₁+κ) := by
      rw [hAbs]
      exact (show (Nat.dist origin.val j.val:ℝ) ≤ (guard:ℝ) by exact_mod_cast (hIcc j).mp hj).trans hGuardHi
    rw [hA,hB]
    exact ⟨abs_unfolded_lsyChart_sub_rankGrid_le_source_power hChart hOne hρ' hB₁ hτ (by norm_num)
        hSource hCenter hJ hRank,
      abs_unfolded_lsyChart_sub_rankGrid_le_source_power hChart hZero hρ' hB₁ hτ (by norm_num)
        hSource hCenter hJ hRank⟩
  have hSiteDisp (j : Fin n) (hj : j ∈ sites) :
      |(ρ:ℝ)*x j-(ρ:ℝ)*a j| ≤ ((ρ:ℝ)*M)*N^(ξ-1) ∧
      |(ρ:ℝ)*y j-(ρ:ℝ)*b j| ≤ ((ρ:ℝ)*M)*N^(ξ-1) := by
    obtain ⟨_,_,_,hX,hY⟩ := hMatch j (hSiteNear hj)
    simp only [← mul_sub,abs_mul,abs_of_pos hρ',mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hX hρ'.le,mul_le_mul_of_nonneg_left hY hρ'.le⟩
  have hRefSmaller : N^(-1-μ) ≤ N^(ξ-1) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hm,hξ])
  have hClose (j : Fin n) (hj : j ∈ sites) :
      |(ρ:ℝ)*x j-grid j| ≤ D*N^(ξ-1) ∧ |(ρ:ℝ)*a j-grid j| ≤ D*N^(ξ-1) ∧
      |(ρ:ℝ)*y j-grid j| ≤ D*N^(ξ-1) ∧ |(ρ:ℝ)*b j-grid j| ≤ D*N^(ξ-1) := by
    obtain ⟨hA,hB⟩ := hSiteRef j hj
    obtain ⟨hX,hY⟩ := hSiteDisp j hj
    have hA' := hA.trans (mul_le_mul_of_nonneg_left hRefSmaller hRef)
    have hB' := hB.trans (mul_le_mul_of_nonneg_left hRefSmaller hRef)
    have hA'' : |(ρ:ℝ)*a j-grid j| ≤ D*N^(ξ-1) := hA'.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.rpow_nonneg hN.le _))
    have hB'' : |(ρ:ℝ)*b j-grid j| ≤ D*N^(ξ-1) := hB'.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.rpow_nonneg hN.le _))
    refine ⟨(abs_sub_le _ ((ρ:ℝ)*a j) _).trans ((add_le_add hX hA').trans_eq (by unfold D; ring)),
      hA'',(abs_sub_le _ ((ρ:ℝ)*b j) _).trans ((add_le_add hY hB').trans_eq (by unfold D; ring)),hB''⟩
  have hGridLo : grid jlo = -(guard:ℝ)/N := by
    change (((origin.val-guard:ℕ):ℝ)-(origin:ℝ))/N = _
    rw [Nat.cast_sub hGLo]
    ring
  have hGridHi : grid jhi = (guard:ℝ)/N := by
    change (((origin.val+guard:ℕ):ℝ)-(origin:ℝ))/N = _
    push_cast
    ring
  have hLeft {v : ℝ} (hv : |v-grid jlo| ≤ D*N^(ξ-1)) : v ≤ -(2*r) := by
    have h := (abs_le.mp (hv.trans hDsmall)).2
    rw [hGridLo,neg_div] at h
    change v- -((guard:ℝ)/N) ≤ r at h
    linarith only [h,hKLo]
  have hRight {v : ℝ} (hv : |v-grid jhi| ≤ D*N^(ξ-1)) : 2*r ≤ v := by
    have h := (abs_le.mp (hv.trans hDsmall)).1
    rw [hGridHi] at h
    linarith only [h,hKLo]
  have hlo' := hClose jlo hjlo
  have hhi' := hClose jhi hjhi
  have hPrim := hCombine time cutoff origin jlo jhi inner outer sites r x y a b W D R 9 ω₁ κ ξ μ
    ht htc (hTime.symm ▸ htr) hInner (hIG.trans hGO) hW hD hR (by norm_num) hTime hInnerLo
    hInnerScale hOuterScale hCollar hCutSites hx hy ha hb
    ⟨hLeft hlo'.1,hLeft hlo'.2.1,hLeft hlo'.2.2.1,hLeft hlo'.2.2.2⟩
    ⟨hRight hhi'.1,hRight hhi'.2.1,hRight hhi'.2.2.1,hRight hhi'.2.2.2⟩ hAmp hSiteCard
    (fun j hj => by
      have hs := hSiteDisp j hj
      have hc' := hClose j hj
      have hw : (ρ:ℝ)*M*N^(ξ-1) ≤ D*N^(ξ-1) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hRef) (Real.rpow_nonneg hN.le (ξ-1))
      exact ⟨hs.1.trans hw,hs.2.trans hw,hc'.2.1,hc'.2.2.2⟩)
    (fun j hj => by
      obtain ⟨hA,hB⟩ := hSiteRef j hj
      have h := abs_sub_le ((ρ:ℝ)*a j) (grid j) ((ρ:ℝ)*b j)
      rw [abs_sub_comm (grid j)] at h
      exact h.trans ((add_le_add hA hB).trans_eq (by unfold R; ring)))
  have hSync := abs_truncatedCauchySelectedRow_sub_center_power hCrow.le hW hTime hObsI
    (hRow time cutoff origin i near (fun j => x j-y j) (W*N^(ξ-1))
      ht htc hMeshTime (by positivity) hAmp)
  let sᵢ := ∑ j ∈ near, (N⁻¹*p (((i:ℝ)-(j:ℝ))/N))*(x j-y j)
  let s₀ := N⁻¹*(∑ j ∈ near, (x j-y j)*p (grid j))
  change |(N*(ρ:ℝ))*sᵢ-ζ| ≤ _
  refine (abs_sub_le ((N*(ρ:ℝ))*sᵢ) ((N*(ρ:ℝ))*s₀) ζ).trans ?_
  have hSyncScaled : |(N*(ρ:ℝ))*sᵢ-(N*(ρ:ℝ))*s₀| ≤ ((ρ:ℝ)*Crow*W)*N^(-(ω₁-ξ-εobs)) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ N*(ρ:ℝ))]
    refine (mul_le_mul_of_nonneg_left hSync (by positivity : 0 ≤ N*(ρ:ℝ))).trans_eq ?_
    calc
      _ = ((ρ:ℝ)*Crow*W)*(N^(1:ℝ)*N^(-1-(ω₁-ξ-εobs))) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hN]; congr 2; ring
  have h₁ : c ≤ ω₁-ξ-εobs := min_le_left _ _
  have h₂ : c ≤ κ-ξ := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : c ≤ ω₁-κ-2*ξ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ : c ≤ μ-κ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hP₁ := Real.rpow_le_rpow_of_exponent_le hN₁ (show -(ω₁-ξ-εobs) ≤ -c by linarith only [h₁])
  have hP₂ := Real.rpow_le_rpow_of_exponent_le hN₁ (show ξ-κ ≤ -c by linarith only [h₂])
  have hP₃ := Real.rpow_le_rpow_of_exponent_le hN₁ (show κ+2*ξ-ω₁ ≤ -c by linarith only [h₃])
  have hP₄ := Real.rpow_le_rpow_of_exponent_le hN₁ (show κ-μ ≤ -c by linarith only [h₄])
  refine (add_le_add hSyncScaled hPrim).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hP₁ (by positivity))
    (add_le_add (mul_le_mul_of_nonneg_left hP₂ (by positivity))
      (add_le_add (mul_le_mul_of_nonneg_left hP₃ (by positivity))
        (mul_le_mul_of_nonneg_left hP₄ (by positivity))))).trans ?_
  unfold C
  linarith only [Real.rpow_nonneg hN.le (-c)]

end LevyProbe
