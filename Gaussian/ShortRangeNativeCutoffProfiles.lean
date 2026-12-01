module

public import Gaussian.ShortRangeActualCutoffWindowProfiles
public import Gaussian.ShortRangeDuhamelNativeWindow
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Original power windows for the actual masked finite kernel. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter Set
open scoped Matrix

namespace LevyProbe

/-- Under the original broader rigidity and classical spacings, one
common finite-speed event for the large and auxiliary masks gives the
actual kernel's peak and far profiles on the required comparison
clocks. The constants are independent of the sampled path. -/
theorem exists_eventually_shortRange_native_cutoff_profiles
    {κ : Type*} [Finite κ] [Nonempty κ] (exponent : κ → ℝ)
    {ωLarge η floor cap rigidConstant : ℝ} (hη : 0 < η) (hLarge₁ : ωLarge ≤ 1)
    (hFloor : 0 < floor) (hCap : 0 < cap) (hRigidC : 0 ≤ rigidConstant)
    (hExponents : ∀ k, 0 < exponent k ∧ η ≤ exponent k ∧ exponent k+3*η < ωLarge) :
    ∃ peakConstant > 0, ∃ tail > 0, ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let G := N^η
      let large := ⌊N^ωLarge⌋₊
      let largeSpeed := ⌊N^(ωLarge+η)⌋₊
      let small (k : κ) := ⌊N^(exponent k+η)⌋₊
      let shortSpeed (k : κ) := ⌊N^(exponent k+2*η)⌋₊
      let window (k : κ) := Icc (N^(exponent k-1)/2) (2*N^(exponent k-1))
      let meshLo := (N*cap)⁻¹
      let meshHi := (N*floor)⁻¹
      let rigidity := rigidConstant*N^(η-1)
      ∀ {a b : ℝ} (x : ShortRangeParticlePath n a b)
        (_hx : x ∈ shortRangeDistinctParticlePaths n a b)
        (z reference : ℝ → Fin n → ℝ) (_hZ : ∀ u : Icc a b, z u.val = x u)
        (_hCont : ∀ i, ContinuousOn (fun u => z u i) (Icc a b))
        (_hOrder : ∀ u ∈ Icc a b, StrictMono (z u))
        (left right : Fin n) (center focus inner nash core outerLeft outerRight : ℕ),
        focus+2*largeSpeed ≤ inner → inner+2*largeSpeed ≤ nash → nash ≤ core → outerRight < n →
        outerLeft+large ≤ left.val → right.val+large ≤ outerRight →
        (∀ k : Fin n, Nat.dist k.val center ≤ nash → k ∈ Icc left right) →
        (∀ u ∈ Icc a b, ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |z u i-reference u i| ≤ rigidity) →
        (∀ u ∈ Icc a b, ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
          meshLo*(Nat.dist i.val j.val:ℝ) ≤ |reference u i-reference u j| ∧
            |reference u i-reference u j| ≤ meshHi*(Nat.dist i.val j.val:ℝ)) →
        let U := shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val large N⁻¹ x)
        let V (k : κ) := shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val (small k) N⁻¹ x)
        ShortRangeDirectedTailOn a b large center core largeSpeed (N^(-(4:ℝ))) U →
        (∀ k, ShortRangeDirectedTailOn a b (small k) center core (shortSpeed k) (N^(-(2:ℝ))) (V k)) →
        (∀ s t : ℝ, (s,t) ∈ shortRangeTimeTriangle a b → s < t → t-s ≤ 1 → N*(t-s) ≤ (large:ℝ) →
          ∀ i j : Fin n, Nat.dist i.val center ≤ focus ∨ Nat.dist j.val center ≤ focus →
            U s t i j ≤ peakConstant*G^2/(N*(t-s))) ∧
        (∀ k s t, (s,t) ∈ shortRangeTimeTriangle a b → t-s ∈ window k →
          ∀ i j : Fin n, Nat.dist i.val center ≤ focus ∨ Nat.dist j.val center ≤ focus →
            G^3*(N*(t-s)) < (Nat.dist i.val j.val:ℝ) →
            U s t i j ≤ tail*(N*(t-s))/(Nat.dist i.val j.val:ℝ)^2) := by
  obtain ⟨steps,hSteps⟩ := exists_shortRangeDuhamel_powerSteps (half_pos hη) 2
  let peakConstant := 33+80*(floor⁻¹+2*rigidConstant)^2
  let tail := 2*(1+2*Real.exp 1+Real.exp 1*(4*cap^2*(4*((steps+1:ℕ):ℝ))^2))
  refine ⟨peakConstant,by unfold peakConstant; positivity,tail,by unfold tail; positivity,?_⟩
  have hClock := eventually_all.mpr (fun k =>
    eventually_shortRangeDuhamel_native_window (hExponents k).1 hη (hExponents k).2.2
      hLarge₁ (hExponents k).2.1 (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) ≤ 2)
      (inv_pos.mpr hCap) hRigidC (sq_nonneg cap) steps)
  have hωLarge : 0 < ωLarge := by
    obtain ⟨k⟩ := (inferInstance : Nonempty κ)
    have hh := hExponents k
    linarith only [hh.1,hh.2.2,hη]
  have hLargeEventually : ∀ᶠ n : ℕ in atTop, 0 < ⌊(n:ℝ)^ωLarge⌋₊ := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    apply Nat.floor_pos.mpr
    exact Real.one_le_rpow (by exact_mod_cast hn) hωLarge.le
  filter_upwards [eventually_ge_atTop (3:ℕ),hClock,hLargeEventually] with n hn hWindows hL
  intro N G large largeSpeed small shortSpeed window meshLo meshHi rigidity a b x hx z reference hZ hCont hOrder
    left right center focus inner nash core outerLeft outerRight hFocus hInner hNash hOuter hLeft hRight hLabels
    hRigid hSpacing U V hTail hSmallTail
  have hN : (3:ℝ) ≤ N := by unfold N; exact_mod_cast hn
  have hN₁ : 1 ≤ N := (by norm_num : (1:ℝ) ≤ 3).trans hN
  have hN₀ := zero_lt_one.trans_le hN₁
  have hG : 1 ≤ G := Real.one_le_rpow hN₁ hη.le
  have hMeshLo : 0 < meshLo := inv_pos.mpr (mul_pos hN₀ hCap)
  have hMeshHi : 0 < meshHi := inv_pos.mpr (mul_pos hN₀ hFloor)
  have hMeshN : meshHi ≤ floor⁻¹/N := by unfold meshHi; rw [mul_inv,div_eq_mul_inv,mul_comm]
  have hMeshLower : cap⁻¹/N ≤ meshLo := by unfold meshLo; rw [mul_inv,div_eq_mul_inv,mul_comm]
  have hRigidityN : rigidity ≤ rigidConstant*G/N := by
    unfold rigidity G
    rw [Real.rpow_sub hN₀,Real.rpow_one,mul_div_assoc]
  have hRate : N⁻¹/meshLo^2 ≤ cap^2*N := by unfold meshLo; apply le_of_eq; field_simp [hN₀.ne',hCap.ne']
  have hLeak : 8*N^(-(4:ℝ)) ≤ (N⁻¹)^2 := by
    have hPow : N^(4:ℝ) = N^4 := by
      rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    rw [Real.rpow_neg hN₀.le,hPow,← div_eq_mul_inv]
    apply (div_le_iff₀ (pow_pos hN₀ 4)).mpr
    have hSq : 8 ≤ N^2 := by
      have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hN 2
      norm_num at q
      linarith only [q]
    refine hSq.trans_eq ?_
    field_simp [hN₀.ne']
  let corridor (k : κ) := ⌈4*N^(exponent k+2*η)⌉₊
  have hGuards (k : κ) (elapsed : ℝ) (he : elapsed ∈ window k) :=
    (hWindows k).2.2.2.2 elapsed meshLo rigidity (by simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using he.1)
      he.2 hMeshLower le_rfl hRate
  have hMask (k : κ) : 0 < small k ∧ small k ≤ large ∧ small k ≤ corridor k ∧
      2*shortSpeed k ≤ corridor k ∧ 4*rigidity ≤ meshLo*(small k:ℝ) := by
    have hk := hWindows k
    have hPos := Real.rpow_nonneg hN₀.le (exponent k-1)
    have he : N^(exponent k-1) ∈ window k := ⟨by linarith only [hPos],by linarith only [hPos]⟩
    have h := hGuards k _ he
    exact ⟨hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1,h.2.2.2.2.2.2.1⟩
  have hWindow (k : κ) (elapsed : ℝ) (he : elapsed ∈ window k) :
      1 ≤ N*elapsed ∧ N*elapsed ≤ (small k:ℝ) ∧
        (4*((steps+1:ℕ):ℝ)*((corridor k+1:ℕ):ℝ)) ≤ (N^(3*η))*(N*elapsed) ∧
        (16*N⁻¹/(meshLo^2*(small k:ℝ)))*elapsed ≤ N^(-(η/2)) := by
    obtain ⟨_,_,hTime,_,hSmall,_,_,hMass,hMargin,_⟩ := hGuards k elapsed he
    exact ⟨hTime,hSmall,hMargin,hMass⟩
  have hBounds := shortRange_actual_cutoff_profiles_on_windows x hx z reference hZ hCont hOrder left right large
    center focus inner nash core largeSpeed outerLeft outerRight hL hFocus hInner hNash hOuter hLeft hRight
    (fun k hk => hLabels k (hk.trans (by omega))) hLabels hMeshLo hMeshHi (by positivity)
    (inv_nonneg.mpr hFloor.le) hRigidC hG (Real.rpow_nonneg hN₀.le _) (sq_nonneg cap)
    (half_pos hη) hMeshN hRigidityN hLeak hRate hRigid hSpacing steps hSteps small shortSpeed corridor
    (fun _ => N^(3*η)) window hMask hWindow hTail hSmallTail
  refine ⟨hBounds.1,?_⟩
  intro k s t hst ht i j hF hd
  refine hBounds.2 k s t hst ht i j hF ?_
  have hPow : G^3 = N^(3*η) := by
    unfold G
    rw [← Real.rpow_mul_natCast hN₀.le η 3,show η*((3:ℕ):ℝ)=3*η by norm_num; ring]
  rwa [hPow] at hd

end LevyProbe
