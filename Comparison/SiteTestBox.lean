module

public import Comparison.DerivativeMass
public import Comparison.SiteGeometry
import Comparison.ResolventHeight

/-! Bounds for the comparison coefficients at and away from the good event. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- Positive heights above the manuscript floor bound every projected
entry in the larger test box, even after an arbitrary one-site update. -/
theorem abs_projectedSiteCoordinates_le_height_floor {n m : ℕ} (hn : 0 < n)
    (x : UpperEntries n) (k : UpperIndex n) (E η : Fin m → ℝ)
    (proj : Fin m → Bool) (i j : Fin m → Fin n) (s : ℝ)
    (hη : ∀ a, (n : ℝ)^(-2 : ℝ) < η a) :
    ∀ a, |projectedSiteCoordinates x k E η proj i j s a| ≤ (n : ℝ)^2 := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  intro a
  have hp : 0 < (n : ℝ)^(-2 : ℝ) := Real.rpow_pos_of_pos hn₀ _
  have hi : (η a)⁻¹ ≤ (n : ℝ)^2 := by
    calc
      _ ≤ ((n : ℝ)^(-2 : ℝ))⁻¹ := (inv_le_inv₀ (hp.trans (hη a)) hp).2 (hη a).le
      _ = _ := by rw [Real.rpow_neg hn₀.le, inv_inv, Real.rpow_two]
  have hnorm := (norm_resolventEntry_le_inv_height (addAtSite x k s) (i a) (j a)
    (E a) (hp.trans (hη a))).trans hi
  unfold projectedSiteCoordinates
  split
  · exact (Complex.abs_im_le_norm _).trans hnorm
  · exact (Complex.abs_re_le_norm _).trans hnorm

/-- A pointwise coordinate test bound controls the corresponding one-site
ordinary derivative throughout the large comparison box. -/
theorem norm_iteratedDeriv_siteTest_le_largeBox {n m q d : ℕ} (hn : 0 < n)
    (x : UpperEntries n) (k : UpperIndex n) (E η : Fin m → ℝ)
    (proj : Fin m → Bool) (i j : Fin m → Fin n) (s C₀ : ℝ)
    (hη : ∀ a, (n : ℝ)^(-2 : ℝ) < η a) (hqd : q ≤ d)
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ d F)
    (hbox : ∀ l ≤ d, ∀ j : Fin l → Fin m, ∀ y : Fin m → ℝ,
      (∀ a, |y a| ≤ 2*(n : ℝ)^2) → |coordinateDerivative F j y| ≤ (n : ℝ)^C₀) :
    ‖iteratedDeriv q (F ∘ projectedSiteCoordinates x k E η proj i j) s‖ ≤
      ((q.factorial : ℝ) * (max 1 (m : ℝ))^q * (2 * (q.factorial : ℝ))^q) *
        (n : ℝ)^(C₀ + 4*q) := by
  let N := (n : ℝ)
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hpη (a : Fin m) : 0 < η a := (Real.rpow_pos_of_pos hN₀ _).trans (hη a)
  let y := projectedSiteCoordinates x k E η proj i j s
  have hy (a : Fin m) : |y a| ≤ 2*N^2 := by
    have h := abs_projectedSiteCoordinates_le_height_floor hn x k E η proj i j s hη a
    nlinarith only [h, sq_nonneg N]
  have hG (a : Fin m) (u v : Fin n) : ‖resolventEntry (addAtSite x k s) u v (E a) (η a)‖ ≤ N^2 := by
    refine (norm_resolventEntry_le_inv_height _ u v (E a) (hpη a)).trans ?_
    calc
      _ ≤ (N^(-2 : ℝ))⁻¹ := (inv_le_inv₀ (hpη a) (Real.rpow_pos_of_pos hN₀ _)).2 (hη a).le
      _ = _ := by rw [Real.rpow_neg hN₀.le, inv_inv, Real.rpow_two]
  have htest (l : ℕ) (hl : l ≤ q) :
      ‖iteratedFDeriv ℝ l F y‖ ≤ (max 1 (m : ℝ))^q*N^C₀ := by
    calc
      _ ≤ (m : ℝ)^l*N^C₀ := norm_iteratedFDeriv_le_coordinateDerivative F y
        (Real.rpow_nonneg hN₀.le _) (fun a => hbox l (hl.trans hqd) a y hy)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (Nat.cast_nonneg m) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) hl))
        (Real.rpow_nonneg hN₀.le _)
  have hN₂ : 1 ≤ N^2 := one_le_pow₀ hN
  refine (norm_iteratedDeriv_siteTest_le x k E η proj i j
    (fun a => (hpη a).ne') q s hN₂ hG (hF.of_le (by exact_mod_cast hqd)) htest).trans_eq ?_
  change (q.factorial : ℝ) * ((max 1 (m : ℝ))^q*N^C₀) *
    (2 * (q.factorial : ℝ) * (N^2)^2)^q = _
  rw [mul_pow, ← pow_mul, ← pow_mul, ← Real.rpow_natCast N (2*(2*q))]
  rw [Real.rpow_add hN₀]
  have hcast : ((2*(2*q) : ℕ) : ℝ) = 4*(q : ℝ) := by push_cast; ring
  rw [hcast]
  ring

/-- At a positive power-size cap, the site derivative is controlled by
the test mass at any nearby coordinate vector in the same box. -/
theorem norm_iteratedDeriv_siteTest_le_nearBox (m q θ : ℕ) :
    ∃ C > (0 : ℝ), ∀ {n d : ℕ} (x : UpperEntries n) (k : UpperIndex n)
      (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
      (s N ε ρ C₀ : ℝ), 1 ≤ N → 0 ≤ ε → 2*ε < ρ →
      (∀ a, η a ≠ 0) → θ+1+q ≤ d → C₀*ε+3 < (θ : ℝ)*(ρ-2*ε) →
      ∀ {F : (Fin m → ℝ) → ℝ}, ContDiff ℝ d F →
      (∀ l ≤ d, ∀ j : Fin l → Fin m, ∀ y : Fin m → ℝ,
        (∀ a, |y a| ≤ 2*N^ε) → |coordinateDerivative F j y| ≤ N^(C₀*ε)) →
      (∀ a u v, ‖resolventEntry (addAtSite x k s) u v (E a) (η a)‖ ≤ 2*N^ε) →
      ∀ y₀ : Fin m → ℝ, (∀ a, |y₀ a| ≤ 2*N^ε) →
      ‖projectedSiteCoordinates x k E η proj i j s - y₀‖ ≤ 16*N^(2*ε-ρ) →
      ‖iteratedDeriv q (F ∘ projectedSiteCoordinates x k E η proj i j) s‖ ≤
        C * N^(2*ε*q) * (testDerivativeSum F (q+θ) y₀ + N^(-3 : ℝ)) := by
  let A := (16 : ℝ)^θ * (∑ j ∈ Finset.range (θ+1), (m : ℝ)^j)
  let R := (m : ℝ)^(θ+1)*(16 : ℝ)^(θ+1)/(θ.factorial : ℝ)
  let M := (max 1 (m : ℝ))^q
  let C₁ := (q.factorial : ℝ)*M*(8*(q.factorial : ℝ))^q
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hM : 0 < M := pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁*(1+A+R), mul_pos hC₁ (by linarith only [hA, hR]), ?_⟩
  intro n d x k E η proj i j s N ε ρ C₀ hN hε₀ hε hη horder hdecay F hF hbox hG y₀ hy₀ hyNear
  let y := projectedSiteCoordinates x k E η proj i j s
  have hy (a : Fin m) : |y a| ≤ 2*N^ε := by
    change |projectedSiteCoordinates x k E η proj i j s a| ≤ _
    unfold projectedSiteCoordinates
    split
    · exact (Complex.abs_im_le_norm _).trans (hG a (i a) (j a))
    · exact (Complex.abs_re_le_norm _).trans (hG a (i a) (j a))
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hB : 1 ≤ 2*N^ε := by
    have h := Real.one_le_rpow hN hε₀
    linarith
  let T := testDerivativeSum F (q+θ) y₀
  let S := N^(-3 : ℝ)
  have hT : 0 ≤ T := testDerivativeSum_nonneg ..
  have hS : 0 ≤ S := Real.rpow_nonneg hN₀.le _
  have htest (l : ℕ) (hl : l ≤ q) :
      ‖iteratedFDeriv ℝ l F y‖ ≤ M*(A*T+R*S) := by
    simpa [A, R, M, T, S, max_eq_right (show (1 : ℝ) ≤ 16 by norm_num)] using
      (norm_iteratedFDeriv_near_le_testDerivativeSum hN hε (by norm_num : (0 : ℝ) ≤ 16)
        hl horder hdecay hF y y₀ hy hy₀ hyNear hbox)
  have hqd : q ≤ d := by omega
  refine (norm_iteratedDeriv_siteTest_le x k E η proj i j hη q s hB hG
    (hF.of_le (by exact_mod_cast hqd)) htest).trans ?_
  have hL : A*T+R*S ≤ (1+A+R)*(T+S) := by
    calc
      _ ≤ (1+A+R)*T+(1+A+R)*S := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith only [hR]) hT)
        (mul_le_mul_of_nonneg_right (by linarith only [hA]) hS)
      _ = _ := by ring
  have hpow : (2*(q.factorial : ℝ)*(2*N^ε)^2)^q =
      (8*(q.factorial : ℝ))^q * N^(2*ε*q) := by
    have hbase : 2*(q.factorial : ℝ)*(2*N^ε)^2 =
        (8*(q.factorial : ℝ))*(N^ε)^2 := by ring
    rw [hbase, mul_pow, ← pow_mul, ← Real.rpow_natCast (N^ε), ← Real.rpow_mul hN₀.le]
    push_cast
    ring_nf
  calc
    _ = (C₁ * N^(2*ε*q))*(A*T+R*S) := by rw [hpow]; dsimp [C₁]; ring
    _ ≤ (C₁ * N^(2*ε*q))*((1+A+R)*(T+S)) :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hC₁.le (Real.rpow_nonneg hN₀.le _))
    _ = _ := by ring

end LevyProbe
