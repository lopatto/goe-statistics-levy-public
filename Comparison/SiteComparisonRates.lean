module

public import Comparison.Exponents
public import EntryLaw.LabelCount
public import EntryLaw.GaussianTime

/-! Summing the one-site comparison bounds at the manuscript cutoffs. -/

@[expose] public section
noncomputable section

open Filter Set
open scoped BigOperators

namespace LevyProbe

/-- There are at most `N^2` independent upper entries. -/
theorem card_upperIndex_le_square (n : ℕ) : Fintype.card (UpperIndex n) ≤ n^2 := by
  simpa [pow_two] using Fintype.card_le_of_injective
    (fun k : UpperIndex n => (k.1 : Fin n × Fin n)) Subtype.val_injective

/-- The upper-triangular sites with nonzero covariance discrepancy consist
of the diagonal and a subset of the actual symmetric large labels. -/
theorem card_comparison_exceptional_sites_le {n : ℕ} (label : UpperIndex n → Bool) :
    (Finset.univ.filter fun k : UpperIndex n => label k = true ∨ k.1.1 = k.1.2).card ≤
      symmetricLabelCount label + n := by
  classical
  let A := Finset.univ.filter fun k : UpperIndex n => label k = true
  let D := Finset.univ.filter fun k : UpperIndex n => k.1.1 = k.1.2
  have hUnion : (Finset.univ.filter fun k : UpperIndex n => label k = true ∨ k.1.1 = k.1.2) = A ∪ D := by
    ext k
    simp [A, D]
  have hLarge : A.card ≤ symmetricLabelCount label := by
    unfold symmetricLabelCount
    refine Finset.card_le_card_of_injOn Subtype.val (s := A) (fun k hk => ?_) Subtype.val_injective.injOn
    have hk' : label k = true := by simpa [A] using hk
    simpa [min_eq_left k.2, max_eq_right k.2] using hk'
  have hDiag : D.card ≤ n := by
    have hh : D.card ≤ (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_le_card_of_injOn (fun k : UpperIndex n => k.1.1) (s := D)
        (fun k _ => Finset.mem_univ k.1.1) ?_
      intro i hi j hj heq
      have hi' : i.1.1 = i.1.2 := by simpa [D] using hi
      have hj' : j.1.1 = j.1.2 := by simpa [D] using hj
      exact Subtype.ext (Prod.ext heq (hi'.symm.trans (heq.trans hj')))
    simpa using hh
  rw [hUnion]
  exact (Finset.card_union_le A D).trans (Nat.add_le_add hLarge hDiag)

/-- Averages of the covariance indicator are bounded by the label-power
budget used in the derivative estimate. -/
theorem sum_comparison_exceptional_indicators_le {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε)
    (p : Cutoffs α) {n : ℕ} (hn : 0 < n) (label : UpperIndex n → Bool)
    (hcount : (symmetricLabelCount label : ℝ) ≤ (n : ℝ)^(1+α*p.ρ+ε)) :
    (∑ k : UpperIndex n, if label k = true ∨ k.1.1 = k.1.2 then (1 : ℝ) else 0) ≤
      2*(n : ℝ)^(1+α*p.ρ+ε) := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (((Finset.univ.filter fun k : UpperIndex n => label k = true ∨
      k.1.1 = k.1.2).card) : ℝ) ≤ (symmetricLabelCount label : ℝ)+n := by
    exact_mod_cast card_comparison_exceptional_sites_le label
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hx : 1 ≤ 1+α*p.ρ+ε := by nlinarith only [hε, mul_nonneg hα.le p.ρ_pos.le]
  have hN : (n : ℝ) ≤ (n : ℝ)^(1+α*p.ρ+ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁ hx
  linarith only [hcard, hcount, hN]

/-- `terms4estimate`, `terms2estimate`: the three nonexceptional rates and the
large-label rate are summably smaller than `N^(-ω)`. -/
theorem comparison_summed_site_powers_le {α : ℝ} (hα : α ∈ Ioo 0 2) (p : Cutoffs α)
    {n : ℕ} (hn : 0 < n) {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (htUpper : t ≤ C * (n : ℝ)^((α-2)*p.ν)) :
    let N := (n : ℝ)
    let ε := comparisonEpsilon p
    let ω := comparisonRate p
    N^(8*ε)*(N^(p.ν*(α-4)+1)+t^2) +
      N^(8*ε+p.ρ*(α-2))*t + N^(5*ε+α*p.ρ)*t ≤
      (1+C^2+2*C)*N^(-ω) := by
  intro N ε ω
  let a := (2-α)*p.ν
  let r₁ := (4-α)*p.ν-1
  let r₂ := a-α*p.ρ
  have hn₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hNp : 0 < N := zero_lt_one.trans_le hn₁
  obtain ⟨_, _, hε, _, _, hmargin, _, _, hr₂a⟩ := comparisonExponents_bounds hα.1 hα.2 p
  change ω+16*ε ≤ min r₁ (min r₂ (2*a))-4*ε at hmargin
  change r₂ < a at hr₂a
  have hm₁ : ω+16*ε ≤ r₁ := by
    have hx : min r₁ (min r₂ (2*a)) ≤ r₁ := min_le_left ..
    linarith
  have hm₂ : ω+16*ε ≤ r₂ := by
    have hx : min r₁ (min r₂ (2*a)) ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hm₃ : ω+16*ε ≤ 2*a := by
    have hx : min r₁ (min r₂ (2*a)) ≤ 2*a := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hNeg : (α-2)*p.ν = -a := by dsimp only [a]; ring
  have ht' : t ≤ C * N^(-a) := by simpa only [N, hNeg] using htUpper
  have hρneg : p.ρ*(α-2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p.ρ_pos.le (sub_nonpos.mpr hα.2.le)
  have hA : N^(8*ε)*N^(p.ν*(α-4)+1) ≤ N^(-ω) := by
    rw [← Real.rpow_add hNp]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by dsimp only [r₁] at hm₁; linarith)
  have hG : N^(8*ε)*t^2 ≤ C^2*N^(-ω) := by
    calc
      _ ≤ N^(8*ε)*(C*N^(-a))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' _) (by positivity)
      _ = C^2*N^(8*ε-2*a) := by
        rw [mul_pow, pow_two (N^(-a)), ← Real.rpow_add hNp, mul_left_comm, ← Real.rpow_add hNp]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)) (sq_nonneg _)
  have hMiddle : N^(8*ε+p.ρ*(α-2))*t ≤ C*N^(-ω) := by
    calc
      _ ≤ N^(8*ε+p.ρ*(α-2))*(C*N^(-a)) := mul_le_mul_of_nonneg_left ht' (by positivity)
      _ = C*N^(8*ε+p.ρ*(α-2)-a) := by
        rw [mul_left_comm, ← Real.rpow_add hNp]
        congr 2
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)) hC
  have hLarge : N^(5*ε+α*p.ρ)*t ≤ C*N^(-ω) := by
    calc
      _ ≤ N^(5*ε+α*p.ρ)*(C*N^(-a)) := mul_le_mul_of_nonneg_left ht' (by positivity)
      _ = C*N^(5*ε-r₂) := by
        rw [mul_left_comm, ← Real.rpow_add hNp]
        congr 2
        dsimp only [r₂]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)) hC
  rw [mul_add]
  linarith only [hA, hG, hMiddle, hLarge]

/-- An absolute one-site bound splits into uniform and exceptional-site terms
when summed over the independent upper entries. -/
theorem abs_sum_upperIndex_of_site_bounds {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε)
    (p : Cutoffs α) {n : ℕ} (hn : 0 < n) (label : UpperIndex n → Bool)
    (hcount : (symmetricLabelCount label : ℝ) ≤ (n : ℝ)^(1+α*p.ρ+ε))
    (f : UpperIndex n → ℝ) {ordinary exceptional : ℝ} (hOrd : 0 ≤ ordinary) (hExc : 0 ≤ exceptional)
    (hsite : ∀ k, |f k| ≤ ordinary + exceptional * (if label k = true ∨ k.1.1 = k.1.2 then 1 else 0)) :
    |∑ k, f k| ≤ (n : ℝ)^2*ordinary + 2*(n : ℝ)^(1+α*p.ρ+ε)*exceptional := by
  classical
  let ind (k : UpperIndex n) : ℝ := if label k = true ∨ k.1.1 = k.1.2 then 1 else 0
  have hcard : (Fintype.card (UpperIndex n) : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast card_upperIndex_le_square n
  calc
    _ ≤ ∑ k, |f k| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ k, (ordinary + exceptional * ind k) := Finset.sum_le_sum fun k _ => hsite k
    _ = (Fintype.card (UpperIndex n) : ℝ)*ordinary + exceptional*(∑ k, ind k) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ _ := by
      rw [mul_comm (2*(n : ℝ)^(1+α*p.ρ+ε))]
      exact add_le_add (mul_le_mul_of_nonneg_right hcard hOrd)
        (mul_le_mul_of_nonneg_left (sum_comparison_exceptional_indicators_le hα hε p hn label hcount) hExc)

/-- `terms4estimate`, `terms2estimate`: collecting the summable fourth and
second remainders and the variance discrepancy at exceptional sites. -/
theorem abs_sum_siteComparison_le {α : ℝ} (hα : α ∈ Ioo 0 2) (p : Cutoffs α)
    {n : ℕ} (hn : 0 < n) {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (htUpper : t ≤ C * (n : ℝ)^((α-2)*p.ν)) (label : UpperIndex n → Bool)
    (hcount : (symmetricLabelCount label : ℝ) ≤ (n : ℝ)^(1+α*p.ρ+comparisonEpsilon p))
    (f : UpperIndex n → ℝ) {K L T : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hsite : ∀ k,
      let N := (n : ℝ)
      let ε := comparisonEpsilon p
      let ordinary := N^(8*ε)*(N^(p.ν*(α-4)-1)+(t/N)^2+(t/N)*N^(p.ρ*(α-2)-1))
      let exceptional := N^(4*ε)*(t/N)
      |f k| ≤ K*(ordinary*L + exceptional*L*(if label k = true ∨ k.1.1 = k.1.2 then 1 else 0) + T)) :
    |∑ k, f k| ≤ K*(2*(1+C^2+2*C)*(n : ℝ)^(-comparisonRate p)*L + (n : ℝ)^2*T) := by
  let N := (n : ℝ)
  let ε := comparisonEpsilon p
  let ω := comparisonRate p
  let ordinary := N^(8*ε)*(N^(p.ν*(α-4)-1)+(t/N)^2+(t/N)*N^(p.ρ*(α-2)-1))
  let exceptional := N^(4*ε)*(t/N)
  have hNp : 0 < N := Nat.cast_pos.mpr hn
  have hNne := hNp.ne'
  have hε : 0 ≤ ε := (comparisonExponents_bounds hα.1 hα.2 p).2.2.1.le
  have hOrd : 0 ≤ K*(ordinary*L+T) := by unfold ordinary; positivity
  have hExc : 0 ≤ K*(exceptional*L) := by unfold exceptional; positivity
  have hsite' (k : UpperIndex n) : |f k| ≤ K*(ordinary*L+T) + K*(exceptional*L)*
      (if label k = true ∨ k.1.1 = k.1.2 then (1:ℝ) else 0) := by
    have hh := hsite k
    change |f k| ≤ K * (ordinary*L + exceptional*L * (if label k = true ∨ k.1.1 = k.1.2 then 1 else 0) + T) at hh
    exact hh.trans_eq (by ring)
  have hsum := abs_sum_upperIndex_of_site_bounds hα.1 hε p hn label hcount f hOrd hExc hsite'
  have hA : N^2*N^(p.ν*(α-4)-1) = N^(p.ν*(α-4)+1) := calc
    _ = N^(2:ℝ)*N^(p.ν*(α-4)-1) := by
      have hh : N^(2:ℝ) = N^(2:ℕ) := by simpa only [Nat.cast_ofNat] using Real.rpow_natCast N 2
      rw [hh]
    _ = N^((2:ℝ)+(p.ν*(α-4)-1)) := (Real.rpow_add hNp _ _).symm
    _ = _ := congrArg (fun x : ℝ => N^x) (by ring)
  have hG : N^2*(t/N)^2 = t^2 := by field_simp
  have hMiddle₀ : N^2*(t/N) = t*N := by field_simp
  have hMiddle : N^2*((t/N)*N^(p.ρ*(α-2)-1)) = t*N^(p.ρ*(α-2)) := calc
    _ = t*(N*N^(p.ρ*(α-2)-1)) := by rw [← mul_assoc, hMiddle₀, mul_assoc]
    _ = t*(N^(1:ℝ)*N^(p.ρ*(α-2)-1)) := by rw [Real.rpow_one]
    _ = t*N^(1+(p.ρ*(α-2)-1)) := congrArg (fun x => t*x) (Real.rpow_add hNp _ _).symm
    _ = _ := congrArg (fun x : ℝ => t*N^x) (by ring)
  have hOrdEq : N^2*ordinary = N^(8*ε)*(N^(p.ν*(α-4)+1)+t^2) + N^(8*ε+p.ρ*(α-2))*t := calc
    _ = N^(8*ε)*(N^2*N^(p.ν*(α-4)-1)+N^2*(t/N)^2+N^2*((t/N)*N^(p.ρ*(α-2)-1))) := by
      unfold ordinary
      ring
    _ = _ := by
      rw [hA, hG, hMiddle, mul_add, mul_comm t, ← mul_assoc, ← Real.rpow_add hNp]
  have hExcEq : N^(1+α*p.ρ+ε)*exceptional = N^(5*ε+α*p.ρ)*t := calc
    _ = (N*N^(α*p.ρ+ε))*(N^(4*ε)*(t/N)) := by
      unfold exceptional
      rw [show 1+α*p.ρ+ε = 1+(α*p.ρ+ε) by ring, Real.rpow_add hNp, Real.rpow_one]
    _ = (N^(α*p.ρ+ε)*N^(4*ε))*t := by field_simp
    _ = N^(α*p.ρ+ε+4*ε)*t := congrArg (fun x => x*t) (Real.rpow_add hNp _ _).symm
    _ = _ := congrArg (fun x : ℝ => N^x*t) (by ring)
  have hpowers := comparison_summed_site_powers_le hα p hn ht hC htUpper
  change N^(8*ε)*(N^(p.ν*(α-4)+1)+t^2) + N^(8*ε+p.ρ*(α-2))*t + N^(5*ε+α*p.ρ)*t ≤
    (1+C^2+2*C)*N^(-ω) at hpowers
  have hbulk : 0 ≤ N^2*ordinary := by positivity
  have hweight : N^2*ordinary + 2*(N^(1+α*p.ρ+ε)*exceptional) ≤ 2*(1+C^2+2*C)*N^(-ω) := by
    rw [hOrdEq] at hbulk
    rw [hOrdEq, hExcEq]
    linarith only [hpowers, hbulk]
  change |∑ k, f k| ≤ K*(2*(1+C^2+2*C)*N^(-ω)*L+N^2*T)
  calc
    _ ≤ N^2*(K*(ordinary*L+T)) + 2*N^(1+α*p.ρ+ε)*(K*(exceptional*L)) := hsum
    _ = K*((N^2*ordinary + 2*(N^(1+α*p.ρ+ε)*exceptional))*L + N^2*T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right hweight hL) _) hK

end LevyProbe
