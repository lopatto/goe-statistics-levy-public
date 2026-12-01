module

public import Gaussian.ShortRangeNativeOmissionScales
public import Gaussian.ShortRangeNativeOmissionWindows
public import Gaussian.ShortRangeNativeExteriorWindows
public import Gaussian.ShortRangeNativeRigidityBudget

/-! The two actual force estimates use the same closed physical reference window. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- The omitted-force constant uses the physical smoothing height, the
original starting variance, and the explicit rank and trace budgets. -/
def ShortRangeNativeOmissionBudget
    (n : ℕ) (κ c P b Cgap C A G t₀ ωref ξ ωℓ ωA omission : ℝ) : Prop :=
  let N := (n:ℝ)
  let Gf := min κ (c*κ/(48*Cgap))*G
  let Cforce := 9*C^2+6*C+1+(P*C/b)+2*(P/(b*Real.pi))*(1+C/c)/c
  ∃ ω : ℝ, ωref ≤ ω ∧ N^ω/N = t₀ ∧ N^ωref/N ≤ Gf^2 ∧ 0 < Gf ∧
    0 ≤ Cforce ∧ 0 ≤ A ∧
    omission = Cforce*(A*N^ξ)*(N^ωA/N^ω+(N^ωℓ)⁻¹+(Real.sqrt (N*Gf))⁻¹)

/-- At the original variable variance time, the source wide frame supplies
both the sharp integrated omission budget and the logarithmic and global
force budgets. The source mask and the reference interval use their exact
rounded widths. All analytic bounds apply to the original full path. -/
theorem eventually_shortRange_native_closedWindowForces_exactOmission
    {δ τ ω₀ ωref ξ ε ω₁ ωℓ ωA ωW σ κ c D V P b Cgap C A q : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (href₀ : 0 ≤ ωref) (href : ωref < ω₀)
    (hξ : 0 ≤ ξ) (hξε : ξ < ε) (hξℓ : ξ < ωℓ) (hℓ : ωℓ < 1) (hξ₄ : ξ < 1/4)
    (hℓA : ωℓ ≤ ωA) (hAW : ωA < ωW) (hCore : 2*max ξ ωA < ω₀+1)
    (hTime : ω₁+ωA ≤ ωref) (h₁ℓ : ω₁ ≤ ωℓ) (hHeight : ω₁ ≤ (1+ωref)/4)
    (hσξ : σ ≤ ξ) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc : 0 < c)
    (hV : 0 ≤ V) (hP : 0 ≤ P) (hb : 0 < b)
    (hGap : 1 ≤ Cgap) (hC : 8*Cgap ≤ C) (hVC : V+1 ≤ C) (hDC : D ≤ C)
    (hA : C+1 ≤ A) (hq : 0 < q) :
    let Blog := (P+1+7*V+5*(1:ℝ)*V)/Real.log 2
    let Alog := (4+4*(V+1))/Real.log 2+10*(V+1)+Blog
    0 ≤ Alog ∧ 0 ≤ Blog ∧
    ∀ᶠ n : ℕ in atTop, ∀ G t₀ T : ℝ, 0 < G → G ≤ 1 → 0 < T →
      let N := (n:ℝ)
      let ρ := κ*G
      let width := N*c*ρ/8
      let core := ⌊N^ωA⌋₊
      let k := ⌊N^ωℓ⌋₊
      let R := A*N^ξ
      let err := N^ξ/N
      let low := N^σ/N
      ∀ (k₀ : ℕ) (lo hi origin il iu : Fin n),
        let cut := ⌊q*(k₀:ℝ)⌋₊
        let J := shortRangeIndexNeighbors (n:=n) (origin.val-cut) (origin.val+cut) k
        let ext := Finset.univ.filter (fun i : Fin n => core < Nat.dist i.val origin.val)
        τ*N^(ω₀-1) ≤ t₀ → t₀ ≤ N^(-δ)*G^2 → T ≤ 10*N^ω₁/N →
        N^ωW ≤ width → width ≤ (k₀:ℝ) → q*(k₀:ℝ) ≤ width/2 →
        (lo.val:ℝ) = (origin.val:ℝ)-(k₀:ℝ) → (hi.val:ℝ) = (origin.val:ℝ)+(k₀:ℝ) →
        (∀ i : Fin n, i ∈ Icc il iu ↔ |(i.val:ℝ)-(origin.val:ℝ)| ≤ width) →
        ∃ omission : ℝ, 0 ≤ omission ∧ T*omission+err ≤ N^ε/N ∧ 1 ≤ k ∧
          ShortRangeNativeOmissionBudget n κ c P b Cgap C A G t₀ ωref ξ ωℓ ωA omission ∧
          ∀ (Z Γ : DysonWindowPath n T) (rate : Fin n → C(Icc (0:ℝ) T,ℝ))
            (μ : Measure ℝ) [IsProbabilityMeasure μ] (p ρ₀ traceLeft traceRight high : ℝ),
            let F := shortRangeExteriorForcePath J ext N Z (rate origin)
            let st (e y : ℝ) := (e:ℂ)+(y:ℂ)*Complex.I
            CanonicalMixedBulkWindow μ 0 ρ T t₀ c D b V P ρ₀ →
            (∀ t, StrictMono (Z t)) → (∀ t, Monotone (Γ t)) →
            traceLeft ≤ -(2*ρ) → 2*ρ ≤ traceRight → 1 ≤ high →
            (∀ t : Icc (0:ℝ) T, ∀ i ∈ Icc il iu, Γ t i ∈ Icc (-ρ) ρ ∧
              (freeSpectralMeasureLaw μ t.val).real (Iic (Γ t i)) = ((i.val:ℝ)+p)/N ∧ |Z t i-Γ t i| ≤ err) →
            (∀ t : Icc (0:ℝ) T, ∀ i ∈ Icc il iu, ∀ j ∈ Icc il iu,
              |Γ t i-Γ t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ) ∧
              (Nat.dist i.val j.val:ℝ) ≤ (N*Cgap)*|Γ t i-Γ t j|) →
            (∀ t : Icc (0:ℝ) T, 0 < t.val → ∀ j : Fin n,
              rate j t = (freeSpectralMeasureStieltjes μ t.val ((Γ t j):ℂ)).re ∧
              |rate origin t-rate j t| ≤ (P/(b*t₀))*|Γ t origin-Γ t j|) →
            (∀ t : Icc (0:ℝ) T, ∀ e ∈ Icc traceLeft traceRight, ∀ y ∈ Icc low high,
              ‖stieltjesVector (Z t) (st e y)-freeSpectralMeasureStieltjes μ t.val (st e y)‖ ≤ R/(N*y)) →
            (∀ t : Icc (0:ℝ) T, 0 < t.val → ∀ i : Fin n, i ∉ ext →
              |N⁻¹*∑ j ∈ Finset.univ \ J i, (Z t i-Z t j)⁻¹+rate origin t| ≤ omission) ∧
            (∀ t : Icc (0:ℝ) T, (∀ i : Fin n, |F t i| ≤ N+Blog*Real.log N) ∧
              ∀ i ∈ Icc il iu, |F t i| ≤ Alog*Real.log N ∧ |rate i t| ≤ Blog*Real.log N) := by
  intro Blog Alog
  have hC₁ : 1 ≤ C := by linarith only [hGap,hC]
  have hC₀ : 0 ≤ C := zero_le_one.trans hC₁
  have hA₀ : 0 ≤ A := by linarith only [hA,hC₁]
  have hGap₀ : 0 < Cgap := zero_lt_one.trans_le hGap
  have hℓ₀ : 0 < ωℓ := hξ.trans_lt hξℓ
  have hW₀ : 0 < ωW := hℓ₀.trans (hℓA.trans_lt hAW)
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBlog : 0 ≤ Blog := by dsimp only [Blog]; positivity
  have hAlog : 0 ≤ Alog := by dsimp only [Alog]; positivity
  refine ⟨hAlog,hBlog,?_⟩
  let Cforce := 9*C^2+6*C+1+(P*C/b)+2*(P/(b*Real.pi))*(1+C/c)/c
  have hCforce : 0 ≤ Cforce := by dsimp only [Cforce]; positivity
  filter_upwards [eventually_ge_atTop (2:ℕ),
    eventually_shortRange_native_omissionScales hδ hτ href₀ href hξ hξℓ hℓ hξ₄ hCore
      hW₀ hσξ hκ hκ₁ hc hGap hC hA,
    eventually_shortRange_native_maskGuards hℓ₀ hℓA hAW hq,
    eventually_shortRange_native_rigidityBudget hξε hTime h₁ℓ hHeight hCforce hA₀] with
    n hn hScales hMask hBudget G t₀ T hG hG₁ hT N rho width core k R err low
      k₀ lo hi origin il iu cut J ext hBase hTop hT₁ hWidth hWk hWq hLo hHi hBand
  have hN₂ : 2 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN₁ : 1 < N := (by norm_num : (1:ℝ) < 2).trans_le hN₂
  have hN : 0 < N := zero_lt_one.trans hN₁
  have hWidth' : N^ωW ≤ N*c*κ*G/8 := by
    convert hWidth using 1
    dsimp only [width,rho]
    ring
  let K := ⌊width⌋₊
  let Gf := min κ (c*κ/(48*Cgap))*G
  let L := N^ωℓ/(8*Cgap*N)
  let η := Real.sqrt (Gf/N)
  let h := 1/(Cgap*N)*(k:ℝ)/2
  obtain ⟨hGf,hW₂,hFar,hErr,hNear,_,hLower,hUpper,hk,_,hkPow,hR,hL,hLmin,
    hSmall,hErrR,hLmax,_,hLowη,hηG,hGf₁,hRη,_,hh₁,hLowh,hRh,hGapErr,hNh⟩ :=
    hScales G t₀ hG hG₁ hBase hTop hWidth'
  have hWidthEq : N*c*κ*G/8 = width := by dsimp only [width,rho]; ring
  rw [hWidthEq] at hW₂ hFar
  obtain ⟨hk₁,hCoreJ,hJK⟩ := hMask k₀ width hWidth hWk hWq
  obtain ⟨hK,_,_,_⟩ := shortRange_wide_rankBand_geometry lo hi origin hLo hHi hW₂ hW₂ hWk
  obtain ⟨hil,hiu,_,_⟩ := shortRange_wide_rankEndpoints lo hi origin il iu hLo hHi hW₂ hWk hBand
  have hCorePow : (core:ℝ) ≤ N^ωA := Nat.floor_le (Real.rpow_nonneg hN.le _)
  have hBase₁ : N⁻¹ ≤ t₀ := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_right (Real.one_le_rpow hN₁.le href₀) hN.le).trans hLower
  have ht₀ : 0 < t₀ := (inv_pos.mpr hN).trans_le hBase₁
  have hNt₀ : 1 ≤ N*t₀ := by
    have h := (div_le_iff₀ hN).mp hLower
    exact (Real.one_le_rpow hN₁.le href₀).trans (by simpa only [mul_comm t₀ N] using h)
  obtain ⟨ω,hω,hClock,hOrder⟩ := exists_shortRange_native_variance_exponent hN₁ ht₀ hNt₀
  have hRef := hOrder ωref (by simpa only [mul_comm t₀ N] using (div_le_iff₀ hN).mp hLower)
  have hNeg : -δ/2 ≤ 0 := by linarith only [hδ]
  have hUpperPower : N^(-δ/2)*Gf^2 ≤ Gf^2 := by
    have h := mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hN₁.le hNeg)
      (sq_nonneg Gf)
    simpa only [one_mul] using h
  have hSmooth : N^ωref/N ≤ Gf^2 := hLower.trans (hUpper.trans hUpperPower)
  let omission := Cforce*R*(N^ωA/N^ω+(N^ωℓ)⁻¹+(Real.sqrt (N*Gf))⁻¹)
  have ho : 0 ≤ omission := by dsimp only [omission,R]; positivity
  have hTimeBudget : T*omission+err ≤ N^ε/N :=
    hBudget Gf T ω hGf hT.le hRef hSmooth hT₁
  have hExact : ShortRangeNativeOmissionBudget n κ c P b Cgap C A G t₀ ωref ξ ωℓ ωA omission :=
    ⟨ω,hRef,hClock,hSmooth,hGf,hCforce,hA₀,rfl⟩
  refine ⟨omission,ho,hTimeBudget,hk₁,hExact,?_⟩
  intro Z Γ rates μ _ p ρ₀ traceLeft traceRight high F st hBulk hZ hΓ hTraceL hTraceR hHigh
    hGeom hSpace hRates hTrace
  have hBulk' : CanonicalMixedBulkWindow μ 0 rho T (N^ω/N) c D b V P ρ₀ := by
    rw [hClock]
    exact hBulk
  have hLmax' : 2*L ≤ (k:ℝ)/(N*Cgap) := by
    rw [mul_comm N Cgap]
    exact hLmax
  have hOmitted := shortRange_native_omissionWindows (zero_lt_two.trans_le hn) hk origin il iu
    hil hiu hK hCoreJ hJK Z Γ (fun t => (hZ t).monotone) hΓ rates μ hℓA hω
    (half_pos hδ).le hGf (mul_pos hκ hG) hC₁ hGap₀ hR hc hV hVC hDC hP hb hL
    hBulk' hkPow hCorePow (by rw [hClock]; simpa only [neg_div] using hUpper)
    hLmin hSmall hErr hNear hErrR hLmax' hFar
    (by simpa only [zero_sub] using hTraceL) (by simpa only [zero_add] using hTraceR)
    hLowη hηG (hGf₁.trans hHigh) hRη
    (fun t i hi => by simpa only [zero_sub,zero_add] using hGeom t i hi)
    hSpace (fun t ht i => by rw [hClock]; exact hRates t ht i) hTrace
  have hExterior := shortRange_native_exteriorWindows hn hk origin il iu hil hiu hK hCoreJ hJK hT
    Z Γ hZ rates μ (mul_pos hκ hG) hc hGap₀ hV hP hBulk hErr
    (by simpa only [zero_sub] using hTraceL) (by simpa only [zero_add] using hTraceR) hHigh
    hBase₁ hh₁ hLowh hGapErr hRh hNh
    (fun t i hi => by simpa only [zero_sub,zero_add] using ⟨(hGeom t i hi).1,(hGeom t i hi).2.2⟩)
    (fun t i hi j hj => (hSpace t i hi j hj).2) (fun t ht i => (hRates t ht i).1) hTrace
  exact ⟨hOmitted.2,hExterior.2.2⟩

/-- At the original variable variance time, the source wide frame supplies
both the sharp integrated omission budget and the logarithmic and global
force budgets. The source mask and the reference interval use their exact
rounded widths. All analytic bounds apply to the original full path. -/
theorem eventually_shortRange_native_closedWindowForces
    {δ τ ω₀ ωref ξ ε ω₁ ωℓ ωA ωW σ κ c D V P b Cgap C A q : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (href₀ : 0 ≤ ωref) (href : ωref < ω₀)
    (hξ : 0 ≤ ξ) (hξε : ξ < ε) (hξℓ : ξ < ωℓ) (hℓ : ωℓ < 1) (hξ₄ : ξ < 1/4)
    (hℓA : ωℓ ≤ ωA) (hAW : ωA < ωW) (hCore : 2*max ξ ωA < ω₀+1)
    (hTime : ω₁+ωA ≤ ωref) (h₁ℓ : ω₁ ≤ ωℓ) (hHeight : ω₁ ≤ (1+ωref)/4)
    (hσξ : σ ≤ ξ) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc : 0 < c)
    (hV : 0 ≤ V) (hP : 0 ≤ P) (hb : 0 < b)
    (hGap : 1 ≤ Cgap) (hC : 8*Cgap ≤ C) (hVC : V+1 ≤ C) (hDC : D ≤ C)
    (hA : C+1 ≤ A) (hq : 0 < q) :
    let Blog := (P+1+7*V+5*(1:ℝ)*V)/Real.log 2
    let Alog := (4+4*(V+1))/Real.log 2+10*(V+1)+Blog
    0 ≤ Alog ∧ 0 ≤ Blog ∧
    ∀ᶠ n : ℕ in atTop, ∀ G t₀ T : ℝ, 0 < G → G ≤ 1 → 0 < T →
      let N := (n:ℝ)
      let ρ := κ*G
      let width := N*c*ρ/8
      let core := ⌊N^ωA⌋₊
      let k := ⌊N^ωℓ⌋₊
      let R := A*N^ξ
      let err := N^ξ/N
      let low := N^σ/N
      ∀ (k₀ : ℕ) (lo hi origin il iu : Fin n),
        let cut := ⌊q*(k₀:ℝ)⌋₊
        let J := shortRangeIndexNeighbors (n:=n) (origin.val-cut) (origin.val+cut) k
        let ext := Finset.univ.filter (fun i : Fin n => core < Nat.dist i.val origin.val)
        τ*N^(ω₀-1) ≤ t₀ → t₀ ≤ N^(-δ)*G^2 → T ≤ 10*N^ω₁/N →
        N^ωW ≤ width → width ≤ (k₀:ℝ) → q*(k₀:ℝ) ≤ width/2 →
        (lo.val:ℝ) = (origin.val:ℝ)-(k₀:ℝ) → (hi.val:ℝ) = (origin.val:ℝ)+(k₀:ℝ) →
        (∀ i : Fin n, i ∈ Icc il iu ↔ |(i.val:ℝ)-(origin.val:ℝ)| ≤ width) →
        ∃ omission : ℝ, 0 ≤ omission ∧ T*omission+err ≤ N^ε/N ∧ 1 ≤ k ∧
          ∀ (Z Γ : DysonWindowPath n T) (rate : Fin n → C(Icc (0:ℝ) T,ℝ))
            (μ : Measure ℝ) [IsProbabilityMeasure μ] (p ρ₀ traceLeft traceRight high : ℝ),
            let F := shortRangeExteriorForcePath J ext N Z (rate origin)
            let st (e y : ℝ) := (e:ℂ)+(y:ℂ)*Complex.I
            CanonicalMixedBulkWindow μ 0 ρ T t₀ c D b V P ρ₀ →
            (∀ t, StrictMono (Z t)) → (∀ t, Monotone (Γ t)) →
            traceLeft ≤ -(2*ρ) → 2*ρ ≤ traceRight → 1 ≤ high →
            (∀ t : Icc (0:ℝ) T, ∀ i ∈ Icc il iu, Γ t i ∈ Icc (-ρ) ρ ∧
              (freeSpectralMeasureLaw μ t.val).real (Iic (Γ t i)) = ((i.val:ℝ)+p)/N ∧ |Z t i-Γ t i| ≤ err) →
            (∀ t : Icc (0:ℝ) T, ∀ i ∈ Icc il iu, ∀ j ∈ Icc il iu,
              |Γ t i-Γ t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ) ∧
              (Nat.dist i.val j.val:ℝ) ≤ (N*Cgap)*|Γ t i-Γ t j|) →
            (∀ t : Icc (0:ℝ) T, 0 < t.val → ∀ j : Fin n,
              rate j t = (freeSpectralMeasureStieltjes μ t.val ((Γ t j):ℂ)).re ∧
              |rate origin t-rate j t| ≤ (P/(b*t₀))*|Γ t origin-Γ t j|) →
            (∀ t : Icc (0:ℝ) T, ∀ e ∈ Icc traceLeft traceRight, ∀ y ∈ Icc low high,
              ‖stieltjesVector (Z t) (st e y)-freeSpectralMeasureStieltjes μ t.val (st e y)‖ ≤ R/(N*y)) →
            (∀ t : Icc (0:ℝ) T, 0 < t.val → ∀ i : Fin n, i ∉ ext →
              |N⁻¹*∑ j ∈ Finset.univ \ J i, (Z t i-Z t j)⁻¹+rate origin t| ≤ omission) ∧
            (∀ t : Icc (0:ℝ) T, (∀ i : Fin n, |F t i| ≤ N+Blog*Real.log N) ∧
              ∀ i ∈ Icc il iu, |F t i| ≤ Alog*Real.log N ∧ |rate i t| ≤ Blog*Real.log N) := by
  intro Blog Alog
  obtain ⟨hAlog,hBlog,hBounds⟩ := eventually_shortRange_native_closedWindowForces_exactOmission hδ hτ href₀ href
    hξ hξε hξℓ hℓ hξ₄ hℓA hAW hCore hTime h₁ℓ hHeight hσξ hκ hκ₁ hc hV hP hb
    hGap hC hVC hDC hA hq
  refine ⟨hAlog,hBlog,?_⟩
  filter_upwards [hBounds] with n hBounds
  intro G t₀ T hG hG₁ hT N rho width core k R err low
    k₀ lo hi origin il iu cut J ext hBase hTop hT₁ hWidth hWk hWq hLo hHi hBand
  obtain ⟨omission,hNonneg,hBudget,hk,_,hAnalytic⟩ :=
    hBounds G t₀ T hG hG₁ hT k₀ lo hi origin il iu hBase hTop hT₁ hWidth hWk hWq hLo hHi hBand
  exact ⟨omission,hNonneg,hBudget,hk,hAnalytic⟩

end LevyProbe
