module

public import Gaussian.ShortRangeNativeExteriorRows
public import Gaussian.ShortRangeCanonicalCenterVelocity
public import Gaussian.ShortRangeNativeCoreGeometry

/-! The physical exterior signal and all native rates obey closed-time bounds. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory

namespace LevyProbe

/-- The same original wide classical frame controls the measured rates and
the actual shortened exterior signal throughout the closed time window. -/
theorem shortRange_native_exteriorWindows
    {n k core cut K : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (origin il iu : Fin n) (hil : il.val = origin.val-K) (hiu : iu.val = origin.val+K)
    (hK : K ≤ origin.val) (hCore : core+k+1 ≤ cut) (hCut : cut+k ≤ K)
    {T : ℝ} (hT : 0 < T) (Z Γ : DysonWindowPath n T) (hZ : ∀ t, StrictMono (Z t))
    (rate : Fin n → C(Icc (0:ℝ) T,ℝ)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c D V P Ebulk ρ b ρ₀ t₀ Cgap err R traceLeft traceRight low high : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hGap : 0 < Cgap) (hV : 0 ≤ V) (hP : 0 ≤ P)
    (hBulk : CanonicalMixedBulkWindow μ Ebulk ρ T t₀ c D b V P ρ₀)
    (hErr : err ≤ ρ) (hTraceLeft : traceLeft ≤ Ebulk-2*ρ)
    (hTraceRight : Ebulk+2*ρ ≤ traceRight) (hTop : 1 ≤ high) :
    let N := (n:ℝ)
    let mesh := 1/(Cgap*N)
    let h := mesh*(k:ℝ)/2
    let B := (P+1+7*V+5*(1:ℝ)*V)/Real.log 2
    let A := (4+4*(V+1))/Real.log 2+10*(V+1)+B
    let J := shortRangeIndexNeighbors (n:=n) (origin.val-cut) (origin.val+cut) k
    let ext := Finset.univ.filter (fun i : Fin n => core < Nat.dist i.val origin.val)
    let F := shortRangeExteriorForcePath J ext N Z (rate origin)
    let st (e y : ℝ) := (e:ℂ)+(y:ℂ)*Complex.I
    N⁻¹ ≤ t₀ → h ≤ 1 → low ≤ h → 4*err ≤ mesh*(k:ℝ) → R ≤ N*h → N⁻¹ ≤ h →
    (∀ t : Icc (0:ℝ) T, ∀ i ∈ Icc il iu, Γ t i ∈ Icc (Ebulk-ρ) (Ebulk+ρ) ∧
      |Z t i-Γ t i| ≤ err) →
    (∀ t : Icc (0:ℝ) T, ∀ i ∈ Icc il iu, ∀ j ∈ Icc il iu,
      (Nat.dist i.val j.val:ℝ) ≤ (N*Cgap)*|Γ t i-Γ t j|) →
    (∀ t : Icc (0:ℝ) T, 0 < t.val → ∀ j : Fin n,
      rate j t = (freeSpectralMeasureStieltjes μ t.val ((Γ t j):ℂ)).re) →
    (∀ t : Icc (0:ℝ) T, ∀ e ∈ Icc traceLeft traceRight, ∀ y ∈ Icc low high,
      ‖stieltjesVector (Z t) (st e y)-freeSpectralMeasureStieltjes μ t.val (st e y)‖ ≤ R/(N*y)) →
    0 ≤ A ∧ 0 ≤ B ∧
    ∀ t : Icc (0:ℝ) T, (∀ i : Fin n, |F t i| ≤ N+B*Real.log N) ∧
      ∀ i ∈ Icc il iu, |F t i| ≤ A*Real.log N ∧ |rate i t| ≤ B*Real.log N := by
  intro N mesh h B A J ext F st hBase hh₁ hLow hErrGap hSize hFloor hGeom hSpace hRate hTrace
  have hN : (2:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact div_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have hA : 0 ≤ A := by
    dsimp only [A]
    have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hIu : origin.val+K < n := hiu ▸ iu.isLt
  obtain ⟨hLR,_,hLeft,hRight,_⟩ := shortRange_native_coreGeometry origin hK hIu hCore hCut
  have hOrigin : origin ∈ Icc il iu := by
    constructor
    · change il.val ≤ origin.val
      omega
    · change origin.val ≤ iu.val
      omega
  have hBase' : N^(-(1:ℝ)) ≤ t₀ := by simpa only [Real.rpow_neg_one] using hBase
  have hRates (t : Icc (0:ℝ) T) (i : Fin n) (hi : i ∈ Icc il iu) :
      |rate i t| ≤ B*Real.log N := by
    apply abs_shortRange_canonical_rate_le_log μ hT hρ hc hV hP hN (by norm_num) hBase'
      hBulk (dysonWindowCoordinate i Γ) (rate i) _ _ t
    · intro s
      change Γ s i ∈ Ioo (Ebulk-2*ρ) (Ebulk+2*ρ)
      have hPos := (hGeom s i hi).1
      exact ⟨by linarith only [hPos.1,hρ],by linarith only [hPos.2,hρ]⟩
    · exact fun s hs => hRate s hs i
  have hLeft' : il.val+k ≤ origin.val-cut := by rwa [hil]
  have hRight' : origin.val+cut+k ≤ iu.val := by rwa [hiu]
  refine ⟨hA,hB,?_⟩
  intro t
  obtain ⟨hGlobal,hLocal⟩ := shortRange_nativeExterior_bounds hN hLR hLeft' hRight' hk ext
    Z hZ (rate origin) t (Γ t) μ hBulk hGap hV hB hErr hTraceLeft hTraceRight hTop
    (hRates t origin hOrigin)
    (fun i hi => (hGeom t i hi).1) (fun i hi => (hGeom t i hi).2)
    (fun i j hi hj => hSpace t i hi j hj) hh₁ hLow hErrGap hSize hFloor (hTrace t)
  exact ⟨hGlobal,fun i hi => ⟨hLocal i hi,hRates t i hi⟩⟩

end LevyProbe
