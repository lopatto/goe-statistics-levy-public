module

public import Gaussian.NativeCauchyFlatGrid
public import Gaussian.NativeClassicalWindowRigidity
public import Gaussian.LSYNativeEndpointClassicalBand
public import Gaussian.LSYGOEInitialPrimitiveRankGrid

/-! True starting laws provide the two centered rank grids for the cutoff shifts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- Under the matched classical energy and density at the original
starting time, each initial array and its own reference quantiles have
arbitrarily small rigidity power on the full local classical grid.
The two good sets refer to the actual marginal matrix laws. -/
theorem exists_eventually_lsy_initial_primitive_rank_grids
    {δ A ξ ω₀ ω₁ D : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hξ : 0 < ξ)
    (hξθ : ξ < ω₀/2) (hω₀ : ω₀ ≤ min 1 (2*δ)) (hω₁ : ω₁ < ω₀/2) (hD : 0 ≤ D) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g s : ℝ),
      0 < G → G < 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      ((n+1:ℕ):ℝ)^δ*g ≤ s → ((n+1:ℕ):ℝ)^(ω₀-1) ≤ s →
      s ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ i₀ : Fin (n+1), freeClassicalLocation u s i₀ = 0 →
      freeDensity u s 0 = semicircleDensity 0 →
      let N := ((n+1:ℕ):ℝ)
      let center : Bool → Fin (n+1) := fun b => if b then i₀ else ⟨n/2,by omega⟩
      let γ : Bool → Fin (n+1) → ℝ := fun b => if b then freeClassicalLocation u s else lsyGOEClassicalLocation
      let L : Bool → Measure (UpperEntries (n+1)) := fun b => if b then gaussianFrom u s else goe (n+1)
      let k := ⌊N^(ω₀/2)⌋₊
      ∃ lo hi : Bool → Fin (n+1), ∃ good : Bool → Set (UpperEntries (n+1)),
        ∀ b, (lo b:ℝ) = (center b:ℝ)-(k:ℝ) ∧ (hi b:ℝ) = (center b:ℝ)+(k:ℝ) ∧
          MeasurableSet (good b) ∧ (L b).real (good b)ᶜ ≤ N^(-D) ∧
          ∀ w ∈ good b, ∀ i ∈ Finset.Icc (lo b) (hi b),
            |ascendingGOEEigenvalue w i-γ b i| ≤ C*N^(ξ-1) ∧
            |γ b i-(((i:ℝ)-(center b:ℝ))/N)/semicircleDensity 0| ≤ C*N^(ξ-1) := by
  let θ := ω₀/2
  have hθ : 0 < θ := hξ.trans hξθ
  have hθ₁ : θ ≤ 1/2 := by
    change ω₀/2 ≤ 1/2
    linarith only [hω₀.trans (min_le_left _ _)]
  have hθδ : θ ≤ δ := by
    change ω₀/2 ≤ δ
    linarith only [hω₀.trans (min_le_right _ _)]
  obtain ⟨Cx,hCx,hXGrid⟩ := exists_eventually_native_centered_classical_flat_grid
    (τ := 1) (K := 0) hδ hA zero_lt_one le_rfl hω₁
  obtain ⟨Cy,hCy,hYGrid⟩ := exists_eventually_lsy_goe_initial_primitive_rank_grid (D:=D) hξ hξθ hθ₁
  have hXRig := eventually_exists_gaussianFrom_classical_window_rigidity_event hδ hA hξ hD
  have hXBand := eventually_lsy_native_endpoint_classical_band hδ hA hθ hθδ
  let C := 1+Cx+Cy
  refine ⟨C,by unfold C; positivity,?_⟩
  have hSucc : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [hSucc.eventually hXGrid,hYGrid,hSucc.eventually hXRig,hXBand]
    with n hXGrid hYGrid hXRig hXBand
  intro u G g s hG hG₁ hg hReg hsLo hsω₀ hsHi hDiag i₀ hi₀ hρ N center γ L k
  have hn : 0 < n+1 := Nat.succ_pos n
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hs : 0 < s := (Real.rpow_pos_of_pos hN _).trans_le hsω₀
  have hReg₁ : RegularAt u 0 G g 1 A := by
    refine ⟨hReg.1,hReg.2.1,?_⟩
    intro e η hIn
    exact hReg.2.2 e η ⟨hIn.1,hIn.2.1,hIn.2.2.1,hIn.2.2.2.trans (by norm_num)⟩
  have hScale : N^(2*δ)*g < G := by
    calc
      _ = N^δ*(N^δ*g) := by rw [show 2*δ=δ+δ by ring,Real.rpow_add hN,mul_assoc]
      _ ≤ N^δ*(N^(-δ)*G^2) := mul_le_mul_of_nonneg_left (hsLo.trans hsHi)
        (Real.rpow_nonneg hN.le _)
      _ = G^2 := by rw [← mul_assoc,← Real.rpow_add hN,add_neg_cancel,Real.rpow_zero,one_mul]
      _ < G := by simpa only [pow_two,mul_one] using (mul_lt_mul_of_pos_left hG₁ hG)
  have hsHi₁ : s ≤ N^(-δ)*G := hsHi.trans (mul_le_mul_of_nonneg_left
    (by nlinarith only [mul_le_mul_of_nonneg_left hG₁.le hG.le]) (Real.rpow_nonneg hN.le _))
  obtain ⟨_,_,lx,hx,hlx,hhx,_,_,_,_,_⟩ := hXBand u G g s hG hG₁.le hg hReg hsLo hsHi hDiag i₀
    (by rw [hi₀,abs_zero]; positivity)
  obtain ⟨ly,hy,gy,hly,hhy,hgy,hgyMass,hgyRig⟩ := hYGrid
  obtain ⟨gx,hgx,hgxMass,hgxRig⟩ := hXRig u G g s hG hG₁.le hg hScale hReg₁ hsLo hsHi₁ hDiag
  let lo : Bool → Fin (n+1) := fun b => if b then lx else ly
  let hi : Bool → Fin (n+1) := fun b => if b then hx else hy
  let good : Bool → Set (UpperEntries (n+1)) := fun b => if b then gx else gy
  have hk : (k:ℝ) ≤ N^θ := Nat.floor_le (Real.rpow_nonneg hN.le _)
  have hOne : 1/N ≤ N^(ξ-1) := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hξ])
  have hRank (c l h i : Fin (n+1)) (hl : (l:ℝ) = (c:ℝ)-(k:ℝ))
      (hh : (h:ℝ) = (c:ℝ)+(k:ℝ)) (hi : i ∈ Finset.Icc l h) : |(i:ℝ)-(c:ℝ)| ≤ N^θ := by
    obtain ⟨hil,hih⟩ := Finset.mem_Icc.mp hi
    have hil' : (l:ℝ) ≤ (i:ℝ) := by exact_mod_cast hil
    have hih' : (i:ℝ) ≤ (h:ℝ) := by exact_mod_cast hih
    exact (abs_le.mpr ⟨by linarith only [hl,hil'],by linarith only [hh,hih']⟩).trans hk
  have hPosPow := Real.rpow_nonneg hN.le (ξ-1)
  refine ⟨lo,hi,good,?_⟩
  intro b
  cases b with
  | false =>
    change (ly:ℝ) = _ ∧ (hy:ℝ) = _ ∧ MeasurableSet gy ∧ (goe (n+1)).real gyᶜ ≤ _ ∧ _
    refine ⟨hly,hhy,hgy,hgyMass,?_⟩
    intro w hw i hi'
    change w ∈ gy at hw
    change i ∈ Finset.Icc ly hy at hi'
    have h := hgyRig w hw i hi'
    have hC : Cy*N^(ξ-1) ≤ C*N^(ξ-1) := mul_le_mul_of_nonneg_right
      (by unfold C; linarith only [hCx]) hPosPow
    exact ⟨h.1.trans hC,h.2.trans hC⟩
  | true =>
    change (lx:ℝ) = _ ∧ (hx:ℝ) = _ ∧ MeasurableSet gx ∧ (gaussianFrom u s).real gxᶜ ≤ _ ∧ _
    refine ⟨hlx,hhx,hgx,hgxMass,?_⟩
    intro w hw i hi
    change w ∈ gx at hw
    change i ∈ Finset.Icc lx hx at hi
    have hIn := hRank i₀ lx hx i hlx hhx hi
    obtain ⟨hLoc,hClass⟩ := hXGrid u G g s s hG hG₁.le hg hScale hReg₁ hsLo (by simpa only [one_mul] using hsω₀)
      le_rfl hsHi (by simp) hDiag i₀ hi₀ hρ i hIn
    rw [hi₀,sub_zero] at hClass
    change |ascendingGOEEigenvalue w i-freeClassicalLocation u s i| ≤ C*N^(ξ-1) ∧
      |freeClassicalLocation u s i-(((i:ℝ)-(i₀:ℝ))/N)/semicircleDensity 0| ≤ C*N^(ξ-1)
    refine ⟨(hgxRig w hw i hLoc).trans ?_, hClass.trans ?_⟩
    · exact le_mul_of_one_le_left hPosPow (by unfold C; linarith only [hCx,hCy])
    · rw [← mul_one_div]
      exact (mul_le_mul_of_nonneg_left hOne hCx.le).trans
        (mul_le_mul_of_nonneg_right (by unfold C; linarith only [hCy]) hPosPow)

end LevyProbe
