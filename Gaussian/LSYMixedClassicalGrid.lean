module

public import Gaussian.ClassicalQuantileInverse
public import Gaussian.QuantileSpacing
public import Gaussian.LSYClassicalGridPowers

/-! The mixed cumulative gives the LSY centered classical grid, including both orientations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- Local absolute continuity and a positive bulk density identify the actual
mixed threshold quantile, even when the input law has exterior atoms. -/
theorem classicalSpectralLocation_local_density_grid
    {F ρ : ℝ → ℝ} {z R c L p q : ℝ} (hR : 0 < R) (hc : 0 < c) (hL : 0 ≤ L)
    (hMono : Monotone F) (hF : ContinuousOn F (Icc (z-R) (z+R)))
    (hρ : ContinuousOn ρ (Icc (z-R) (z+R)))
    (hMass : ∀ x ∈ Icc (z-R) (z+R), ∀ y ∈ Icc (z-R) (z+R),
      F y-F x = ∫ e in x..y, ρ e)
    (hFloor : ∀ e ∈ Icc (z-R) (z+R), c ≤ ρ e)
    (hSlope : ∀ e ∈ Icc (z-R) (z+R), |ρ e-ρ z| ≤ L*|e-z|)
    (hRank : F z = p) (hq : |q| < c*R) :
    let v := classicalSpectralLocation F (p+q)
    v ∈ Ioo (z-R) (z+R) ∧ F v = p+q ∧ |v-z-q/ρ z| ≤ (L/c^3)*q^2 := by
  intro v
  let J := Icc (z-R) (z+R)
  let clip := fun e : ℝ => max (z-R) (min (z+R) e)
  let f := ρ ∘ clip
  have hz : z ∈ J := ⟨sub_le_self _ hR.le,le_add_of_nonneg_right hR.le⟩
  have hEnds : z-R ≤ z+R := hz.1.trans hz.2
  have hClip (e : ℝ) : clip e ∈ J :=
    ⟨le_max_left _ _,max_le hEnds (min_le_left _ _)⟩
  have hEq (e : ℝ) (he : e ∈ J) : f e = ρ e := by
    have h : clip e = e := by
      unfold clip
      rw [min_eq_right he.2,max_eq_right he.1]
    exact congrArg ρ h
  have hf : Continuous f :=
    hρ.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      hClip
  have hIntegral {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
      F y-F x = ∫ e in x..y, f e := (hMass x hx y hy).trans
    (intervalIntegral.integral_congr (fun e he => (hEq e (uIcc_subset_Icc hx hy he)).symm))
  have hGrow {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x ≤ y) : c*(y-x) ≤ F y-F x := by
    rw [hIntegral hx hy]
    have h := intervalIntegral.integral_mono_on (μ := volume) hxy
      (continuous_const.intervalIntegrable x y) (hf.intervalIntegrable x y)
      (fun e he => by
        have he' : e ∈ J := ⟨hx.1.trans he.1,he.2.trans hy.2⟩
        rw [hEq e he']
        exact hFloor e he')
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm (y-x)] using h
  have hLeft : F (z-R) < p+q := by
    have h := hGrow (left_mem_Icc.mpr hEnds) hz hz.1
    rw [sub_sub_cancel,hRank] at h
    linarith only [h,hq,neg_le_abs q]
  have hRight : p+q < F (z+R) := by
    have h := hGrow hz (right_mem_Icc.mpr hEnds) hz.2
    rw [add_sub_cancel_left,hRank] at h
    linarith only [h,hq,le_abs_self q]
  obtain ⟨x,hx,hxRank⟩ := intermediate_value_Icc hEnds hF ⟨hLeft.le,hRight.le⟩
  have hx' : x ∈ Ioo (z-R) (z+R) := by
    rcases hx with ⟨hlo,hhi⟩
    refine ⟨hlo.lt_of_ne ?_,hhi.lt_of_ne ?_⟩
    · intro he
      exact hLeft.ne (by simpa only [he] using hxRank)
    · intro he
      exact hRight.ne (by simpa only [he] using hxRank.symm)
  have hStrict : StrictMonoOn F (Ioo (z-R) (z+R)) := by
    intro a ha b hb hab
    apply sub_pos.mp
    exact (mul_pos hc (sub_pos.mpr hab)).trans_le
      (hGrow (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab.le)
  have hv : v = x := by
    change classicalSpectralLocation F (p+q) = x
    rw [← hxRank]
    exact classicalSpectralLocation_cdf_of_strictMonoOn hMono hStrict hx'
  rw [hv]
  refine ⟨hx',hxRank,?_⟩
  have hReg := uIcc_subset_Icc hz hx
  have hFmass : (∫ e in z..x, f e) = q := by
    rw [← hIntegral hz hx,hxRank,hRank,add_sub_cancel_left]
  have h := abs_spacing_sub_mass_div_density_le hf hc hL
    (fun e he => by rw [hEq e (hReg he)]; exact hFloor e (hReg he))
    (fun e he => by rw [hEq e (hReg he),hEq z hz]; exact hSlope e (hReg he)) hFmass
  simpa only [hEq z hz] using h

/-- A log-free material density modulus makes the same microscopic grid
bound valid up to the critical exponent equality. -/
theorem lsy_classical_flat_grid_error_le_of_material
    {N s Δ j A B K τ ω₀ ω₁ : ℝ} (hN : 1 ≤ N) (hGap : ω₁ ≤ ω₀/2) (hτ : 0 < τ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hΔ₀ : 0 ≤ Δ)
    (hΔ : Δ ≤ K*N^(ω₁-1)) (hs : τ*N^(ω₀-1) ≤ s) (hj : |j| ≤ N^(ω₀/2)) :
    (A/s)*(j/N)^2+(B/s)*Δ*|j/N| ≤ ((A+B*K)/τ)/N := by
  have hNp := zero_lt_one.trans_le hN
  have hP (a : ℝ) : 0 < N^a := Real.rpow_pos_of_pos hNp a
  have hsBase : 0 < τ*N^(ω₀-1) := mul_pos hτ (hP _)
  have hq : |j/N| ≤ N^(ω₀/2-1) := by
    rw [abs_div,abs_of_pos hNp,Real.rpow_sub hNp,Real.rpow_one]
    exact div_le_div_of_nonneg_right hj hNp.le
  have hqSq : (j/N)^2 ≤ N^(ω₀-2) := by
    rw [← sq_abs (j/N)]
    calc
      _ ≤ (N^(ω₀/2-1))^2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
      _ = _ := by rw [← Real.rpow_mul_natCast hNp.le]; congr 1; push_cast; ring
  have hInv : (N^(ω₀-2)/N^(ω₀-1)) = N⁻¹ := by
    rw [← Real.rpow_sub hNp,show (ω₀-2)-(ω₀-1) = -1 by ring,Real.rpow_neg_one]
  have hQuad : (A/s)*(j/N)^2 ≤ (A/τ)/N := by
    calc
      _ ≤ (A/(τ*N^(ω₀-1)))*N^(ω₀-2) := mul_le_mul
        (div_le_div_of_nonneg_left hA hsBase hs) hqSq (sq_nonneg _) (by positivity)
      _ = (A/τ)*(N^(ω₀-2)/N^(ω₀-1)) := by field_simp [hτ.ne',(hP (ω₀-1)).ne']
      _ = _ := by rw [hInv,div_eq_mul_inv (A/τ)]
  have hΔ' := hΔ.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (sub_le_sub_right hGap 1)) hK)
  have hTransient : (B/s)*Δ*|j/N| ≤ (B*K/τ)/N := by
    calc
      _ ≤ (B/(τ*N^(ω₀-1)))*(K*N^(ω₀/2-1))*N^(ω₀/2-1) :=
        mul_le_mul (mul_le_mul (div_le_div_of_nonneg_left hB hsBase hs) hΔ' hΔ₀
          (by positivity)) hq (abs_nonneg _) (by positivity)
      _ = (B*K/τ)*(N^(ω₀-2)/N^(ω₀-1)) := by
        rw [show N^(ω₀-2)=N^(ω₀/2-1)*N^(ω₀/2-1) by
          rw [← Real.rpow_add hNp]; congr 1; ring]
        field_simp [hτ.ne',(hP (ω₀-1)).ne']
      _ = _ := by rw [hInv,div_eq_mul_inv (B*K/τ)]
  exact (add_le_add hQuad hTransient).trans_eq (by ring)

/-- LSY (3.91) and (A.63) from the bulk mixed measure at a common time.
The orientation is fixed by the full-cumulative mass `(k-j)/N`. -/
theorem lsy_mixed_classical_flat_spacing_of_density_match
    {F ρ : ℝ → ℝ} {z R c p ρ₀ N s Δ A B K τ ω₀ ω₁ : ℝ}
    (hN : 1 ≤ N) (hR : 0 < R) (hc : 0 < c) (hρ₀ : c ≤ ρ₀)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hτ : 0 < τ)
    (hΔ₀ : 0 ≤ Δ) (hGap : ω₁ ≤ ω₀/2) (hΔ : Δ ≤ K*N^(ω₁-1))
    (hs : τ*N^(ω₀-1) ≤ s) (hSmall : N^(ω₀/2-1) < c*R)
    (hMono : Monotone F) (hF : ContinuousOn F (Icc (z-R) (z+R)))
    (hρ : ContinuousOn ρ (Icc (z-R) (z+R)))
    (hMass : ∀ x ∈ Icc (z-R) (z+R), ∀ y ∈ Icc (z-R) (z+R),
      F y-F x = ∫ e in x..y, ρ e)
    (hFloor : ∀ e ∈ Icc (z-R) (z+R), c ≤ ρ e)
    (hSlope : ∀ e ∈ Icc (z-R) (z+R), |ρ e-ρ z| ≤ (A/s)*|e-z|)
    (hRank : F z = p) (hMatch : |ρ z-ρ₀| ≤ (B/s)*Δ) :
    let γ := fun j : ℝ => classicalSpectralLocation F (p+j/N)
    let C := (A/c^3+B/c^2*K)/τ
    (∀ j : ℝ, |j| ≤ N^(ω₀/2) →
      γ j ∈ Ioo (z-R) (z+R) ∧ F (γ j) = p+j/N ∧ |γ j-z-(j/N)/ρ₀| ≤ C/N) ∧
    (∀ j k : ℝ, |j|+|k| ≤ N^(ω₀/2) → |γ k-γ j-((k-j)/N)/ρ₀| ≤ (2*C)/N) := by
  intro γ C
  have hNp := zero_lt_one.trans_le hN
  have hs₀ := (mul_pos hτ (Real.rpow_pos_of_pos hNp _)).trans_le hs
  have hz : z ∈ Icc (z-R) (z+R) := ⟨sub_le_self _ hR.le,le_add_of_nonneg_right hR.le⟩
  have hEach (j : ℝ) (hj : |j| ≤ N^(ω₀/2)) :
      γ j ∈ Ioo (z-R) (z+R) ∧ F (γ j) = p+j/N ∧ |γ j-z-(j/N)/ρ₀| ≤ C/N := by
    have hQ : |j/N| < c*R := by
      apply lt_of_le_of_lt _ hSmall
      rw [abs_div,abs_of_pos hNp,Real.rpow_sub hNp,Real.rpow_one]
      exact div_le_div_of_nonneg_right hj hNp.le
    obtain ⟨hJ,hJF,hGrid⟩ := classicalSpectralLocation_local_density_grid hR hc
      (div_nonneg hA hs₀.le) hMono hF hρ hMass hFloor hSlope hRank hQ
    refine ⟨hJ,hJF,?_⟩
    have hE := abs_sub_inverseDensityGrid_le hc (hFloor z hz) hρ₀ hGrid hMatch
    have hPower := lsy_classical_flat_grid_error_le_of_material hN hGap hτ
      (div_nonneg hA (by positivity : 0 ≤ c^3))
      (div_nonneg hB (sq_nonneg c)) hK hΔ₀ hΔ hs hj
    refine hE.trans ?_
    convert hPower using 1
    ring
  refine ⟨hEach,?_⟩
  intro j k hJK
  have hj := (le_add_of_nonneg_right (abs_nonneg k)).trans hJK
  have hk := (le_add_of_nonneg_left (abs_nonneg j)).trans hJK
  have hJ := (hEach j hj).2.2
  have hK' := (hEach k hk).2.2
  have he : γ k-γ j-((k-j)/N)/ρ₀ =
      (γ k-z-(k/N)/ρ₀)-(γ j-z-(j/N)/ρ₀) := by ring
  rw [he]
  exact ((abs_sub _ _).trans (add_le_add hK' hJ)).trans_eq (by ring)

end LevyProbe
