module

public import Gaussian.ShortRangeOmittedPublishedScale
public import Gaussian.ShortRangeOmittedQuantileDensity
public import Gaussian.ShortRangeContinuedWindowComparison

/-! Matching local laws and reference quantile cells give the original omitted-force error.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Interval

namespace LevyProbe

/-- The actual rank mask and classical quantile window yield the four omitted
terms from the empirical local law and reference profile, at their common
cutoff and Poisson scales. This is the pointwise input to (3.61). -/
theorem abs_shortRangeMaskedOmittedForce_le_of_referenceProfile {n : ℕ}
    (J : Fin n → Finset (Fin n)) (v : Fin n → ℝ) (i : Fin n) {k : ℕ} (hk : 0 < k)
    (hJ : ∀ j, j ∈ J i ↔ i ≠ j ∧ Nat.dist i.val j.val ≤ k)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    {γ : ℤ → ℝ} (hγ : Monotone γ) {a b : ℤ} (ha₀ : 0 ≤ a) (hb₀ : b < n)
    {p G C R c D A₃ q ωℓ ωA ω₀ σ L e w : ℝ}
    (hω : ωℓ ≤ ωA) (hω₀ : 0 ≤ ω₀) (hσ : 0 ≤ σ)
    (hG : 0 < G) (hC : 1 ≤ C) (hR : 1 ≤ R) (hc : 0 < c)
    (hD : 0 ≤ D) (hA₃ : 0 ≤ A₃) (hL : 0 < L)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hρPos : ∀ x, 0 ≤ ρ x)
    (m m₀ : ℝ) :
    let N := (n:ℝ)
    let t₀ := N^ω₀/N
    let l := (i.val:ℤ)-(k:ℤ)
    let r := (i.val:ℤ)+(k:ℤ)
    let E := v i
    let E' := γ (i.val:ℤ)
    let η := Real.sqrt (G/N)
    let S := (Icc (γ l) (γ r))ᶜ
    let U := Ioc (γ a) (γ b)
    let Q := (Finset.univ : Finset (Fin n)).filter (fun j => a < (j.val:ℤ) ∧ (j.val:ℤ) ≤ b)
    let st (F h : ℝ) := (F:ℂ)+(h:ℂ)*Complex.I
    a ≤ l-1 → r ≤ b →
    (k:ℝ) ≤ N^ωℓ → q ≤ N^ωA →
    t₀ ≤ N^(-σ)*G^2 → N^ωℓ/(C*N) ≤ L → R/N ≤ L/2 →
    (∀ j ∈ Icc a b, μ.real (Iic (γ j)) = p+(j:ℝ)/N) →
    μ {γ l} = 0 →
    (∀ j ∈ Q, |v j-γ (j.val:ℤ)| ≤ e ∧ γ (j.val:ℤ)-γ ((j.val:ℤ)-1) ≤ w) →
    e+w ≤ R/N → |E-E'| ≤ R/N → 2*L ≤ E'-γ l → 2*L ≤ γ r-E' →
    (∀ j ∈ Finset.univ \ Q, G ≤ |E-v j|) → (∀ x ∈ Uᶜ, G ≤ |E-x|) →
    ‖stieltjesVector v (st E η)-spectralMeasureStieltjes μ (st E η)‖ ≤ R/(N*η) →
    (spectralMeasureStieltjes μ (st E L)).im ≤ C →
    (spectralMeasureStieltjes μ (st E' L)).im ≤ C →
    (stieltjesVector v (st E G)).im ≤ C → (spectralMeasureStieltjes μ (st E G)).im ≤ C →
    (stieltjesVector v (st E η)).im ≤ C → (spectralMeasureStieltjes μ (st E η)).im ≤ C →
    ContinuousOn ρ (Icc (γ l) (γ r)) →
    (∀ x ∈ Icc (γ l) (γ r), c ≤ ρ x ∧ ρ x ≤ C ∧ |ρ x-ρ E'| ≤ (D/t₀)*|x-E'|) →
    μ.restrict (Icc (γ l) (γ r)) =
      (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict (Icc (γ l) (γ r)) →
    Tendsto (fun η : ℝ => (spectralMeasureStieltjes μ (st E' η)).re) (𝓝[>] 0) (𝓝 m) →
    |m₀-m| ≤ A₃*(q/(N*t₀)) →
    |N⁻¹*∑ j ∈ Finset.univ \ J i, (v i-v j)⁻¹+m₀| ≤
      (9*C^2+6*C+1+A₃+2*D*(1+C/c)/c)*R*(N^ωA/N^ω₀+(N^ωℓ)⁻¹+(Real.sqrt (N*G))⁻¹) := by
  intro N t₀ l r E E' η S U Q st ha hb hkℓ hq hSmooth hRadius hSmall hCDF hNull
    hRig hClose hMove hSepL hSepR hFarEmp hFarRef hLaw hPoissL hPoissL' hEmpG hRefG
    hEmpη hRefη hCont hDensity hRep hBd hCenter
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hC₀ := zero_lt_one.trans_le hC
  have hR₀ := zero_lt_one.trans_le hR
  have ht₀ : 0 < t₀ := div_pos (Real.rpow_pos_of_pos hN _) hN
  have hℓ : 0 < N^ωℓ := Real.rpow_pos_of_pos hN _
  have hLR : l ≤ r := by dsimp [l,r]; omega
  have hiₗ : l ≤ (i.val:ℤ) := by dsimp [l]; omega
  have hiᵣ : (i.val:ℤ) ≤ r := by dsimp [r]; omega
  have hCla : γ a < γ l := by
    have h := hγ (show a ≤ l by omega)
    by_contra! h'
    have he := h.antisymm h'
    have hl := hCDF l ⟨by omega,by omega⟩
    have ha' := hCDF a ⟨le_rfl,by omega⟩
    rw [he,hl] at ha'
    have la : (a:ℝ) < (l:ℝ) := by exact_mod_cast (show a < l by omega)
    have := div_lt_div_of_pos_right la hN
    linarith only [ha',this]
  have hSU : Uᶜ ⊆ S := by
    apply Set.compl_subset_compl.2
    exact fun x hx => ⟨hCla.trans_le hx.1,hx.2.trans (hγ hb)⟩
  let K := (Finset.univ : Finset (Fin n)).filter (fun j => (j.val:ℤ) < l ∨ r < (j.val:ℤ))
  obtain ⟨hK,hQ,hOmitted⟩ := shortRangeOmitted_finRank_windows (n:=n) ha₀ ha hLR hb hb₀
  have hMove' : |E-E'| ≤ L := hMove.trans (hSmall.trans (by linarith only [hL]))
  obtain ⟨hCL,hCR⟩ := shortRange_empirical_cutoff_radii_of_quantile hSepL hSepR hMove'
  have hFarS (x : ℝ) (hx : x ∈ S) : L ≤ |E-x| :=
    shortRange_gap_outside_referenceInterval hCL hCR hx
  have hFarS' (x : ℝ) (hx : x ∈ S) : L ≤ |E'-x| :=
    shortRange_gap_outside_referenceInterval (by linarith only [hSepL,hL]) (by linarith only [hSepR,hL]) hx
  have hS : MeasurableSet S := measurableSet_Icc.compl
  have hBare := integrableOn_shortRangeReciprocal μ hS hL E hFarS
  have hU : MeasurableSet U := measurableSet_Ioc
  let _ : Nonempty (Fin n) := ⟨i⟩
  let N' := ((Fintype.card (Fin n)):ℝ)
  have hNcard : N' = N := by simp only [N',N,Fintype.card_fin]
  have hN'p : 0 ≤ N' := hNcard.symm ▸ hN.le
  have hCDF' (j : ℤ) (hj : j ∈ Icc a b) : μ.real (Iic (γ j)) = p+(j:ℝ)/N' := by
    rw [hNcard]
    exact hCDF j hj
  have hClose' : e+w ≤ R/N' := by rw [hNcard]; exact hClose
  obtain ⟨M₁,M₅,_,hMassM₁,hMassM₅,hGap₁⟩ := exists_shortRangeMatchedCells_of_rank_interval
    (shortRangeFinRankEmbedding n) K Q v μ hγ ha hLR hb hNull hQ hOmitted (G:=G) hCDF'
    (fun j hj => (hRig j hj).1) (fun j hj => (hRig j hj).2) hClose' hCL hCR
  let η' := Real.sqrt (G/N')
  have hη' : η' = η := by dsimp only [η',η]; rw [hNcard]
  have hMass₁' : μ.real M₁.remainder ≤ C/N' := by
    rw [hMassM₁,inv_eq_one_div]
    exact div_le_div_of_nonneg_right hC hN'p
  have hMass₅' : μ.real M₅.remainder ≤ C/N' := hMassM₅.trans_le (div_nonneg hC₀.le hN'p)
  have hSmooth' : N'^ω₀/N' ≤ N'^(-σ)*G^2 := by rw [hNcard]; exact hSmooth
  have hRadius' : N^ωℓ/(C*N') ≤ L := by rw [hNcard]; exact hRadius
  have hSmall' : R/N' ≤ L/2 := by rw [hNcard]; exact hSmall
  have hLaw' : ‖stieltjesVector v (st E η')-spectralMeasureStieltjes μ (st E η')‖ ≤ R/(N'*η') := by
    rw [hη',hNcard]
    exact hLaw
  have hEmpη' : (stieltjesVector v (st E η')).im ≤ C := hη'.symm ▸ hEmpη
  have hRefη' : (spectralMeasureStieltjes μ (st E η')).im ≤ C := hη'.symm ▸ hRefη
  have h₁ := abs_shortRangeOmittedReciprocal_sub_reference_le_optimized K Q hK v μ hU hSU E
    hG hℓ hL hC hR hω₀ hσ hBare hFarEmp hFarRef M₁ M₅ hSmooth' hRadius' hSmall' hGap₁
    hMass₁' hMass₅' hLaw' hPoissL hEmpG hRefG hEmpη' hRefη'
  change |N'⁻¹*∑ j ∈ K, (E-v j)⁻¹-(∫ x in S, (E-x)⁻¹ ∂μ)| ≤
    (5*C^2)*(R/N^ωℓ)+(6*C+1)*(R/Real.sqrt (N'*G)) at h₁
  rw [hNcard] at h₁
  have h₂ := abs_shortRangeOmittedEnergyShift_le_cutoff_scale μ hS hN hR₀.le hℓ hC₀ hL hRadius
    hMove hSmall hFarS' hPoissL'
  have hCut := shortRange_quantile_cutoff_equal_masses_and_radii μ hγ (i.val:ℤ)
    (show (0:ℤ) < (k:ℤ) by exact_mod_cast hk) hC₀
    (hCDF l ⟨by omega,by omega⟩) (hCDF _ ⟨by omega,by omega⟩)
    (hCDF r ⟨by omega,hb⟩) hρ hρPos hCont (fun x hx => (hDensity x hx).2.1) hRep
  let L' := E'-γ l
  let R' := γ r-E'
  have hL' : 0 < L' := by dsimp [L']; linarith only [hSepL,hL]
  have hR' : 0 < R' := by dsimp [R']; linarith only [hSepR,hL]
  have hWindow : Icc (E'-L') (E'+R') = Icc (γ l) (γ r) := by
    congr 1 <;> dsimp [L',R'] <;> ring
  have h₄ := abs_shortRangeBoundary_re_add_tail_le_at_quantile_scale μ (N:=N) (t₀:=t₀)
    (k:=(k:ℝ)) hL' hR' hc hC₀.le hD ht₀ E' hρ hρPos
    (by rwa [hWindow]) (by rw [hWindow]; exact fun x hx => (hDensity x hx).1)
    (by rw [hWindow]; exact fun x hx => (hDensity x hx).2.1)
    (by rwa [hWindow]) (by rw [hWindow]; exact fun x hx => (hDensity x hx).2.2)
    (by simpa only [Int.cast_natCast] using hCut.1)
    (by simpa only [Int.cast_natCast] using hCut.2.1) hBd
  rw [hWindow] at h₄
  exact abs_shortRangeMaskedOmittedForce_le_published_scale J v i k hJ μ S E' m m₀
    hω hG hC hR hA₃ (by positivity) hkℓ hq
    h₁ h₂ hCenter h₄

end LevyProbe
