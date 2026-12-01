module

public import Gaussian.CanonicalMixedInnerAnchorData
public import Gaussian.PointwiseClampedReferencePath
public import Gaussian.SpectralBulkCenterMeasurable

/-! Exact compact mixed reference paths as Borel functions of the initial observations. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace LevyProbe

/-- On an observation space, the mixed spectral root and its continuous
time path select canonical positions and rates whenever the corresponding
physical chart is valid. This construction is independent of an ambient
stochastic good event. -/
theorem exists_measurable_canonicalMixedAnchors_of_observations
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν]
    {ψ : Ω × X → ℝ} (hψ : Measurable ψ) {n : ℕ}
    {lo hi : Fin n} (h : lo ≤ hi) {E R T t₀ c D b V B ρ₀ : ℝ}
    (hT : 0 < T) (hR : 0 < R) (hc : 0 < c) (hD : 0 < D)
    (rank : Fin n → ℝ) (hRank : Monotone rank) (initial : Ω → Fin n → ℝ) :
    let I := Icc (0:ℝ) T
    let μ (u : Ω) := ν.map (fun x => ψ (u,x))
    let _hProb (u : Ω) : IsProbabilityMeasure (μ u) :=
      (Measure.isProbabilityMeasure_map_iff
        (hψ.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance
    let γ (u : Ω) (t : ℝ) (i : Fin n) := classicalSpectralLocation
      (fun e => (freeSpectralMeasureLaw (μ u) t).real (Iic e)) (rank i)
    let m (u : Ω) (t e : ℝ) := freeSpectralMeasureStieltjes (μ u) t (e:ℂ)
    ∃ (Γ rates : Ω → Fin n → C(I,ℝ)), Measurable Γ ∧ Measurable rates ∧
      (∀ u t, Monotone (fun i => Γ u i t)) ∧
      ∀ u, CanonicalMixedBulkWindow (μ u) E R T t₀ c D b V B ρ₀ →
        (∀ i ∈ Icc lo hi, CanonicalMixedInnerAnchorData (μ u) E R T (rank i) (initial u i)) →
        ∀ i : Fin n, ∀ t : I,
          Γ u i t = γ u t.val (projIcc lo hi h i).val ∧
          (0 < t.val → rates u i t = (m u t.val (Γ u i t)).re) ∧
          HasDerivWithinAt (fun s => Γ u i (projIcc 0 T hT.le s)) (-(rates u i t)) I t.val := by
  classical
  intro I μ hProb γ m
  let S := Ioc (0:ℝ) T
  let H := Icc lo hi
  let J := Ioo (E-2*R) (E+2*R)
  let φ (u : (Ω × H) × X) := ψ (u.1.1,u.2)
  have hφ : Measurable φ := hψ.comp (by fun_prop)
  let ℓ (u : Ω × H) := rank u.2.val
  have hℓ : Measurable ℓ := (measurable_of_countable (fun i : H => rank i.val)).comp measurable_snd
  let G (u : Ω × H) (t : ℝ) := γ u.1 t u.2.val
  let M (u : Ω × H) := m u.1
  have hInc : Icc (E-R) (E+R) ⊆ J := by
    intro e he
    exact ⟨by linarith only [he.1,hR],by linarith only [he.2,hR]⟩
  choose Q hQ hExact using fun t : S => exists_measurable_spectralBulkCenter ν hφ t.property.1
    (mul_pos hc Real.pi_pos) hℓ (L := E-R) (U := E+R) (lower := E-2*R) (upper := E+2*R)
      (by linarith only [hR]) (by linarith only [hR]) (by linarith only [hR])
      (fun u => G u t.val) (fun u => M u t.val)
  let value (u : Ω × H) (t : ℝ) := if ht : t ∈ S then (Q ⟨t,ht⟩ u).1 else 0
  let rate (u : Ω × H) (t : ℝ) := if ht : t ∈ S then (Q ⟨t,ht⟩ u).2.re else 0
  have hValue (t : ℝ) (ht : t ∈ S) : Measurable (fun u => value u t) := by
    simpa only [value,dite_eq_left ht] using (hQ ⟨t,ht⟩).fst
  have hRate (t : ℝ) (ht : t ∈ S) : Measurable (fun u => rate u t) := by
    simpa only [rate,dite_eq_left ht,Function.comp_def] using Complex.continuous_re.measurable.comp (hQ ⟨t,ht⟩).snd
  obtain ⟨position,hPosition,hPositionExact⟩ :=
    exists_measurable_compactPath_of_positiveTime_values hT hValue
  obtain ⟨velocity,hVelocity,hVelocityExact⟩ :=
    exists_measurable_compactPath_of_positiveTime_values hT hRate
  obtain ⟨Γ,hΓ,hOrdered,hClamp⟩ := exists_measurable_pointwise_clampedReferencePath h hPosition
  let rates (u : Ω) (i : Fin n) := velocity (u,projIcc lo hi h i)
  have hRates : Measurable rates := Measurable.of_eval fun _ =>
    hVelocity.comp (measurable_id.prodMk measurable_const)
  refine ⟨Γ,rates,hΓ,hRates,hOrdered,?_⟩
  intro u hBulk hInner
  have hPair (i : H) (t : ℝ) (ht : t ∈ S) :
      Q ⟨t,ht⟩ (u,i) = (G (u,i) t,M (u,i) t (G (u,i) t)) := by
    obtain ⟨htMem,htRank⟩ := (hInner i.val i.property).rankIdentity t (Ioc_subset_Icc_self ht)
    have hC : ContinuousOn (M (u,i) t) J := hBulk.continuousBranch.comp'
      (continuous_const.prodMk continuous_id).continuousOn (fun e he => ⟨ht,he⟩)
    refine hExact ⟨t,ht⟩ (u,i) htMem hC (fun e he => ?_) ?_
    · have hB := hBulk.physical t ht e he
      exact ⟨(le_div_iff₀ Real.pi_pos).mp hB.1,hB.2.2.1⟩
    · exact ((hBulk.physical t ht _ (hInc htMem)).2.2.2).symm.trans htRank
  have hExactAt (i : H) (t : I) :
      position (u,i) t = G (u,i) t.val ∧
      (0 < t.val → velocity (u,i) t = (M (u,i) t.val (G (u,i) t.val)).re) ∧
      HasDerivWithinAt (G (u,i)) (-(velocity (u,i) t)) I t.val := by
    obtain ⟨hG,v,hv,hvPos,hvD⟩ := (hInner i.val i.property).velocity
    let g : C(I,ℝ) := ⟨fun t => G (u,i) t.val,continuousOn_iff_continuous_domRestrict.mp hG⟩
    let r : C(I,ℝ) := ⟨fun t => v t.val,continuousOn_iff_continuous_domRestrict.mp hv⟩
    have hX : position (u,i) = g := hPositionExact (u,i) g (fun s hs => by
      have hs' := show s.val ∈ S from ⟨hs,s.property.2⟩
      change G (u,i) s.val = value (u,i) s.val
      simp only [value,dite_eq_left hs',hPair i s.val hs'])
    have hR : velocity (u,i) = r := hVelocityExact (u,i) r (fun s hs => by
      have hs' := show s.val ∈ S from ⟨hs,s.property.2⟩
      change v s.val = rate (u,i) s.val
      simpa only [rate,dite_eq_left hs',hPair i s.val hs'] using hvPos s.val hs')
    rw [hX,hR]
    exact ⟨rfl,fun ht => hvPos t.val ⟨ht,t.property.2⟩,hvD t.val t.property⟩
  have hMono (t : I) : MonotoneOn (γ u t.val) H := by
    intro i hi j hj hij
    obtain ⟨hiPos,hiRank⟩ := (hInner i hi).rankIdentity t.val t.property
    obtain ⟨hjPos,hjRank⟩ := (hInner j hj).rankIdentity t.val t.property
    have hSpace := canonicalMixedBulkWindow_signed_classical_spacing (μ u) hR hc hD hBulk
      t.property hiPos hjPos hiRank hjRank (hRank hij)
    exact sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr (hRank hij)) hD.le).trans hSpace.1)
  have hPos := hClamp u (fun t => γ u t.val) hMono (fun i t => (hExactAt i t).1)
  intro i t
  let j := projIcc lo hi h i
  have hd : HasDerivWithinAt (G (u,j)) (-(rates u i t)) I t.val := (hExactAt j t).2.2
  refine ⟨hPos i t,?_,hd.congr_of_mem ?_ t.property⟩
  · intro ht
    rw [hPos i t]
    exact (hExactAt j t).2.1 ht
  · intro s hs
    rw [projIcc_of_mem _ hs]
    exact hPos i ⟨s,hs⟩

end LevyProbe
