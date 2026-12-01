module

public import Gaussian.ClampedMixedQuantilePath
public import Gaussian.LSYMixedGridScaleBudgets

/-! The central mixed cutoff separates the pole windows from the exterior particles. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- A fixed fractional bulk radius still contains the initial variance
scale and the much smaller endpoint rigidity discrepancy. -/
theorem eventually_lsy_mixed_fractional_radius
    {σ τ κ A ω₀ ξ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hκ : 0 < κ) (_hA : 0 ≤ A)
    (hξ : 2*ξ < ω₀+1) :
    ∀ᶠ n : ℕ in atTop, ∀ G t₀ : ℝ, 0 < G →
      τ*(n : ℝ)^(ω₀-1) ≤ t₀ → t₀ ≤ (n : ℝ)^(-σ)*G^2 →
      t₀ ≤ (κ*G)^2 ∧ A*(n : ℝ)^(ξ-1) ≤ κ*G := by
  let η := (ω₀-1)/2
  let e := η-(ξ-1)
  have he : 0 < e := by dsimp only [e,η]; linarith only [hξ]
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall := ((tendsto_rpow_neg_atTop hσ).comp hCast).eventually_le_const (sq_pos_of_pos hκ)
  have hTime := ((tendsto_rpow_neg_atTop he).comp hCast).const_mul A
  rw [mul_zero] at hTime
  have hErr := hTime.eventually_le_const (mul_pos hκ (Real.sqrt_pos.mpr hτ))
  filter_upwards [eventually_ge_atTop (1 : ℕ),hSmall,hErr] with n hn hSmall hErr
  intro G t₀ hG hT hTop
  let N := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hPower : N^(-σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hσ.le)
  have hTop' : t₀ ≤ G^2 := by
    simpa only [one_mul] using hTop.trans (mul_le_mul_of_nonneg_right hPower (sq_nonneg G))
  have hGpow : Real.sqrt τ*N^η ≤ G := by
    apply (sq_le_sq₀ (by positivity) hG.le).mp
    rw [mul_pow,Real.sq_sqrt hτ.le,← Real.rpow_mul_natCast hN.le]
    rw [show η*(2 : ℕ)=ω₀-1 by dsimp only [η]; push_cast; ring]
    exact hT.trans hTop'
  have hErr' : A*N^(-e) ≤ κ*Real.sqrt τ := hErr
  have hFirst : t₀ ≤ (κ*G)^2 := hTop.trans
    ((mul_le_mul_of_nonneg_right hSmall (sq_nonneg G)).trans_eq (by ring))
  refine ⟨hFirst,?_⟩
  calc
    A*N^(ξ-1) = (A*N^(-e))*N^η := by
      rw [mul_assoc,← Real.rpow_add hN,show -e+η=ξ-1 by unfold e; ring]
    _ ≤ (κ*Real.sqrt τ)*N^η :=
      mul_le_mul_of_nonneg_right hErr' (Real.rpow_nonneg hN.le _)
    _ ≤ κ*G := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGpow hκ.le

/-- The symmetric cutoff from the two initial quantiles gives one common
interior physical region for all interpolation parameters. On the good
endpoint events, the ordered exterior particles remain separate from
both the initial pole cores and the later subordinate arguments. -/
theorem lsy_mixed_initial_cutoff_physical_geometry
    {n : ℕ} {lo hi : Fin n} (h : lo ≤ hi) {f g : ℝ → ℝ} {a R T t₀ : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hR : 0 < R) (hTime : Real.sqrt T < R/4)
    (ht₀R : t₀ ≤ R)
    (hFL : f lo ≤ -(8*R)) (hGL : g lo ≤ -(8*R))
    (hFU : 8*R ≤ f hi) (hGU : 8*R ≤ g hi)
    {particles : Fin n → ℝ} (hOrder : Monotone particles) :
    let hℝ : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h
    let ψ := clampedCentralLabel (lo : ℝ) (hi : ℝ) hℝ
      (affineSpectralPosition f (fun x => g x-f x) a)
    |particles lo-ψ lo| ≤ R → |particles hi-ψ hi| ≤ R →
    (∀ i < lo, particles i < -R) ∧ (∀ i > hi, R < particles i) ∧
    (∀ e ∈ Ioo (-2*R) (2*R),
      ψ lo+Real.sqrt T+R ≤ e ∧ e+Real.sqrt T+R ≤ ψ hi) ∧
    ∀ E : ℝ, |E| ≤ 2*R+Real.sqrt T →
      Icc (E-t₀) (E+t₀) ⊆ Ioo (ψ lo) (ψ hi) ∧
      ∀ i : Fin n, i ∉ Icc lo hi → particles i ∉ Icc (E-t₀) (E+t₀) := by
  intro hℝ ψ hPL hPU
  have ha := sub_nonneg.mpr ha₁
  have hFmix (x : ℝ) (hx : x ∈ Icc (lo : ℝ) (hi : ℝ)) :
      ψ x = (1-a)*f x+a*g x := by
    unfold ψ
    rw [clampedCentralLabel_eq_of_mem hℝ _ hx]
    unfold affineSpectralPosition
    ring
  have hL : ψ lo ≤ -(8*R) := by
    rw [hFmix _ (left_mem_Icc.mpr hℝ)]
    have hf := mul_le_mul_of_nonneg_left hFL ha
    have hg := mul_le_mul_of_nonneg_left hGL ha₀
    linarith only [hf,hg]
  have hU : 8*R ≤ ψ hi := by
    rw [hFmix _ (right_mem_Icc.mpr hℝ)]
    have hf := mul_le_mul_of_nonneg_left hFU ha
    have hg := mul_le_mul_of_nonneg_left hGU ha₀
    linarith only [hf,hg]
  have hL' (i : Fin n) (hi : i < lo) : particles i ≤ -(7*R) := by
    have := hOrder hi.le
    linarith only [this,(abs_le.mp hPL).2,hL]
  have hU' (i : Fin n) (hj : hi < i) : 7*R ≤ particles i := by
    have := hOrder hj.le
    linarith only [this,(abs_le.mp hPU).1,hU]
  refine ⟨fun i hi => (hL' i hi).trans_lt (by linarith only [hR]),
    fun i hi => (by linarith only [hR] : R < 7*R).trans_le (hU' i hi),?_,?_⟩
  · intro e he
    exact ⟨by linarith only [he.1,hL,hTime,hR],by linarith only [he.2,hU,hTime,hR]⟩
  · intro E hE
    have hE' := abs_le.mp hE
    refine ⟨?_,?_⟩
    · intro v hv
      exact ⟨by linarith only [hE'.1,hv.1,hL,hTime,hR,ht₀R],
        by linarith only [hE'.2,hv.2,hU,hTime,hR,ht₀R]⟩
    · intro i hOutside hIn
      by_cases hil : i < lo
      · linarith only [hE'.1,hIn.1,hL' i hil,hTime,hR,ht₀R]
      · have hir : hi < i := lt_of_not_ge fun hle => hOutside ⟨le_of_not_gt hil,hle⟩
        linarith only [hE'.2,hIn.2,hU' i hir,hTime,hR,ht₀R]

end LevyProbe
