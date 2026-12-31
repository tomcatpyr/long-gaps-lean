import Support
import PrimeInput
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}

variable {q a : ℕ} {α β γ c ρ θ : ℝ} {K : ι → ℝ}

def sample (n : D → ℕ) (p : ℕ) : T D := proj fun i => (n i:ℝ) / p

theorem char_sample (m : D → ℤ) (n : D → ℕ) (p : ℕ) :
    mFourier m (sample n p) = wave ((freq m n:ℝ)/p) := by
  rw [sample, char_proj, dot_div]

theorem slow_sample (hK : Tendsto K l atTop) (n : ι → D → ℕ) (m : D → ℤ)
    (h : Small l K (fun j => freq m (n j)) θ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ p ∈ dyadic q a (K j^θ),
      ‖mFourier m (sample (n j) p) - 1‖ < ε := by
  intro ε he
  obtain ⟨δ,hd,hw⟩ := Metric.continuousAt_iff.mp
    (wave_continuous.continuousAt (x:=(0:ℝ))) ε he
  filter_upwards [Metric.tendsto_nhds.mp (small_limit hK h) δ hd,
    hK.eventually (eventually_gt_atTop 0)] with j hj hk
  intro p hp
  have hP : 0 < K j^θ := by positivity
  have hle := (mem_dyadic.mp hp).2.2.1
  rw [char_sample,← wave_zero,← dist_eq_norm]
  apply hw
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (hP.trans hle)]
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hP] at hj
  exact (div_le_div_of_nonneg_left (abs_nonneg _) hP hle.le).trans_lt hj

theorem fast_sample (lower : Lower q a) (cancel : Cancel q a)
    (hK : Tendsto K l atTop) (ht : 0 < θ) (hc : 0 < c)
    (n : ι → D → ℕ) (hn : ∀ᶠ j in l, ∀ i, (n j i:ℝ) ≤ K j^c)
    (m : D → ℤ) (h : Big l K (fun j => freq m (n j)) θ) :
    Tendsto (fun j => avg (dyadic q a (K j^θ))
      (fun p => mFourier m (sample (n j) p))) l (𝓝 0) := by
  obtain ⟨ξ,hx,hl⟩ := big_lower hK ht h
  simp only [char_sample]
  exact cancel_avg lower cancel ((tendsto_rpow_atTop ht).comp hK)
    (fun j => freq m (n j)) hx (by positivity : 0 < (c+1)/θ) hl (freq_upper hK ht n hn m)

theorem many_hits [l.NeBot] (lower : Lower q a) (cancel : Cancel q a)
    (hK : Tendsto K l atTop) (ht : 0 < θ) (htg : θ ≤ γ) (hc : 0 < c)
    (hr : 0 < ρ) (n : ι → D → ℕ)
    (hn : ∀ᶠ j in l, ∀ i, K j^γ ≤ (n j i:ℝ) ∧ (n j i:ℝ) ≤ K j^c)
    (split : ∀ m, Small l K (fun j => freq m (n j)) θ ∨ Big l K (fun j => freq m (n j)) θ) :
    ¬ Tendsto (fun j => ((hits (dyadic q a (K j^θ)) (sample (n j)) ρ).card:ℝ) /
      (dyadic q a (K j^θ)).card) l (𝓝 0) := by
  let L : Set (D → ℤ) := {m | Small l K (fun j => freq m (n j)) θ}
  let u (j : ι) (i : D) := (n j i:ℝ) / K j^θ
  have large : ∀ᶠ j in l, ∀ i, 1 ≤ u j i := by
    filter_upwards [hn,hK.eventually (eventually_ge_atTop 1)] with j hj hk
    have hk' := zero_lt_one.trans_le hk
    intro i
    exact (one_le_div (by positivity : 0 < K j^θ)).mpr
      ((Real.rpow_le_rpow_of_exponent_le hk htg).trans (hj i).1)
  have slow (m) (hm : m ∈ L) : Tendsto (fun j => dot m (u j)) l (𝓝 0) := by
    simp only [u,dot_div]
    exact small_limit hK hm
  obtain ⟨v,hv,hv'⟩ := positive_kernel L u large slow
  obtain ⟨z,hz,hz'⟩ := positive_point hr v hv hv'
  refine support (fun j => dyadic q a (K j^θ)) (fun j => sample (n j)) ?_ L
    (fun m hm => slow_sample hK n m hm) ?_ z hz hz'
  · filter_upwards [((tendsto_rpow_atTop ht).comp hK).eventually (lower_power lower
      (by norm_num : (0:ℝ) < 1))] with j hj
    simp only [Function.comp_apply,Real.rpow_zero] at hj
    exact Finset.card_pos.mp (by exact_mod_cast (zero_lt_one.trans_le hj))
  · intro m hm
    exact fast_sample lower cancel hK ht hc n
      (hn.mono fun _ h i => (h i).2) m ((split m).resolve_left hm)

theorem few_hits (lower : Lower q a) (hK : Tendsto K l atTop) (ht : 0 < θ)
    (hat : α < θ) (htb : θ < β) (hr : ρ ≤ 1) (n : ι → D → ℕ)
    (hf : ∀ᶠ j in l, ((good q a α β ρ (K j) (n j)).card:ℝ) < K j^α) :
    Tendsto (fun j => ((hits (dyadic q a (K j^θ)) (sample (n j)) ρ).card:ℝ) /
      (dyadic q a (K j^θ)).card) l (𝓝 0) := by
  classical
  obtain ⟨τ,ha,hτ⟩ := exists_between ((div_lt_one ht).mpr hat)
  have hat' : α < θ*τ := by rw [mul_comm]; exact (div_lt_iff₀ ht).mp ha
  refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_ (power_ratio hK hat')
  filter_upwards [hK.eventually (eventually_ge_atTop 1),hf,
    (power_ratio hK htb).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    ((tendsto_rpow_atTop ht).comp hK).eventually (lower_power lower hτ)] with j hk hj h2 hs
  have hp := zero_lt_one.trans_le hk
  have hhi : 2 * K j^θ < K j^β := by
    rw [div_lt_iff₀ (by positivity : 0 < K j^β)] at h2
    linarith
  have hsub : hits (dyadic q a (K j^θ)) (sample (n j)) ρ ⊆ good q a α β ρ (K j) (n j) := by
    intro p h
    obtain ⟨hm,hx⟩ := Finset.mem_filter.mp h
    obtain ⟨hpr,hq,hl,hu⟩ := mem_dyadic.mp hm
    exact mem_good.mpr ⟨hpr,hq,(Real.rpow_le_rpow_of_exponent_le hk hat.le).trans_lt hl,
      hu.trans_lt hhi,(mem_box_iff hr _).mp hx⟩
  simp only [Function.comp_apply] at hs
  rw [Real.rpow_mul hp.le]
  apply div_le_div₀ (by positivity) _ (by positivity) hs
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hj.le

/-- Uniform in *all* admissible vectors, with K real. Even the endpoint γ = β
    is allowed. The two scalar hypotheses are explicit theorem arguments. -/
theorem simultaneous (D : Type) [Fintype D] (lower : Lower q a) (cancel : Cancel q a)
    (ha : 0 < α) (hab : α < β) (hbg : β ≤ γ) (hgc : γ ≤ c)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∀ᶠ K : ℝ in atTop, ∀ n : D → ℕ, (∀ i, K^γ ≤ (n i:ℝ) ∧ (n i:ℝ) ≤ K^c) →
      K^α ≤ ((good q a α β ρ K n).card : ℝ) := by
  classical
  by_contra he
  have bad (t : ℝ) : ∃ K : ℝ, ∃ n : D → ℕ, t ≤ K ∧
      (∀ i, K^γ ≤ (n i:ℝ) ∧ (n i:ℝ) ≤ K^c) ∧
      ((good q a α β ρ K n).card:ℝ) < K^α := by
    obtain ⟨k,hk,h⟩ := frequently_atTop.mp (not_eventually.mp he) t
    push_neg at h
    obtain ⟨n,hn,hf⟩ := h
    exact ⟨k,n,hk,hn,hf⟩
  choose K n hk hn hf using bad
  let U := Ultrafilter.of (atTop : Filter ℝ)
  have hK : Tendsto K (U:Filter ℝ) atTop :=
    (tendsto_atTop_mono hk tendsto_id).mono_left (Ultrafilter.of_le _)
  obtain ⟨θ,⟨hat,htb⟩,split⟩ := choose_scale U K
    (fun m j => freq m (n j)) hab
  have ht := ha.trans hat
  have hc := ((ha.trans hab).trans_le hbg).trans_le hgc
  exact many_hits lower cancel hK ht (htb.le.trans hbg) hc hr n
    (Eventually.of_forall hn) split (few_hits lower hK ht hat htb hr' n (Eventually.of_forall hf))

end CommonPrime
