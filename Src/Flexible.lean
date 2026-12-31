import Simultaneous
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}

open scoped Classical

/-- One prime simultaneously places each entry either below p, or near
    the upper end of its residue interval. No lower bound on the entries. -/
def flexibleSet (q a : ℕ) (α β ρ K : ℝ) (n : D → ℕ) : Finset ℕ :=
  (Finset.range (⌊K^β⌋₊ + 1)).filter fun p =>
    p.Prime ∧ p % q = a % q ∧ K^α < (p:ℝ) ∧ (p:ℝ) < K^β ∧
      ∀ i, n i < p ∨ 1-ρ < Int.fract ((n i:ℝ)/p)

theorem cut {U : Ultrafilter ι} {K : ι → ℝ} (hK : Tendsto K (U:Filter ι) atTop)
    (n : ι → D → ℕ) {α β : ℝ} (hab : α < β) :
    ∃ u v : ℝ, α < u ∧ u < v ∧ v ≤ β ∧ ∀ᶠ j in (U:Filter ι), ∀ i,
      (n j i:ℝ) ≤ K j^u ∨ K j^v ≤ (n j i:ℝ) := by
  obtain ⟨u,⟨hu,hu'⟩,hs⟩ := choose_scale U K (fun i j => (n j i:ℤ)) hab
  have each (i : D) : ∃ b : ℝ, u < b ∧ ∀ᶠ j in (U:Filter ι),
      (n j i:ℝ) ≤ K j^u ∨ K j^b ≤ (n j i:ℝ) := by
    rcases hs i with ⟨b,hb,h⟩|⟨b,hb,h⟩
    · refine ⟨β,hu',?_⟩
      filter_upwards [h,hK.eventually (eventually_ge_atTop 1)] with j hj hk
      rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)] at hj
      exact Or.inl (hj.trans (Real.rpow_le_rpow_of_exponent_le hk hb.le))
    · refine ⟨b,hb,?_⟩
      filter_upwards [h] with j hj
      rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)] at hj
      exact Or.inr hj.le
  choose b hb ht using each
  have near : ∀ᶠ v : ℝ in 𝓝[>] u, ∀ i, v < b i :=
    eventually_all.mpr fun i => (gt_mem_nhds (hb i)).filter_mono nhdsWithin_le_nhds
  have lo : ∀ᶠ v : ℝ in 𝓝[>] u, u < v := self_mem_nhdsWithin
  have hi : ∀ᶠ v : ℝ in 𝓝[>] u, v < β :=
    (gt_mem_nhds hu').filter_mono nhdsWithin_le_nhds
  obtain ⟨v,hv,hv',hvb⟩ := (lo.and (hi.and near)).exists
  refine ⟨u,v,hu,hv,hv'.le,?_⟩
  filter_upwards [eventually_all.mpr ht,hK.eventually (eventually_ge_atTop 1)] with j hj hk
  intro i
  exact (hj i).imp_right fun h => (Real.rpow_le_rpow_of_exponent_le hk (hvb i).le).trans h

theorem flexible (D : Type) [Fintype D] {q a : ℕ} (lower : Lower q a) (cancel : Cancel q a)
    {α β ρ : ℝ} (c : ℝ) (ha : 0 < α) (hab : α < β) (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∀ᶠ K : ℝ in atTop, ∀ n : D → ℕ, (∀ i, (n i:ℝ) ≤ K^c) →
      K^α ≤ ((flexibleSet q a α β ρ K n).card : ℝ) := by
  by_contra he
  have bad (t : ℝ) : ∃ K : ℝ, ∃ n : D → ℕ, t ≤ K ∧
      (∀ i, (n i:ℝ) ≤ K^c) ∧ ((flexibleSet q a α β ρ K n).card:ℝ) < K^α := by
    obtain ⟨k,hk,h⟩ := frequently_atTop.mp (not_eventually.mp he) t
    push_neg at h
    obtain ⟨n,hn,hf⟩ := h
    exact ⟨k,n,hk,hn,hf⟩
  choose K n hk hn hf using bad
  let U := Ultrafilter.of (atTop : Filter ℝ)
  have hK : Tendsto K (U:Filter ℝ) atTop :=
    (tendsto_atTop_mono hk tendsto_id).mono_left (Ultrafilter.of_le _)
  obtain ⟨u,v,hu,huv,hvb,hcut⟩ := cut hK n hab
  let C := max c (v+1)
  have hvc : v ≤ C := le_trans (by linarith : v ≤ v+1) (le_max_right _ _)
  have main := simultaneous D lower cancel (ha.trans hu) huv le_rfl hvc hr hr'
  obtain ⟨j,hj,hs,h⟩ := ((hK.eventually (eventually_ge_atTop 2)).and
    (hcut.and (hK.eventually main))).exists
  have hj' : 1 ≤ K j := by linarith
  have hj0 := zero_lt_one.trans_le hj'
  let m : D → ℕ := fun i => max (n j i) ⌈K j^v⌉₊
  have hm : ∀ i, K j^v ≤ (m i:ℝ) ∧ (m i:ℝ) ≤ K j^C := by
    intro i
    rw [show m i = _ from rfl, Nat.cast_max]
    refine ⟨le_max_of_le_right (Nat.le_ceil _),max_le ((hn j i).trans
      (Real.rpow_le_rpow_of_exponent_le hj' (le_max_left _ _))) ?_⟩
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hj' (le_max_right c (v+1)))
    rw [Real.rpow_add hj0,Real.rpow_one]
    have hx := Real.one_le_rpow hj' ((ha.trans hu).trans huv).le
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ K j^v)).le.trans
    nlinarith
  have sub : good q a u v ρ (K j) m ⊆ flexibleSet q a α β ρ (K j) (n j) := by
    intro p hp
    obtain ⟨hp',ha',hl,hh,hfrac⟩ := mem_good.mp hp
    have hhi := hh.trans_le (Real.rpow_le_rpow_of_exponent_le hj' hvb)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr (Nat.le_floor hhi.le),
      hp',ha',(Real.rpow_le_rpow_of_exponent_le hj' hu.le).trans_lt hl,hhi,?_⟩
    intro i
    rcases hs i with hi|hi
    · exact Or.inl (by exact_mod_cast hi.trans_lt hl)
    · have heq : m i = n j i := max_eq_left (Nat.ceil_le.mpr hi)
      exact Or.inr (by simpa only [heq] using (hfrac i).1)
  exact (not_le_of_gt (hf j)) ((Real.rpow_le_rpow_of_exponent_le hj' hu.le).trans
    ((h m hm).trans (Nat.cast_le.mpr (Finset.card_le_card sub))))

end CommonPrime
