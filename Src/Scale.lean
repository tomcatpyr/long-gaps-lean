import Geometry
import Mathlib.Topology.Algebra.Module.Cardinality
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}

def Small (l : Filter ι) (K : ι → ℝ) (w : ι → ℤ) (θ : ℝ) : Prop :=
  ∃ b : ℝ, b < θ ∧ ∀ᶠ j in l, |(w j:ℝ)| ≤ (K j)^b

def Big (l : Filter ι) (K : ι → ℝ) (w : ι → ℤ) (θ : ℝ) : Prop :=
  ∃ b : ℝ, θ < b ∧ ∀ᶠ j in l, (K j)^b < |(w j:ℝ)|

/-- For each integer frequency at most one scale is exceptional. -/
theorem choose_scale {M : Type} [Countable M] (U : Ultrafilter ι) (K : ι → ℝ)
    (w : M → ι → ℤ) {α β : ℝ} (hab : α < β) :
    ∃ θ ∈ Ioo α β, ∀ m, Small U K (w m) θ ∨ Big U K (w m) θ := by
  let bad (m : M) := {θ | ¬ (Small U K (w m) θ ∨ Big U K (w m) θ)}
  have singleton (m : M) : (bad m).Subsingleton := by
    have aux {a b : ℝ} (ha : a ∈ bad m) (hb : b ∈ bad m) (hlt : a < b) : False := by
      obtain ⟨c,hac,hcb⟩ := exists_between hlt
      have he : ∀ᶠ j in (U:Filter ι), |(w m j:ℝ)| ≤ (K j)^c ∨ (K j)^c < |(w m j:ℝ)| :=
        Eventually.of_forall fun j => le_or_gt _ _
      rcases Ultrafilter.eventually_or.mp he with h|h
      · exact hb (Or.inl ⟨c,hcb,h⟩)
      exact ha (Or.inr ⟨c,hac,h⟩)
    intro a ha b hb
    exact le_antisymm (le_of_not_gt (aux hb ha)) (le_of_not_gt (aux ha hb))
  have hc := Set.countable_iUnion (fun m => (singleton m).countable)
  obtain ⟨θ,hθ,hout⟩ := (hc.dense_compl ℝ).inter_open_nonempty (Ioo α β)
    isOpen_Ioo (nonempty_Ioo.mpr hab)
  refine ⟨θ,?_,?_⟩
  · exact hθ
  intro m
  by_contra h
  exact hout (mem_iUnion.mpr ⟨m,h⟩)

variable {K : ι → ℝ} {w : ι → ℤ} {θ : ℝ}
theorem power_ratio (hK : Tendsto K l atTop) {a b : ℝ} (hab : a < b) :
    Tendsto (fun j => K j ^ a / K j ^ b) l (𝓝 0) := by
  apply ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp hK).congr'
  filter_upwards [hK.eventually (eventually_gt_atTop 0)] with j hj
  simp only [Function.comp_apply,neg_sub,Real.rpow_sub hj]

theorem small_limit (hK : Tendsto K l atTop) (h : Small l K w θ) :
    Tendsto (fun j => (w j:ℝ) / K j^θ) l (𝓝 0) := by
  obtain ⟨b,hb,hw⟩ := h
  refine squeeze_zero_norm' ?_ (power_ratio hK hb)
  filter_upwards [hK.eventually (eventually_gt_atTop 0),hw] with j hj h
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < K j^θ)]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem big_lower (hK : Tendsto K l atTop) (ht : 0 < θ) (h : Big l K w θ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ j in l, (K j^θ)^ξ ≤ |(w j:ℝ)| / K j^θ := by
  obtain ⟨b,hb,hw⟩ := h
  refine ⟨(b-θ)/θ,div_pos (sub_pos.mpr hb) ht,?_⟩
  filter_upwards [hK.eventually (eventually_gt_atTop 0),hw] with j hj h
  rw [← Real.rpow_mul hj.le,mul_div_cancel₀ _ ht.ne',Real.rpow_sub hj]
  exact div_le_div_of_nonneg_right h.le (by positivity)

def freq (m : D → ℤ) (n : D → ℕ) : ℤ := ∑ i, m i * (n i:ℤ)

theorem dot_div (m : D → ℤ) (n : D → ℕ) (p : ℝ) :
    dot m (fun i => (n i:ℝ)/p) = (freq m n:ℝ)/p := by
  simp only [dot,freq,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.sum_div,mul_div_assoc]

theorem freq_upper (hK : Tendsto K l atTop) (ht : 0 < θ) {c : ℝ}
    (n : ι → D → ℕ) (hn : ∀ᶠ j in l, ∀ i, (n j i:ℝ) ≤ K j^c) (m : D → ℤ) :
    ∀ᶠ j in l, |(freq m (n j):ℝ)| / K j^θ ≤ (K j^θ)^((c+1)/θ) := by
  filter_upwards [hK.eventually (eventually_ge_atTop 1),
    hK.eventually (eventually_ge_atTop (∑ i, |(m i:ℝ)|)), hn] with j hj hm h
  have hp : 0 < K j := zero_lt_one.trans_le hj
  rw [← Real.rpow_mul hp.le,mul_div_cancel₀ _ ht.ne',Real.rpow_add hp,Real.rpow_one]
  apply (div_le_self (abs_nonneg _) (Real.one_le_rpow hj ht.le)).trans
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ K j^c))
  simp only [freq,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (n j i) : (0:ℝ) ≤ _)]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

end CommonPrime
