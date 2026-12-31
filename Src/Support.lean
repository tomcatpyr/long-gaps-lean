import Averages
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}

open scoped Classical

def hits (s : Finset ℕ) (x : ℕ → T D) (ρ : ℝ) :=
  s.filter (fun p => x p ∈ box D ρ)

omit [Fintype D] in
theorem finite_cover [l.NeBot] (s : ι → Finset ℕ) (x : ι → ℕ → T D)
    (hne : ∀ᶠ j in l, (s j).Nonempty)
    (test : ∀ y : T D, ∃ g : C(T D,ℝ), (∀ t, 0 ≤ g t) ∧ 1/2 < g y ∧
      Tendsto (fun j => avg (s j) (fun p => (g (x j p) : ℂ))) l (𝓝 0)) : False := by
  choose g hg hy ht using test
  let U (y : T D) := {t | 1/2 < g y t}
  obtain ⟨Y,hY⟩ := isCompact_univ.elim_finite_subcover U
    (fun y => isOpen_lt continuous_const (g y).continuous)
    (fun y _ => mem_iUnion.mpr ⟨y,hy y⟩)
  have hbound (t : T D) : 1/2 ≤ ∑ y ∈ Y, g y t := by
    obtain ⟨y,hm⟩ := mem_iUnion.mp (hY (mem_univ t))
    obtain ⟨hy',hh⟩ := mem_iUnion.mp hm
    exact (le_of_lt (show 1/2 < g y t from hh)).trans
      (Finset.single_le_sum (f:=fun y => g y t) (fun y _ => hg y t) hy')
  let a (y : T D) (j : ι) := (∑ p ∈ s j, g y (x j p)) / (s j).card
  have ha (y : T D) : Tendsto (a y) l (𝓝 0) := by
    have hc : Tendsto (fun j => (a y j : ℂ)) l (𝓝 0) := by
      simpa only [a, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, avg] using ht y
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp hc
  have hsum : Tendsto (fun j => ∑ y ∈ Y, a y j) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Y (fun y _ => ha y)
  obtain ⟨j,hj,h⟩ := (hne.and (hsum.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  apply (not_le_of_gt h)
  change 1/2 ≤ ∑ y ∈ Y, (∑ p ∈ s j, g y (x j p)) / ((s j).card : ℝ)
  rw [← Finset.sum_div,Finset.sum_comm,le_div_iff₀ (by exact_mod_cast hj.card_pos)]
  apply le_trans _ (Finset.sum_le_sum (s:=s j) fun p _ => hbound (x j p))
  simp [mul_comm]

/-- Nonvanishing in every open box containing a point annihilated by the slow modes. -/
theorem support [l.NeBot] (s : ι → Finset ℕ) (x : ι → ℕ → T D)
    (hne : ∀ᶠ j in l, (s j).Nonempty) (L : Set (D → ℤ))
    (slow : ∀ m ∈ L, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ p ∈ s j,
      ‖mFourier m (x j p) - 1‖ < ε)
    (fast : ∀ m ∉ L, Tendsto (fun j => avg (s j) (fun p => mFourier m (x j p))) l (𝓝 0))
    {ρ : ℝ} (z : T D) (hz : z ∈ box D ρ) (hz' : ∀ m ∈ L, mFourier m z = 1) :
    ¬ Tendsto (fun j => ((hits (s j) (x j) ρ).card:ℝ) / (s j).card) l (𝓝 0) := by
  intro hzero
  obtain ⟨f,hf0,hf1,hf⟩ := exists_continuous_zero_one_of_isClosed
    (box_open (D:=D) ρ).isClosed_compl (isClosed_singleton (x:=z)) (by simp [hz])
  let F : C(T D,ℂ) := ⟨fun t => (f t : ℂ), by fun_prop⟩
  have hF : Tendsto (fun j => avg (s j) (fun p => F (x j p))) l (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) hzero
    rw [avg,norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (norm_sum_le _ _).trans
    have hh (p : ℕ) : ‖F (x j p)‖ ≤ if x j p ∈ box D ρ then (1:ℝ) else 0 := by
      change ‖(f (x j p) : ℂ)‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf _).1]
      split
      · exact (hf _).2
      · rename_i hp; exact le_of_eq (hf0 (show x j p ∈ (box D ρ)ᶜ from hp))
    apply (Finset.sum_le_sum (s:=s j) (fun p _ => hh p)).trans
    rw [← Finset.sum_filter]
    simp [hits]
  apply finite_cover s x hne
  intro y
  by_cases hy : ∀ m ∈ L, mFourier m y = 1
  · have ho (m : D → ℤ) : mFourier m (z-y) = 1 ∨
        Tendsto (fun j => avg (s j) (fun p => mFourier m (x j p))) l (𝓝 0) := by
      by_cases hm : m ∈ L
      · left
        have hm' := char_translate m (z-y) y
        rw [sub_add_cancel, hz' m hm, hy m hm, mul_one] at hm'
        exact hm'.symm
      exact Or.inr (fast m hm)
    refine ⟨⟨fun t => f (t + (z-y)), by fun_prop⟩,fun t => (hf _).1,?_,?_⟩
    · have he : f z = 1 := hf1 (mem_singleton z)
      simp only [ContinuousMap.coe_mk, show y + (z-y) = z by rw [add_comm, sub_add_cancel], he]
      norm_num
    · simpa only [delta,sub_add_cancel,add_zero,F,ContinuousMap.coe_mk] using
        (translated s x (z-y) ho F).add hF
  · push_neg at hy
    obtain ⟨m,hm,hm'⟩ := hy
    let r := ‖mFourier m y - 1‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hm')
    refine ⟨⟨fun t => ‖mFourier m t - 1‖ / r, by fun_prop⟩,fun t => by
      simp only [ContinuousMap.coe_mk]; positivity,?_,?_⟩
    · change (1:ℝ)/2 < r/r
      rw [div_self hr.ne']; norm_num
    · apply avg_small
      intro ε he
      filter_upwards [slow m hm (ε*r) (by positivity)] with j hj
      intro p hp
      simp only [ContinuousMap.coe_mk,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ ‖mFourier m (x j p) - 1‖ / r by positivity)]
      exact (div_lt_iff₀ hr).mpr (hj p hp)

end CommonPrime
