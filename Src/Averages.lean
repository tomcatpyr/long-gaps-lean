import Geometry
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}

def avg (s : Finset ℕ) (f : ℕ → ℂ) : ℂ := (∑ p ∈ s, f p) / s.card

theorem avg_add (s : Finset ℕ) (f g : ℕ → ℂ) :
    avg s (fun p => f p + g p) = avg s f + avg s g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub (s : Finset ℕ) (f g : ℕ → ℂ) :
    avg s (fun p => f p - g p) = avg s f - avg s g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_mul (s : Finset ℕ) (f : ℕ → ℂ) (c : ℂ) :
    avg s (fun p => c * f p) = c * avg s f := by
  rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]

theorem norm_avg_le (s : Finset ℕ) (f : ℕ → ℂ) {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ p ∈ s, ‖f p‖ ≤ b) : ‖avg s f‖ ≤ b := by
  rw [avg, norm_div, Complex.norm_natCast]
  rcases s.eq_empty_or_nonempty with h|h
  · simpa [h] using hb
  apply (div_le_iff₀ (by exact_mod_cast h.card_pos : 0 < (s.card:ℝ))).mpr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hf).trans ?_)
  simp [mul_comm]

/-- A small uniform error at each sampled point gives a small average. -/
theorem avg_small (s : ι → Finset ℕ) (g : ι → ℕ → ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ p ∈ s j, ‖g j p‖ < ε) :
    Tendsto (fun j => avg (s j) (g j)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h (ε/2) (by positivity)] with j hj
  rw [dist_zero_right]
  exact lt_of_le_of_lt (norm_avg_le _ _ (by positivity : 0 ≤ ε/2)
    fun p hp => (hj p hp).le) (half_lt_self he)

def delta (s : Finset ℕ) (x : ℕ → T D) (y : T D) (f : C(T D,ℂ)) :=
  avg s (fun p => f (x p + y)) - avg s (fun p => f (x p))

theorem delta_span (s : ι → Finset ℕ) (x : ι → ℕ → T D) (y : T D)
    (osc : ∀ m : D → ℤ, mFourier m y = 1 ∨
       Tendsto (fun j => avg (s j) (fun p => mFourier m (x j p))) l (𝓝 0))
    (f : C(T D,ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range (mFourier (d:=D)))) :
    Tendsto (fun j => delta (s j) (x j) y f) l (𝓝 0) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m,rfl⟩ := hf
    have form (j : ι) : delta (s j) (x j) y (mFourier m) =
        (mFourier m y - 1) * avg (s j) (fun p => mFourier m (x j p)) := by
      unfold delta
      simp_rw [char_translate, mul_comm _ (mFourier m y)]
      rw [avg_mul, sub_mul, one_mul]
    simp_rw [form]
    rcases osc m with h|h
    · simp [h]; exact tendsto_const_nhds
    · simpa only [mul_zero] using h.const_mul (mFourier m y - 1)
  | zero => simp [delta]; exact tendsto_const_nhds
  | add f g _ _ hf hg =>
    have hh (j : ι) : delta (s j) (x j) y (f+g) =
        delta (s j) (x j) y f + delta (s j) (x j) y g := by
      simp only [delta, ContinuousMap.add_apply, avg_add]
      ring
    simp_rw [hh]
    simpa only [add_zero] using hf.add hg
  | smul c f _ hf =>
    simp only [delta, ContinuousMap.smul_apply, smul_eq_mul, avg_mul, ← mul_sub]
    simpa only [delta,mul_zero] using hf.const_mul c

omit [Fintype D] in
theorem delta_bound (s : Finset ℕ) (x : ℕ → T D) (y : T D) (f g : C(T D,ℂ)) :
    ‖delta s x y f - delta s x y g‖ ≤ 2 * ‖f-g‖ := by
  have b (w : ℕ → T D) :
      ‖avg s (fun p => f (w p)) - avg s (fun p => g (w p))‖ ≤ ‖f-g‖ := by
    rw [← avg_sub]
    exact norm_avg_le _ _ (norm_nonneg _) (fun p _ => (f-g).norm_coe_le_norm (w p))
  unfold delta
  rw [sub_sub_sub_comm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (b (fun p => x p + y)) (b x))

/-- The exact Fourier criterion for asymptotic translation invariance.
    There is no independence assumption on the coordinates. -/
theorem translated (s : ι → Finset ℕ) (x : ι → ℕ → T D) (y : T D)
    (osc : ∀ m : D → ℤ, mFourier m y = 1 ∨
       Tendsto (fun j => avg (s j) (fun p => mFourier m (x j p))) l (𝓝 0))
    (f : C(T D,ℂ)) :
    Tendsto (fun j => delta (s j) (x j) y f) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hcl : f ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d:=D)))) : Set C(T D,ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hcl (ε/4) (by positivity)
  rw [dist_eq_norm] at hd
  filter_upwards [Metric.tendsto_nhds.mp (delta_span s x y osc g hg) (ε/2) (by positivity)]
    with j hj
  have h := dist_triangle (delta (s j) (x j) y f) (delta (s j) (x j) y g) 0
  rw [dist_eq_norm (delta _ _ _ f) (delta _ _ _ g)] at h
  linarith [delta_bound (s j) (x j) y f g]

end CommonPrime
