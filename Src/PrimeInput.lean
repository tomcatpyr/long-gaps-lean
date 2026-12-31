import Averages
import Scale
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}

open scoped Classical

def dyadic (q a : ℕ) (P : ℝ) : Finset ℕ :=
  (Finset.range (⌊2*P⌋₊ + 1)).filter fun p =>
    p.Prime ∧ p % q = a % q ∧ P < (p:ℝ) ∧ (p:ℝ) ≤ 2*P

theorem mem_dyadic {q a p : ℕ} {P : ℝ} :
    p ∈ dyadic q a P ↔ p.Prime ∧ p % q = a % q ∧ P < (p:ℝ) ∧ (p:ℝ) ≤ 2*P := by
  simp only [dyadic,Finset.mem_filter,Finset.mem_range_succ_iff]
  exact ⟨And.right,fun h => ⟨Nat.le_floor h.2.2.2,h⟩⟩

/-- The only prime-counting input. This is the lower half of a fixed-class
    prime number theorem on (P,2P], with no error term required. -/
def Lower (q a : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℝ in atTop,
    c * (P / Real.log P) ≤ ((dyadic q a P).card:ℝ)

/-- The scalar estimate of Lemma 2. There are no vectors or torus restrictions here. -/
def Cancel (q a : ℕ) : Prop :=
  ∀ ξ B : ℝ, 0 < ξ → 0 < B → ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop, ∀ w : ℤ,
    P^ξ ≤ |(w:ℝ)| / P → |(w:ℝ)| / P ≤ P^B →
    ‖∑ p ∈ dyadic q a P, wave ((w:ℝ) / p)‖ ≤ ε * (P / Real.log P)

variable {q a : ℕ}

theorem lower_power (lower : Lower q a) {τ : ℝ} (ht : τ < 1) :
    ∀ᶠ P : ℝ in atTop, P^τ ≤ ((dyadic q a P).card:ℝ) := by
  obtain ⟨c,hc,h⟩ := lower
  filter_upwards [eventually_gt_atTop (1:ℝ),h,
    (isLittleO_log_rpow_atTop (sub_pos.mpr ht)).bound hc] with P hP hcard hb
  have hp : 0 < P := zero_lt_one.trans hP
  have hl := Real.log_pos hP
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hl,
    abs_of_pos (by positivity : 0 < P^(1-τ))] at hb
  apply le_trans _ hcard
  rw [← mul_div_assoc,le_div_iff₀ hl]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ P^τ)).trans
  rw [mul_left_comm,← Real.rpow_add hp,add_sub_cancel,Real.rpow_one]

theorem cancel_avg (lower : Lower q a) (cancel : Cancel q a) {P : ι → ℝ}
    (hP : Tendsto P l atTop) (w : ι → ℤ) {ξ B : ℝ} (hx : 0 < ξ) (hb : 0 < B)
    (low : ∀ᶠ j in l, P j^ξ ≤ |(w j:ℝ)| / P j)
    (high : ∀ᶠ j in l, |(w j:ℝ)| / P j ≤ P j^B) :
    Tendsto (fun j => avg (dyadic q a (P j)) (fun p => wave ((w j:ℝ) / p))) l (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := lower
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hP.eventually (eventually_gt_atTop 1), hP.eventually h, low, high,
    hP.eventually (cancel ξ B hx hb (ε/2*c) (by positivity))] with j hj hh hl hu hs
  have hj' := zero_lt_one.trans hj
  have hlog := Real.log_pos hj
  have hpos : 0 < ((dyadic q a (P j)).card:ℝ) :=
    lt_of_lt_of_le (by positivity) hh
  rw [dist_zero_right, avg, norm_div, Complex.norm_natCast]
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [div_le_iff₀ hpos]
  apply (hs (w j) hl hu).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

def good (q a : ℕ) (α β ρ K : ℝ) (n : D → ℕ) : Finset ℕ :=
  (Finset.range (⌊K^β⌋₊ + 1)).filter fun p =>
    p.Prime ∧ p % q = a % q ∧ K^α < (p:ℝ) ∧ (p:ℝ) < K^β ∧
      ∀ i, 1-ρ < Int.fract ((n i:ℝ)/p) ∧ Int.fract ((n i:ℝ)/p) < 1

theorem mem_good {α β ρ K : ℝ} {n : D → ℕ} {p : ℕ} :
    p ∈ good q a α β ρ K n ↔
    p.Prime ∧ p % q = a % q ∧ K^α < (p:ℝ) ∧ (p:ℝ) < K^β ∧
      ∀ i, 1-ρ < Int.fract ((n i:ℝ)/p) ∧ Int.fract ((n i:ℝ)/p) < 1 := by
  simp only [good,Finset.mem_filter,Finset.mem_range_succ_iff]
  exact ⟨And.right,fun h => ⟨Nat.le_floor h.2.2.2.1.le,h⟩⟩

end CommonPrime
