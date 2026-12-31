import Window
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}

/-- The common divisor can be taken exponentially large in the block length.
    It is the product of distinct primes in (3N,4N), all 3 modulo 4. -/
theorem exponential_divisor :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ p%4=3 ∧ 3*N < p ∧ p < 4*N) ∧
      Real.exp ((N:ℝ)/16) ≤ ((∏ p ∈ S, p : ℕ):ℝ) ∧
      ∀ n : ℕ, 2*N ≤ n → n < 3*N →
        (∏ p ∈ S, p) ∣ n.centralBinom ∧ (∏ p ∈ S, p) ∣ catalan n ∧
        (∏ p ∈ S, p) ∣ Ratio.oddMiddle n ∧
        ∀ d : ℕ, 2 ≤ d → (∏ p ∈ S, p) ∣ Ratio.multi d n := by
  filter_upwards [consecutive,eventually_gt_atTop 1] with N h hN
  obtain ⟨S,hsize,hs⟩ := h
  refine ⟨S,?_,?_,?_⟩
  · intro p hp
    obtain ⟨h1,h2,h3,h4,_⟩ := hs p hp
    exact ⟨h1,h2,h3,h4⟩
  · have hn : (1:ℝ) < N := by exact_mod_cast hN
    have hl := Real.log_pos hn
    have hp (p : ℕ) (hm : p ∈ S) : (0:ℝ) < p := by exact_mod_cast (hs p hm).1.pos
    rw [Nat.cast_prod,← Real.exp_log (Finset.prod_pos hp),Real.exp_le_exp,
        Real.log_prod S _ (fun p hm => (hp p hm).ne')]
    have hsum : (S.card:ℝ) * Real.log N ≤ ∑ p ∈ S, Real.log p := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hm
      have hh := (hs p hm).2.2.1
      exact Real.log_le_log (zero_lt_one.trans hn) (by exact_mod_cast (show N ≤ p by omega))
    rw [div_le_iff₀ (by positivity)] at hsize
    linarith
  · have hd (b : ℕ) (hb : ∀ p ∈ S, p ∣ b) : (∏ p ∈ S, p) ∣ b := by
      refine Finset.prod_dvd_of_isRelPrime (s:=fun p => p) ?_ hb
      intro p hp r hr hne
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hs p hp).1 (hs r hr).1).mpr hne)
    intro n hlo hhi
    have hx (p : ℕ) (hp : p ∈ S) := (hs p hp).2.2.2.2 n hlo hhi
    exact ⟨hd _ (fun p hp => (hx p hp).1),hd _ (fun p hp => (hx p hp).2.1),
      hd _ (fun p hp => (hx p hp).2.2.1),fun d h2 => hd _ (fun p hp => (hx p hp).2.2.2 d h2)⟩

#print axioms exponential_divisor
end CommonPrime
