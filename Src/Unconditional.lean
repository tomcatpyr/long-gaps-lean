import Main
import Product
import TypeTwo
open Filter
open scoped Topology
noncomputable section
namespace CommonPrime

/-- Lemma 2 in the form actually used in the multidimensional argument. -/
theorem prime_reciprocal {q : ℕ} (hq : 0 < q) (a : ℕ)
    (ξ B : ℝ) (hξ : 0 < ξ) (hB : 0 < B) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, ∀ w : ℤ,
      P^ξ ≤ |(w:ℝ)| / P → |(w:ℝ)| / P ≤ P^B →
      ‖∑ p ∈ dyadic q a P, wave ((w:ℝ)/p)‖ ≤ ε * (P / Real.log P) :=
  Osc.reciprocal_primes hq a ξ B hξ hB ε he

/-- Lemma 3 with the count and membership conditions fully expanded. -/
theorem simultaneous_primes (D : Type) [Fintype D] {q a : ℕ} (hq : 0 < q) (hcop : a.Coprime q)
    {α β γ c ρ : ℝ} (ha : 0 < α) (hab : α < β)
    (hbg : β ≤ γ) (hgc : γ ≤ c) (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∀ᶠ K : ℝ in atTop, ∀ n : D → ℕ, (∀ i, K^γ ≤ (n i:ℝ) ∧ (n i:ℝ) ≤ K^c) →
      ∃ S : Finset ℕ, K^α ≤ (S.card:ℝ) ∧ ∀ p ∈ S,
        p.Prime ∧ p % q = a % q ∧ K^α < (p:ℝ) ∧ (p:ℝ) < K^β ∧
        ∀ i, 1-ρ < Int.fract ((n i:ℝ)/p) ∧ Int.fract ((n i:ℝ)/p) < 1 := by
  filter_upwards [lemma_three D hq hcop (Osc.reciprocal_primes hq a)
    ha hab hbg hgc hr hr'] with K hK
  intro n hn
  exact ⟨good q a α β ρ K n,hK n hn,fun _ hp => mem_good.mp hp⟩

open Ratio
/-- No scalar or counting hypotheses. Indices can coincide or depend on one another. -/
theorem sun_unconditional (D : Type) [Fintype D]
    {α β c : ℝ} (ha : 0 < α) (hab : α < β) (hbc : β ≤ c) :
    ∀ᶠ K : ℝ in atTop, ∀ n : D → ℕ, (∀ i, K^β ≤ (n i:ℝ) ∧ (n i:ℝ) ≤ K^c) →
      ∃ S : Finset ℕ, K^α ≤ (S.card:ℝ) ∧ ∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧
        K^α < (p:ℝ) ∧ (p:ℝ) < K^β ∧ ∀ i, p ∣ (n i).centralBinom ∧
          p ∣ catalan (n i) ∧ p ∣ oddMiddle (n i) :=
  sun_from_bounds D (Osc.all_bounds (by decide) 3) ha hab hbc

theorem mixed_unconditional (D : Type) [Fintype D] {q a : ℕ} (hq : 0 < q) (hcop : a.Coprime q)
    {α β c : ℝ} (ha : 0 < α) (hab : α < β) (hc : 0 < c) :
    ∀ᶠ K : ℝ in atTop, ∀ n k : D → ℕ,
      (∀ i, 0 < k i ∧ ((k i*n i:ℕ):ℝ) ≤ K^c) →
      ∃ S : Finset ℕ, K^α ≤ (S.card:ℝ) ∧ ∀ p ∈ S,
        p.Prime ∧ p % q = a % q ∧ K^α < (p:ℝ) ∧ (p:ℝ) < K^β ∧ ∀ i,
        (p ≤ n i → p ∣ (n i).centralBinom ∧ p ∣ catalan (n i) ∧
          p ∣ oddMiddle (n i) ∧ p ∣ fuss (k i) (n i)) ∧
        (∀ d : ℕ, 2 ≤ d → p ≤ d*n i → p ∣ multi d (n i)) :=
  common_divisors D (lower_ap hq hcop) (Osc.reciprocal_primes hq a) ha hab hc

#print axioms simultaneous_primes
#print axioms sun_unconditional
#print axioms mixed_unconditional
end CommonPrime
