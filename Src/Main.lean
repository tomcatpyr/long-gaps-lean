import Window
import Vaughan
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}

/-- Lemma 3, with the prime-counting input discharged. Only the scalar
    cancellation estimate of Lemma 2 is required in addition to parameter bounds. -/
theorem lemma_three (D : Type) [Fintype D] {q a : ℕ} (hq : 0 < q) (hcop : a.Coprime q)
    (cancel : Cancel q a) {α β γ c ρ : ℝ} (ha : 0 < α) (hab : α < β)
    (hbg : β ≤ γ) (hgc : γ ≤ c) (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∀ᶠ K : ℝ in atTop, ∀ n : D → ℕ, (∀ i, K^γ ≤ (n i:ℝ) ∧ (n i:ℝ) ≤ K^c) →
      K^α ≤ ((good q a α β ρ K n).card : ℝ) :=
  simultaneous D (lower_ap hq hcop) cancel ha hab hbg hgc hr hr'

open Ratio
theorem sun_common (D : Type) [Fintype D] (cancel : Cancel 4 3)
    {α β c : ℝ} (ha : 0 < α) (hab : α < β) (hbc : β ≤ c) :
    ∀ᶠ K : ℝ in atTop, ∀ n : D → ℕ, (∀ i, K^β ≤ (n i:ℝ) ∧ (n i:ℝ) ≤ K^c) →
      ∃ S : Finset ℕ, K^α ≤ (S.card:ℝ) ∧ ∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧
        K^α < (p:ℝ) ∧ (p:ℝ) < K^β ∧ ∀ i, p ∣ (n i).centralBinom ∧
          p ∣ catalan (n i) ∧ p ∣ oddMiddle (n i) :=
  three_sequences D lower_four cancel ha hab hbc

theorem sun_from_bounds (D : Type) [Fintype D] (bounds : Bounds 4 3)
    {α β c : ℝ} (ha : 0 < α) (hab : α < β) (hbc : β ≤ c) :
    ∀ᶠ K : ℝ in atTop, ∀ n : D → ℕ, (∀ i, K^β ≤ (n i:ℝ) ∧ (n i:ℝ) ≤ K^c) →
      ∃ S : Finset ℕ, K^α ≤ (S.card:ℝ) ∧ ∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧
        K^α < (p:ℝ) ∧ (p:ℝ) < K^β ∧ ∀ i, p ∣ (n i).centralBinom ∧
          p ∣ catalan (n i) ∧ p ∣ oddMiddle (n i) :=
  sun_common D (cancel_of_bounds bounds) ha hab hbc

end CommonPrime
