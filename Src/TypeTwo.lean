import WeightedGram
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

open ArithmeticFunction
def high (U : ℕ) (f : AF) : AF := f - cutAt U f
def mobiusCoeff (U : ℕ) : AF := high U μ * ζ

theorem high_apply (U : ℕ) (f : AF) (i : ℕ) : high U f i = if U < i then f i else 0 := by
  change f i - (if i ≤ U then f i else 0) = _
  by_cases hi : i ≤ U
  · simp [hi,not_lt.mpr hi]
  · simp [hi,not_le.mp hi]

theorem mobius_small {U i : ℕ} (hi : i ≤ U) : mobiusCoeff U i = 0 := by
  rw [mobiusCoeff,ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro x hx
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hx)
  have h := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hi
  rw [high_apply,if_neg (not_lt.mpr h),zero_mul]

theorem mobius_size (U i : ℕ) : |mobiusCoeff U i| ≤ (i.divisors.card:ℝ) := by
  rw [mobiusCoeff,ArithmeticFunction.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have he : (∑ _x ∈ i.divisorsAntidiagonal, (1:ℝ)) = (i.divisors.card:ℝ) := by
    rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (1:ℝ))]
    simp
  rw [← he]
  apply sum_le_sum
  intro x hx
  have h2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
  rw [natCoe_apply,zeta_apply_ne h2.ne',Nat.cast_one,mul_one,high_apply]
  split
  · rw [intCoe_apply]
    exact_mod_cast (abs_moebius_le_one (n:=x.1))
  · simp

theorem long_expand {P : ℝ} (hp : 0 < P) (q a : ℕ) (w : ℤ) (f g : AF)
    (hf : ∀ i ≤ param P, f i = 0) (hg : ∀ m ≤ param P, g m = 0) :
    twisted q a P w (f*g) = ∑ m ∈ domain P, (g m:ℂ)*column q a P w f m := by
  rw [twisted_mul q a hp]
  symm
  unfold column
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_subset_zero_on_sdiff (filter_subset _ _) ?_ ?_
  · intro i hi
    obtain ⟨hd,hu⟩ := mem_sdiff.mp hi
    have hi' : i ≤ param P := not_lt.mp (fun h => hu (mem_filter.mpr ⟨hd,h⟩))
    simp [hf i hi']
  intro i _
  have he : (∑ m ∈ domain P, (g m:ℂ)*((f i:ℂ)*entry q a P w i m)) =
      ∑ m ∈ active q a P i, (g m:ℂ)*((f i:ℂ)*wave ((w:ℝ)/i/m)) := by
    symm
    refine sum_subset_zero_on_sdiff (fun _ hm => active_dom hm) ?_ ?_
    · intro m hm
      simp only [entry,if_neg (mem_sdiff.mp hm).2,mul_zero]
    · intro m hm
      rw [entry,if_pos hm]
  rw [he]
  apply sum_subset_zero_on_sdiff (filter_subset _ _)
  · intro m hm
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hm
    have hm' : m ≤ param P := not_lt.mp (fun h => ht (mem_filter.mpr ⟨hs,h⟩))
    rw [hg m hm',Complex.ofReal_zero,zero_mul,mul_zero]
  · intro m _
    ring

theorem typeII_bound {q : ℕ} (hq : 0 < q) (a : ℕ) :
    Negligible (component q a typeII) := by
  apply negligible_of_ctx hq
  intro P w Z h
  have hg (m : ℕ) (hm : m ≤ param P) : high (param P) Λ m = 0 := by
    rw [high_apply,if_neg (not_lt.mpr hm)]
  change ‖twisted q a P w (mobiusCoeff (param P)*high (param P) Λ)‖ ≤ _
  rw [long_expand h.pos q a w _ _ (fun _ hm => mobius_small hm) hg]
  apply h.bilinear
  · intro i hi
    exact (mobius_size _ _).trans (h.divs i hi)
  · intro m hm
    rw [high_apply]
    split
    · rw [abs_of_nonneg vonMangoldt_nonneg]
      exact vonMangoldt_le_log.trans (h.log_bound hm)
    · rw [abs_zero]; exact h.zpos.le

theorem all_bounds {q : ℕ} (hq : 0 < q) (a : ℕ) : Bounds q a :=
  ⟨typeIa_bound hq a,typeIb_bound hq a,typeII_bound hq a⟩

theorem reciprocal_primes {q : ℕ} (hq : 0 < q) (a : ℕ) : Cancel q a :=
  cancel_of_bounds (all_bounds hq a)

#print axioms typeII_bound
#print axioms reciprocal_primes

end Osc
end CommonPrime
