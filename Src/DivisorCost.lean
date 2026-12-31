import MonotoneSum
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

theorem exponent_bound {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ e : ℕ, (e:ℝ)+1 ≤ C*((2:ℝ)^d)^e := by
  have hr := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_pow_const_div_const_pow_of_one_lt 1 hr).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  have hn := Nat.cast_nonneg N (α:=ℝ)
  refine ⟨N+2,by linarith,?_⟩
  intro e
  have he := one_le_pow₀ (n:=e) hr.le
  rcases lt_or_ge e N with h|h
  · exact le_trans (by linarith [(Nat.cast_lt (α:=ℝ)).mpr h] : (e:ℝ)+1 ≤ N+2)
      (le_mul_of_one_le_right (by positivity) he)
  · have hx := hN e h
    rw [pow_one,div_lt_iff₀ (by positivity)] at hx
    exact le_trans (by linarith : (e:ℝ)+1 ≤ 2*((2:ℝ)^d)^e)
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem divisor_constant {d : ℝ} (hd : 0 < d) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ D*(n:ℝ)^d := by
  obtain ⟨C,hc,h⟩ := exponent_bound hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2))
  have hc0 := zero_lt_one.trans_le hc
  refine ⟨C^N,by positivity,?_⟩
  intro n hn
  have hb (p : ℕ) (hp : p ∈ n.primeFactors) : (n.factorization p:ℝ)+1 ≤
      (if p < N then C else 1)*((p:ℝ)^n.factorization p)^d := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
    rw [← Real.rpow_natCast_mul (by positivity),mul_comm (↑(n.factorization p):ℝ) d,
      Real.rpow_mul_natCast (by positivity)]
    split
    · apply (h _).trans
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hd.le) _) hc0.le
    · rename_i hge
      rw [one_mul]
      exact le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=n.factorization p) :
        n.factorization p + 1 ≤ 2^n.factorization p) :
        (n.factorization p:ℝ)+1 ≤ (2:ℝ)^n.factorization p)
        (pow_le_pow_left₀ (by norm_num) (hN p (not_lt.mp hge)) _)
  have he : (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) = n := by
    have eq := Nat.factorization_prod_pow_eq_self hn.ne'
    rw [Finsupp.prod,Nat.support_factorization] at eq
    exact_mod_cast eq
  rw [Nat.card_divisors hn.ne',Nat.cast_prod]
  simp only [Nat.cast_add,Nat.cast_one]
  apply (Finset.prod_le_prod (fun _ _ => by positivity) hb).trans
  rw [Finset.prod_mul_distrib,Real.finset_prod_rpow _ _ (fun _ _ => by positivity),he]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← prod_filter,prod_const]
  apply pow_le_pow_right₀ hc
  rw [← card_range N]
  apply card_le_card
  intro p hp
  exact mem_range.mpr (by simpa only [card_range] using (mem_filter.mp hp).2)

theorem divisor_uniform {d : ℝ} (hd : 0 < d) :
    ∀ᶠ P : ℝ in atTop, ∀ n ∈ domain P, (n.divisors.card:ℝ) ≤ P^d := by
  obtain ⟨D,hD,h⟩ := divisor_constant (half_pos hd)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (half_pos hd)).eventually (eventually_ge_atTop (D*2^(d/2)))] with P hp he
  intro n hn
  obtain ⟨h1,h2⟩ := (mem_domain hp.le).mp hn
  apply (h n h1).trans
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) h2 (half_pos hd).le) hD.le).trans
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ P^(d/2))).trans
  rw [← Real.rpow_add hp,add_halves]

theorem log_uniform {d : ℝ} (hd : 0 < d) :
    ∀ᶠ P : ℝ in atTop, 1 + Real.log (2*P) ≤ P^d := by
  filter_upwards [eventually_gt_atTop (1:ℝ), (isLittleO_log_rpow_atTop hd).bound
    (by norm_num : (0:ℝ)<1/2), (tendsto_rpow_atTop hd).eventually
    (eventually_ge_atTop (2*(1+Real.log 2)))] with P hp hl hs
  have hp' := zero_lt_one.trans hp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.log_pos hp),
    abs_of_pos (by positivity : 0 < P^d)] at hl
  rw [Real.log_mul (by norm_num) hp'.ne']
  linarith

end Osc
end CommonPrime
