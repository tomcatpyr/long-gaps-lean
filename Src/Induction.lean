import Parameters
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

theorem base {a b : ℕ} {Y T C B : ℝ} {f : ℕ → ℝ}
    (hb : (b:ℝ) ≤ 6*Y) (hC : 0 < C) (hc : C ≤ B) (hB : 10 ≤ B)
    (ht : B^6 ≤ T) (hu : B^6*T ≤ Y) (hf : Regular 0 a b Y T C f) :
    ‖es a b f‖ ≤ Y/B := by
  have hB0 := hC.trans_le hc
  have ht' : 0 < T := (by positivity : 0 < B^6).trans_le ht
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hu
  have h4 : 386 ≤ B^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hB 4
    linarith
  have h5 : B ≤ B^5 := le_self_pow₀ (by linarith) (by decide)
  have h₁ : C*T/Y ≤ B/B^6 := by
    rw [div_le_div_iff₀ hy (by positivity)]
    calc
      _ = C*(B^6*T) := by ring
      _ ≤ _ := mul_le_mul hc hu (by positivity) hB0.le
  have hsmall : 8*(C*T/Y) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 8)).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,pow_succ B 5]
    exact mul_le_mul_of_nonneg_right (by linarith) hB0.le
  have hreg (n : ℕ) (hn : n ∈ Ico a b) :
      T/(C*Y) ≤ step f 1 n ∧ step f 1 n ≤ C*T/Y := by
    simpa only [pow_one] using hf 1 le_rfl (by decide) n hn
  apply (first_bound (by positivity : 0 < T/(C*Y)) (by positivity) hsmall hreg
    (fun n hn => le_trans (by positivity) (hf 2 (by decide) le_rfl n hn).1)).trans
  have h₂ : 2/(T/(C*Y)) ≤ 2*(B*Y)/B^6 := by
    rw [div_div_eq_mul_div]
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity) ht
  apply (add_le_add h₂ (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 64))
    h₁ (by positivity) (by positivity))).trans
  field_simp
  linarith

theorem estimate (k : ℕ) {a b : ℕ} {Y T C B : ℝ} {f : ℕ → ℝ}
    (ha : Y ≤ a) (hb : (b:ℝ) ≤ 6*Y) (hC : 0 < C) (hc : C ≤ B) (hB : 10 ≤ B)
    (hy : budget k B ≤ Y) (ht : budget k B ≤ T) (hu : budget k B*T ≤ Y^(k+1))
    (hf : Regular k a b Y T C f) : ‖es a b f‖ ≤ Y/B := by
  induction k generalizing b T B f with
  | zero =>
    rw [pow_one] at hu
    exact base hb hC hc hB ht hu hf
  | succ k ih =>
    obtain ⟨H,R,hH,hr,hs⟩ := parameters hB hy ht hu
    have hY := zero_lt_one.trans_le ((budget_ge _ (by linarith : 1 ≤ B)).trans hy)
    have h4 := fourth hB
    have hL := budget_ge k (by linarith : 1 ≤ B^4)
    have hly : budget k (B^4) ≤ Y := by
      rw [budget] at hy
      apply le_trans _ hy
      apply le_trans (by nlinarith : budget k (B^4) ≤ (budget k (B^4))^2)
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    apply spaced f hY hB hb hH (by exact_mod_cast hr.trans ha : H*R ≤ a)
    intro r hl hu'
    have hbr := (Nat.cast_le.mpr (Nat.sub_le b r)).trans hb
    exact ih hbr (hc.trans h4) (hB.trans h4) hly (hs r hl hu').1
      (hs r hl hu').2 (regular_shift hf r)

theorem recip_estimate (k : ℕ) {a b : ℕ} {Y W r B : ℝ}
    (hW : 0 ≤ W) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hY : (k:ℝ)+3 ≤ Y) (ha : Y ≤ a) (hb : (b:ℝ) ≤ 6*Y)
    (hc : coeff k ≤ B) (hB : 10 ≤ B)
    (hy : B^(cost k) ≤ Y) (ht : B^(cost k) ≤ W/Y)
    (hu : B^(cost k)*(W/Y) ≤ Y^(k+1)) :
    ‖es a b (recip W r)‖ ≤ Y/B := by
  have h := budget_le k hB
  have hY' : 0 < Y := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  exact estimate k ha hb (by unfold coeff; positivity) hc hB (h.trans hy) (h.trans ht)
    ((mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ W/Y)).trans hu)
    (regular_recip hW hr hr' hY ha hb)

end Osc
end CommonPrime
