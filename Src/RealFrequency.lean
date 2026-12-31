import Unconditional
open Filter Finset
noncomputable section
namespace CommonPrime
open Osc

theorem round_wave {P : ℝ} (hp : 8 ≤ P) {p : ℕ} (h : P < (p:ℝ)) (w : ℝ) :
    ‖wave (w/p) - wave ((⌊w⌋:ℝ)/p)‖ ≤ 16/P := by
  have hp' : 0 < P := by linarith
  have hp'' := hp'.trans h
  let d := ((⌊w⌋:ℝ)-w)/p
  have hd : |d| ≤ 1/P := by
    rw [show d = _ from rfl,abs_div,abs_of_pos hp'']
    exact div_le_div₀ zero_le_one (abs_le.mpr ⟨by linarith [Int.lt_floor_add_one w],
      by linarith [Int.floor_le w]⟩) hp' h.le
  have he : ‖-(tau*d)‖ ≤ 8/P := by
    rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul tau_norm.2 hd (abs_nonneg _) (by norm_num)).trans
    rw [← mul_div_assoc,mul_one]
  have he' := he.trans ((div_le_one hp').mpr hp)
  have h1 : w/p = (⌊w⌋:ℝ)/p - d := by unfold d; ring
  rw [h1,wave_sub,← mul_sub_one,norm_mul,norm_wave,one_mul]
  exact (Complex.norm_exp_sub_one_le he').trans ((mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem round_sum (q a : ℕ) {P : ℝ} (hp : 8 ≤ P) (w : ℝ) :
    ‖(∑ p ∈ dyadic q a P, wave (w/p)) - ∑ p ∈ dyadic q a P, wave ((⌊w⌋:ℝ)/p)‖ ≤ 48 := by
  have hp' : 0 < P := by linarith
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s:=dyadic q a P)
    (fun p hm => round_wave hp (mem_dyadic.mp hm).2.2.1 w)).trans
  have hc : ((dyadic q a P).card:ℝ) ≤ 3*P := by
    have hs : (dyadic q a P).card ≤ ⌊2*P⌋₊+1 :=
      (card_filter_le _ _).trans_eq (card_range _)
    apply (Nat.cast_le.mpr hs).trans
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ 2*P)]
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hp']
  linarith

/-- The full real-frequency dyadic conclusion, uniform over the entire power range. -/
theorem prime_reciprocal_real {q : ℕ} (hq : 0 < q) (a : ℕ)
    (ξ B : ℝ) (hξ : 0 < ξ) (hB : 0 < B) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, ∀ w : ℝ,
      P^ξ ≤ |w| / P → |w| / P ≤ P^B →
      ‖∑ p ∈ dyadic q a P, wave (w/p)‖ ≤ ε * (P / Real.log P) := by
  filter_upwards [prime_reciprocal hq a (ξ/2) (B+1) (by positivity) (by positivity)
    (ε/2) (by positivity), eventually_ge_atTop (8:ℝ),
    (tendsto_rpow_atTop (half_pos hξ)).eventually (eventually_ge_atTop 2),
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound
      (by positivity : 0 < ε/96)] with P h hp hx hl
  intro w h1 h2
  have hp' : 1 < P := by linarith
  have hp0 := zero_lt_one.trans hp'
  have hlog := Real.log_pos hp'
  rw [Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hlog,abs_of_pos hp0] at hl
  have hε : 48 ≤ ε/2*(P/Real.log P) := by
    rw [← mul_div_assoc,le_div_iff₀ hlog]
    linarith
  have hlow : P^(ξ/2)+1 ≤ P^ξ := by
    have heq : P^(ξ/2)*P^(ξ/2) = P^ξ := by rw [← Real.rpow_add hp0,add_halves]
    nlinarith
  have hhigh : P^B+1 ≤ P^(B+1) := by
    rw [Real.rpow_add hp0,Real.rpow_one]
    nlinarith [Real.one_le_rpow hp'.le hB.le]
  have hd : |w-(⌊w⌋:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le w))]
    linarith [Int.lt_floor_add_one w]
  have lo : P^(ξ/2) ≤ |(⌊w⌋:ℝ)|/P := by
    rw [le_div_iff₀ hp0]
    have hu := (le_div_iff₀ hp0).mp (hlow.trans h1)
    linarith [abs_sub_abs_le_abs_sub w (⌊w⌋:ℝ)]
  have hi : |(⌊w⌋:ℝ)|/P ≤ P^(B+1) := by
    apply le_trans _ hhigh
    rw [div_le_iff₀ hp0,add_mul,one_mul]
    rw [div_le_iff₀ hp0] at h2
    rw [abs_sub_comm] at hd
    linarith [abs_sub_abs_le_abs_sub (⌊w⌋:ℝ) w]
  apply (norm_le_norm_sub_add _ (∑ p ∈ dyadic q a P, wave ((⌊w⌋:ℝ)/p))).trans
  exact (add_le_add (round_sum q a hp w) (h ⌊w⌋ lo hi)).trans (by linarith)

end CommonPrime
