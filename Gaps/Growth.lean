import GapMain
noncomputable section
namespace Ratio.Gap
open Filter Finset Real


lemma bin_growth (n : ℕ) : 2^n ≤ n.centralBinom := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [Nat.succ_mul_centralBinom_succ]
    nlinarith [Nat.mul_le_mul_left (n+1) ih]

lemma cat_growth (n : ℕ) : 2^n ≤ 2*catalan n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n=0
    · subst n; simp
    have hm : 2*catalan n ≤ catalan (n+1) := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n+2)
      rw [catalan_step,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ]; omega

lemma fuss_alt (k m : ℕ) : (m+1)*fuss k (m+1) = ((k+1)*(m+1)).choose m := by
  apply Nat.mul_left_cancel (Nat.succ_pos (k*(m+1)))
  rw [mul_left_comm, fuss_spec, mul_comm (m+1), Nat.choose_succ_right_eq,
      Nat.succ_mul k, show k*(m+1)+(m+1)-m=k*(m+1)+1 by omega, mul_comm]

lemma cat_le_fuss {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : catalan n ≤ fuss k n := by
  have hc : catalan n = fuss 1 n := by
    apply Nat.mul_left_cancel (Nat.succ_pos n)
    have he := fuss_spec 1 n
    rw [one_mul] at he
    rw [succ_mul_catalan_eq_centralBinom,he]; rfl
  rw [hc]
  cases n with
  | zero => simp [fuss]
  | succ m =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
    rw [fuss_alt,fuss_alt]
    exact Nat.choose_le_choose _ (Nat.mul_le_mul_right _ (by omega))

lemma multi_growth (n d : ℕ) : 2^(d*n) ≤ multi (d+1) n := by
  induction d with
  | zero => simp [multi, Nat.div_self (Nat.factorial_pos n)]
  | succ d ih =>
    rw [multi_step (d+1), Nat.succ_mul d, pow_add, mul_comm (2^(d*n))]
    exact Nat.mul_le_mul ((bin_growth n).trans
      (Nat.choose_le_choose _ (Nat.mul_le_mul_right n (by omega)))) ih

lemma index_bound :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 2^n ≤ 4*X → (2:ℝ)*n ≤ (log (X:ℝ))^(2:ℝ) := by
  have hp := log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℕ),log_scale.eventually (eventually_ge_atTop (log 4)),
    log_scale.eventually (eventually_ge_atTop (4/log 2))] with X hX h4 hk
  intro n hn
  have hh := Real.log_le_log (by positivity) (show (2:ℝ)^n ≤ 4*X by exact_mod_cast hn)
  rw [log_pow, log_mul (by norm_num) (by positivity)] at hh
  have hK := (div_le_iff₀ hp).mp hk
  have hKp : 0 ≤ log (X:ℝ) := log_natCast_nonneg _
  rw [Real.rpow_two]
  apply le_of_mul_le_mul_right _ hp
  nlinarith [mul_le_mul_of_nonneg_left hK hKp]

lemma multi_index {X : ℕ}
    (hx : ∀ n : ℕ, 2^n ≤ 4*X → (2:ℝ)*n ≤ (log (X:ℝ))^(2:ℝ))
    {d n : ℕ} (hd : 2 ≤ d) (hv : multi d n ≤ 2*X) :
    ((d*n:ℕ):ℝ) ≤ (log (X:ℝ))^(2:ℝ) := by
  cases d with
  | zero => omega
  | succ d =>
    have hg := multi_growth n d
    have hh := hx (d*n) (by omega)
    have hle : (d+1)*n ≤ 2*(d*n) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    exact le_trans (by exact_mod_cast hle) hh

end Ratio.Gap
