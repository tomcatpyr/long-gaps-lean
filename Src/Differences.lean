import Weighted
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

def diff (f : ℕ → ℝ) (h : ℕ) (n : ℕ) := f n - f (n+h)
def step (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | j+1 => diff (step f j) 1

theorem step_diff (f : ℕ → ℝ) (j h n : ℕ) :
    step (diff f h) j n = step f j n - step f j (n+h) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    simp only [step, diff, ih, show n+1+h=n+h+1 by omega]
    ring

theorem diff_sum (f : ℕ → ℝ) (j h n : ℕ) :
    step (diff f h) j n = ∑ i ∈ range h, step f (j+1) (n+i) := by
  rw [step_diff]
  simpa only [step, diff, Nat.add_zero, Nat.add_assoc] using
    (sum_range_sub' (fun i => step f j (n+i)) h).symm

/-- Control up to order k+2 on integer arguments. -/
def Regular (k a b : ℕ) (Y T C : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k+2 → ∀ n ∈ Ico a b,
    T / (C * Y^j) ≤ step f j n ∧ step f j n ≤ C * T / Y^j

theorem regular_shift {k a b : ℕ} {Y T C : ℝ} {f : ℕ → ℝ}
    (hf : Regular (k+1) a b Y T C f) (h : ℕ) :
    Regular k a (b-h) Y (T*h/Y) C (diff f h) := by
  intro j hj hk n hn
  rw [diff_sum]
  have hbound (i : ℕ) (hi : i ∈ range h) :=
    hf (j+1) (by omega) (by omega) (n+i) (by
      simp only [mem_Ico,mem_range] at hn hi ⊢; omega)
  constructor
  · apply le_trans _ (sum_le_sum (s:=range h) (fun i hi => (hbound i hi).1))
    rw [sum_const,card_range,nsmul_eq_mul,pow_succ]
    simp only [div_eq_mul_inv,mul_inv_rev]
    exact le_of_eq (by ring)
  · apply (sum_le_sum (s:=range h) (fun i hi => (hbound i hi).2)).trans
    rw [sum_const,card_range,nsmul_eq_mul,pow_succ]
    simp only [div_eq_mul_inv,mul_inv_rev]
    exact le_of_eq (by ring)

def recip (W r : ℝ) (n : ℕ) := W/((n:ℝ)+r)
def denom (r : ℝ) (j n : ℕ) := ∏ i ∈ range (j+1), ((n:ℝ)+r+i)

theorem denom_pos {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hn : 0 < n) (j : ℕ) :
    0 < denom r j n := prod_pos fun i _ => by positivity

theorem recip_formula (W : ℝ) {r : ℝ} (hr : 0 ≤ r) (j n : ℕ) (hn : 0 < n) :
    step (recip W r) j n = (W * j.factorial) / denom r j n := by
  induction j generalizing n with
  | zero => simp [step,recip,denom]
  | succ j ih =>
    have e₁ : denom r (j+1) n = denom r j n * ((n:ℝ)+r+↑(j+1:ℕ)) := by
      rw [denom,prod_range_succ]; rfl
    have e₂ : denom r (j+1) n = denom r j (n+1) * ((n:ℝ)+r) := by
      unfold denom
      rw [prod_range_succ']
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
      congr 1
      exact prod_congr rfl fun i _ => by ring
    have d₁ := denom_pos hr hn j
    have d₂ := denom_pos hr (Nat.succ_pos n) j
    have d₃ := denom_pos hr hn (j+1)
    rw [step,diff,ih _ hn,ih _ (Nat.succ_pos n),eq_div_iff d₃.ne',sub_mul]
    conv_lhs =>
      lhs
      rw [e₁,← mul_assoc,div_mul_cancel₀ _ d₁.ne']
    conv_lhs =>
      rhs
      rw [e₂,← mul_assoc,div_mul_cancel₀ _ d₂.ne']
    rw [Nat.factorial_succ,Nat.cast_mul]
    ring

def coeff (k : ℕ) : ℝ := 7^(k+3) + ((k+2).factorial:ℝ)

theorem regular_recip {k a b : ℕ} {W Y r : ℝ}
    (hW : 0 ≤ W) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hy : (k:ℝ)+3 ≤ Y) (ha : Y ≤ a) (hb : (b:ℝ) ≤ 6*Y) :
    Regular k a b Y (W/Y) (coeff k) (recip W r) := by
  intro j _ hj n hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hY : 0 < Y := by linarith [(Nat.cast_nonneg k : (0:ℝ)≤k)]
  have hnl : Y ≤ (n:ℝ) := ha.trans (by exact_mod_cast hl)
  have hnu : (n:ℝ) ≤ 6*Y := le_trans (Nat.cast_le.mpr hu.le) hb
  have hn0 : 0 < n := by exact_mod_cast hY.trans_le hnl
  have hd := denom_pos hr hn0 j
  have hdl : Y^(j+1) ≤ denom r j n := by
    simpa only [prod_const,card_range] using Finset.prod_le_prod (s:=range (j+1))
      (f:=fun _ => Y) (g:=fun i : ℕ => (n:ℝ)+r+i) (fun _ _ => hY.le)
      (fun i _ => by linarith [(Nat.cast_nonneg i : (0:ℝ)≤ i)])
  have hdu : denom r j n ≤ (7*Y)^(j+1) := by
    unfold denom
    have H := Finset.prod_le_prod (s:=range (j+1)) (f:=fun i : ℕ => (n:ℝ)+r+i)
      (g:=fun _ => 7*Y) (fun _ _ => by positivity) (fun i hi => by
        have hi' : (i:ℝ) ≤ (k:ℝ)+2 := by exact_mod_cast (show i ≤ k+2 from
          (Nat.le_of_lt_succ (mem_range.mp hi)).trans hj)
        linarith)
    simpa only [prod_const,card_range] using H
  have hc : 0 < coeff k := by unfold coeff; positivity
  have hc₁ : 7^(j+1) ≤ coeff k := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7)
    (show j+1 ≤ k+3 by omega)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hc₂ : (j.factorial:ℝ) ≤ coeff k := (Nat.cast_le.mpr (Nat.factorial_le hj)).trans
    (le_add_of_nonneg_left (by positivity))
  rw [recip_formula W hr j n hn0]
  constructor
  · rw [div_div]
    apply div_le_div₀ (by positivity) _ hd _
    · exact le_mul_of_one_le_right hW (by exact_mod_cast Nat.factorial_pos j)
    · rw [mul_pow] at hdu
      apply hdu.trans
      rw [pow_succ' Y,mul_left_comm Y]
      exact mul_le_mul_of_nonneg_right hc₁ (by positivity)
  · rw [← mul_div_assoc,div_div]
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · rw [mul_comm (coeff k)]
      exact mul_le_mul_of_nonneg_left hc₂ hW
    · rwa [← pow_succ'] 

end Osc
end CommonPrime
