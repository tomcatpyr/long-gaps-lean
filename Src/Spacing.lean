import Gram
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

/-- Use shifts 0,R,...,(H-1)R. Every off-diagonal correlation has a
    prescribed minimum shift. This avoids an additional near-diagonal term. -/
theorem spaced {a b H R : ℕ} {Y B : ℝ} (f : ℕ → ℝ)
    (hY : 0 < Y) (hB : 10 ≤ B) (hb : (b:ℝ) ≤ 6*Y)
    (hH : B^4 ≤ (H:ℝ)) (ha : H*R ≤ a)
    (h : ∀ r : ℕ, R ≤ r → r ≤ H*R → ‖es a (b-r) (diff f r)‖ ≤ Y/B^4) :
    ‖es a b f‖ ≤ Y/B := by
  have hB0 : 0 < B := by linarith
  have hH0 : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity : 0 < B^4) hH
  let g (i : ℕ) := pad a b f (i*R)
  have shift {i : ℕ} (hi : i ∈ range H) : i*R ≤ a :=
    (Nat.mul_le_mul_right _ (mem_range.mp hi).le).trans ha
  have off {i j : ℕ} (hi : i ∈ range H) (hj : j ∈ range H) (hlt : i < j) :
      ‖corr (range b) (g i) (g j)‖ ≤ Y/B^4 := by
    let r := (j-i)*R
    have hr : R ≤ r := Nat.le_mul_of_pos_left _ (by omega)
    have hr' : r ≤ H*R :=
      Nat.mul_le_mul_right _ ((Nat.sub_le j i).trans (mem_range.mp hj).le)
    have heq : j*R = i*R+r := by
      unfold r
      rw [← Nat.add_mul, Nat.add_sub_of_le hlt.le]
    unfold g
    rw [heq,pad_corr f (shift hi)]
    exact h r hr hr'
  have row (i : ℕ) (hi : i ∈ range H) :
      (∑ j ∈ range H, ‖corr (range b) (g i) (g j)‖) ≤ (b:ℝ) + H*(Y/B^4) := by
    have hc (j : ℕ) (hj : j ∈ range H) :
        ‖corr (range b) (g i) (g j)‖ ≤ (if i=j then (b:ℝ) else 0) + Y/B^4 := by
      rcases lt_trichotomy i j with hlt|he|hgt
      · simpa only [if_neg hlt.ne,zero_add] using off hi hj hlt
      · subst j
        have hr := pad_corr (b:=b) f (shift hi) 0
        rw [Nat.add_zero,Nat.sub_zero] at hr
        simp only [g,hr,if_true]
        exact (trivial_es a b _).trans (le_add_of_nonneg_right (by positivity))
      · rw [corr_comm,if_neg hgt.ne',zero_add]
        exact off hj hi hgt
    apply (sum_le_sum hc).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
    simp [hi]
  have htotal := gram_bound (range b) (range H) g
  rw [card_range] at htotal
  have heq : (∑ i ∈ range H, ∑ n ∈ range b, g i n) = (H:ℂ)*es a b f := by
    rw [sum_congr rfl (fun i hi => pad_sum (b:=b) f (shift hi)),sum_const,card_range,nsmul_eq_mul]
  rw [heq,norm_mul,Complex.norm_natCast] at htotal
  have hsum := sum_le_sum row
  rw [sum_const,card_range,nsmul_eq_mul] at hsum
  have hy : Y ≤ H * (Y/B^4) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hH hY.le
  have hu : (b:ℝ) + H*(Y/B^4) ≤ 7*(H*(Y/B^4)) := by linarith
  have hh := htotal.trans (mul_le_mul_of_nonneg_left
    (hsum.trans (mul_le_mul_of_nonneg_left hu hH0.le)) (Nat.cast_nonneg _))
  have hsq : ((H:ℝ) * ‖es a b f‖)^2 ≤ (H*(Y/B))^2 := by
    apply hh.trans
    apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (H:ℝ)*(7*(H*(Y/B^4))))).trans
    calc
      _ = 42 * ((H:ℝ)^2 * Y^2 / B^4) := by ring
      _ ≤ B^2 * ((H:ℝ)^2 * Y^2 / B^4) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by field_simp
  exact (mul_le_mul_iff_right₀ hH0).mp (le_of_sq_le_sq hsq (by positivity))

end Osc
end CommonPrime
