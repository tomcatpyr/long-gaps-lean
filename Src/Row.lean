import Pairs
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

theorem near_card (s : Finset ℕ) {i : ℕ} {J : ℝ} (hj : 0 < J) (hi : J ≤ i) :
    (((s.filter fun j : ℕ => J*|(j:ℝ)-i| ≤ 2*(i:ℝ)).card):ℝ) ≤ 5*i/J := by
  let t := s.filter fun j : ℕ => J*|(j:ℝ)-i| ≤ 2*(i:ℝ)
  change (t.card:ℝ) ≤ _
  rcases t.eq_empty_or_nonempty with he|he
  · simp only [he,card_empty,Nat.cast_zero]; positivity
  let x := t.min' he
  let y := t.max' he
  have lo : x ∈ t := t.min'_mem he
  have up : y ∈ t := t.max'_mem he
  have hxy : x ≤ y := t.min'_le y up
  have hsub : t ⊆ Icc x y :=
    fun n hn => mem_Icc.mpr ⟨t.min'_le n hn,t.le_max' n hn⟩
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  rw [Nat.card_Icc,Nat.cast_sub (by omega : x ≤ y+1),Nat.cast_add,Nat.cast_one,le_div_iff₀ hj]
  have hx := (mem_filter.mp lo).2
  have hy := (mem_filter.mp up).2
  linarith [mul_le_mul_of_nonneg_left (neg_le_abs ((x:ℝ)-i)) hj.le,
    mul_le_mul_of_nonneg_left (le_abs_self ((y:ℝ)-i)) hj.le]

theorem row_count {s : Finset ℕ} {i : ℕ} {J X : ℝ} (hj : 0 < J) (hi : J ≤ i)
    (u : ℕ → ℝ)
    (h : ∀ j ∈ s, u j ≤ (if j ≤ 2*i then (2*X)^2/J else 0) +
      (if J*|(j:ℝ)-i| ≤ 2*(i:ℝ) then (2*X)^2 else 0)) :
    ∑ j ∈ s, u j ≤ 32*i*X^2/J := by
  have hsub : (s.filter fun j => j ≤ 2*i) ⊆ range (2*i+1) :=
    fun j hm => mem_range_succ_iff.mpr (mem_filter.mp hm).2
  have hcard := card_le_card hsub
  rw [card_range] at hcard
  have hi' : 1 ≤ i := by
    have : 0 < (i:ℝ) := hj.trans_le hi
    exact_mod_cast (show 0 < (i:ℝ) from this)
  have hs : (((s.filter fun j => j ≤ 2*i).card):ℝ) ≤ 3*i := by
    exact_mod_cast (show (s.filter fun j => j ≤ 2*i).card ≤ 3*i by omega)
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (2*X)^2/J))
    (mul_le_mul_of_nonneg_right (near_card s hj hi) (sq_nonneg (2*X)))).trans
  exact le_of_eq (by ring)

variable {q a i : ℕ} {P Z : ℝ} {w : ℤ}
theorem Context.row (h : Context q P w Z) (a : ℕ) (hi : i ∈ longSet P) :
    ∑ j ∈ longSet P, ‖pairSum q a P w i j‖ ≤ (32*P^2/Z^12) * (i:ℝ)⁻¹ := by
  have hp := h.pos
  have hz := h.zpos
  have hi' : 0 < i := ((mem_domain hp.le).mp (mem_filter.mp hi).1).1
  have hS := large_of_long hp (mem_filter.mp hi).2
  have hj : Z^12 ≤ i := by linarith [h.room,show 0 ≤ Z^12 by positivity]
  apply le_trans (row_count (s:=longSet P) (X:=P/i) (by positivity) hj
    (fun j => ‖pairSum q a P w i j‖) ?_) ?_
  · intro j hm
    have hj' : 0 < j := ((mem_domain hp.le).mp (mem_filter.mp hm).1).1
    rcases (overlap q a P i j).eq_empty_or_nonempty with he|he
    · simp only [pairSum,he,sum_empty,norm_zero]
      split <;> split <;> positivity
    rw [if_pos (overlap_sizes hp he.choose_spec).1]
    split
    · exact (pair_trivial hp hi' hj').trans (le_add_of_nonneg_left (by positivity))
    · rename_i hfar
      rw [add_zero]
      exact h.far hi' hj' he (not_le.mp hfar)
  · exact le_of_eq (by field_simp)

end Osc
end CommonPrime
