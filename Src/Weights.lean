import FiniteGaps
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Ratio
open Finset

/-- Weight 1/(2 |S|) is sufficient, since there are at most two lifts per label. -/
noncomputable def weight (p t s : ℕ) (S : Finset ℕ) : ℝ :=
  if hits p t s S then 1/(2*(S.card:ℝ)) else 0

theorem one_factor (p t s : ℕ) (S : Finset ℕ) (hne : S.Nonempty) :
    (↑((lifts p S).card - (if hits p t s S then 1 else 0) : ℕ) : ℝ) ≤
      (↑(lifts p S).card : ℝ)*Real.exp (-weight p t s S) := by
  have hl : 0 < (lifts p S).card := card_pos.mpr (hne.mono subset_union_left)
  have hs : 0 < (S.card:ℝ) := by exact_mod_cast hne.card_pos
  unfold weight
  by_cases hit : hits p t s S
  · rw [if_pos hit, if_pos hit, Nat.cast_sub hl, Nat.cast_one]
    have hb : ((lifts p S).card:ℝ) ≤ 2*(S.card:ℝ) := by exact_mod_cast lifts_card p S
    have hm : ((lifts p S).card:ℝ) * (1/(2*(S.card:ℝ))) ≤ 1 := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
      exact hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _))
    linarith
  · simp [hit]

theorem exponential_cover {I C : Type} [Fintype I] [Fintype C] [Nonempty C]
    (p : I → ℕ) (S : I → Finset ℕ) (shift total : C → ℕ)
    (hne : ∀ i, (S i).Nonempty)
    (score : ∀ c, Real.log (Fintype.card C : ℝ) <
      ∑ i, weight (p i) (shift c) (total c) (S i)) :
    (∑ c, ∏ i, ((lifts (p i) (S i)).card -
      (if hits (p i) (shift c) (total c) (S i) then 1 else 0))) <
      ∏ i, (lifts (p i) (S i)).card := by
  let B := ∏ i, ((lifts (p i) (S i)).card : ℝ)
  have hB : 0 < B := prod_pos fun i _ => by
    exact_mod_cast (card_pos.mpr (show (lifts (p i) (S i)).Nonempty from
      (hne i).mono subset_union_left))
  have hc : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_sum, Nat.cast_prod]
  calc
    _ < ∑ _c : C, B * Real.exp (-Real.log (Fintype.card C : ℝ)) := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro c _
      rw [Nat.cast_prod]
      refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
        (neg_lt_neg (score c))) hB)
      unfold B
      rw [← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
      exact prod_le_prod (fun i _ => Nat.cast_nonneg _)
        (fun i _ => one_factor (p i) (shift c) (total c) (S i) (hne i))
    _ = B := by
      rw [sum_const, card_univ, nsmul_eq_mul, Real.exp_neg, Real.exp_log hc,
        mul_left_comm, mul_inv_cancel₀ hc.ne', mul_one]

/-- Select a subprogression with any prescribed start residue. -/
theorem align {M q : ℕ} (hm : 0<M) (hq : 0<q) (co : M.Coprime q) (b r : ℕ) :
    ∃ k < q, b + M*k ≡ r [MOD q] := by
  let a := r+q-b%q
  let c := Nat.chineseRemainder co.symm a 0
  refine ⟨c.val / M, (Nat.div_lt_iff_lt_mul hm).mpr
    (Nat.chineseRemainder_lt_mul co.symm a 0 hq.ne' hm.ne'), ?_⟩
  rw [Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp c.property.2)]
  have ha : b%q + a = r+q := Nat.add_sub_of_le (by have := Nat.mod_lt b hq; omega)
  refine ((Nat.mod_modEq b q).symm.add c.property.1).trans ?_
  rw [ha]
  simpa only [add_zero] using (Nat.dvd_refl q).modEq_zero_nat.add_left r

#print axioms exponential_cover
#print axioms align
end Ratio
