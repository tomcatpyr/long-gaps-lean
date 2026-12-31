import DivisorCost
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

theorem scale_saving {q k : ℕ} {P Z V : ℝ} {w : ℤ}
    (hq : 0 < q) (hz : 100 ≤ Z) (hv : V^2 = fourthRoot P)
    (hvq : 4*(q:ℝ) ≤ V) (hvk : (k:ℝ)+3 ≤ V) (hc : coeff k ≤ Z)
    (hroom : (Z^12)^(cost k)*Z^12 ≤ V)
    (hl : (Z^12)^(cost k)*Z^12 ≤ |(w:ℝ)|/P)
    (hu : 4*(Z^12)^(cost k)*(|(w:ℝ)|/P) ≤ V^(k+1)) :
    Saving q P w Z := by
  intro X A hx ha hb s hs
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hv' : 0 < V := by linarith
  have hxy : V ≤ X/(2*q) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hvq hv'.le]
  have hz' : 1 ≤ Z := by linarith
  have hj : Z ≤ Z^12 := le_self_pow₀ hz' (by decide)
  have hl' := (le_mul_of_one_le_right (by positivity : 0 ≤ (Z^12)^(cost k))
    (hz'.trans hj)).trans hroom
  apply portion_sum k hq (hc.trans hj) (by linarith) (hvk.trans hxy) (hl'.trans hxy) _ _ hs
  · have hl₀ := hl.trans ha
    rw [mul_comm (Z^12) (|A|/X)] at hl₀
    have h₀ := (mul_le_mul_iff_left₀ (by positivity : 0 < Z^12)).mp hl₀
    rw [mul_div_assoc]
    linarith [show 0 ≤ (Z^12)^(cost k) by positivity]
  · rw [mul_div_assoc]
    apply le_trans _ (hu.trans (pow_le_pow_left₀ hv'.le hxy _))
    linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (Z^12)^(cost k))]

theorem rates {q : ℕ} (hq : 0 < q) {ξ B : ℝ} (hx : 0 < ξ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ P : ℝ in atTop, ∀ w : ℤ,
      P^ξ ≤ |(w:ℝ)|/P → |(w:ℝ)|/P ≤ P^B → Context q P w (P^d) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8*(B+2))
  let L := cost k
  let d := min ξ (1/8) / (12*((L:ℝ)+1))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  have vlim := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)
  have zlim := tendsto_rpow_atTop hd
  filter_upwards [eventually_ge_atTop (4:ℝ),vlim.eventually (eventually_ge_atTop (4*(q:ℝ))),
      vlim.eventually (eventually_ge_atTop ((k:ℝ)+3)), zlim.eventually (eventually_ge_atTop 100),
      zlim.eventually (eventually_ge_atTop (coeff k)),divisor_uniform hd,log_uniform hd]
    with P hp hvq hvk hz hc hdiv hlog
  intro w hl hu
  let V := P^((1:ℝ)/8)
  let Z := P^d
  have hp' : 1 ≤ P := by linarith
  have hP := zero_lt_one.trans_le hp'
  have hv : V^2 = fourthRoot P := by
    unfold V fourthRoot
    rw [← Real.rpow_mul_natCast hP.le]; norm_num
  have heq : (Z^12)^L * Z^12 = P^(min ξ (1/8)) := by
    change ((P^d)^12)^L * (P^d)^12 = _
    rw [← Real.rpow_mul_natCast hP.le,← Real.rpow_mul_natCast hP.le,← Real.rpow_add hP]
    congr 1
    unfold d
    push_cast
    have hd' : (L:ℝ)+1 ≠ 0 := by positivity
    field_simp
  have hr : (Z^12)^L * Z^12 ≤ V := heq.le.trans
    (Real.rpow_le_rpow_of_exponent_le hp' (min_le_right _ _))
  have hz1 : 1 ≤ Z := by change 1 ≤ P^d; linarith
  have hleft : (Z^12)^L ≤ V := (le_mul_of_one_le_right
    (by positivity : 0 ≤ (Z^12)^L) (one_le_pow₀ hz1)).trans hr
  have hright : Z^12 ≤ V := (le_mul_of_one_le_left (by positivity : 0 ≤ Z^12)
    (one_le_pow₀ (one_le_pow₀ hz1))).trans hr
  have hV : 2 ≤ V := by unfold V; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hS : 2 * Z^12 ≤ fourthRoot P := by rw [← hv]; nlinarith
  refine ⟨hp',hz,hS,hlog,hdiv,scale_saving (k:=k) hq hz hv hvq hvk hc hr ?_ ?_⟩
  · exact heq.le.trans ((Real.rpow_le_rpow_of_exponent_le hp' (min_le_left _ _)).trans hl)
  · have hVP : V ≤ P := Real.rpow_le_self_of_one_le hp' (by norm_num)
    apply le_trans (mul_le_mul (mul_le_mul hp (hleft.trans hVP) (by positivity) hP.le) hu
      (by positivity) (by positivity))
    change P*P*P^B ≤ (P^((1:ℝ)/8))^(k+1)
    rw [← pow_two,← Real.rpow_natCast,← Real.rpow_add hP,← Real.rpow_mul_natCast hP.le]
    apply Real.rpow_le_rpow_of_exponent_le hp'
    push_cast
    linarith

end Osc
end CommonPrime
