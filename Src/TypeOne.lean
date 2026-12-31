import Slices
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

open ArithmeticFunction
variable {q a : ℕ} {P Z : ℝ} {w : ℤ}

theorem root_one (hp : 1 ≤ P) : 1 ≤ fourthRoot P := Real.one_le_rpow hp (by norm_num)
theorem root_pow (hp : 0 ≤ P) : fourthRoot P ^ 4 = P := by
  rw [fourthRoot,← Real.rpow_mul_natCast hp]; norm_num

theorem short_length (hp : 1 ≤ P) {i : ℕ} (hi : 0 < i)
    (hle : (i:ℝ) ≤ fourthRoot P ^ 2) : fourthRoot P ≤ 2*(P/i) := by
  have h1 := root_one hp
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ fourthRoot P * fourthRoot P ^ 2 := mul_le_mul_of_nonneg_left hle (by linarith)
    _ = fourthRoot P ^ 3 := by ring
    _ ≤ fourthRoot P ^ 4 := pow_le_pow_right₀ h1 (by decide)
    _ ≤ _ := by rw [root_pow (by linarith)]; linarith

theorem Context.short_sum (h : Context q P w Z) (a i : ℕ) (hi : 0 < i)
    (hle : (i:ℝ) ≤ fourthRoot P ^ 2)
    (g : AF) (hg : Monotone g) (hg' : g ⌊2*P⌋₊ ≤ Z) :
    ‖∑ j ∈ slice q a P i, (g j:ℂ)*wave ((w:ℝ)/i/j)‖ ≤ Z*(P/i/Z^12) := by
  have hp := h.pos
  have hz := h.zpos
  apply le_trans _ (mul_le_mul_of_nonneg_right hg' (by positivity : 0 ≤ P/i/Z^12))
  apply partial_sum _ _ g hg (map_zero (f:=g)) (fun j hj => (mem_Icc.mp (mem_filter.mp hj).1).2)
  intro t
  have he : |(w:ℝ)/i|/(P/i) = |(w:ℝ)|/P := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < i)]
    field_simp
  apply h.saving _ _ (short_length h.hp hi hle) _ _ _ ((slice_portion q a hp hi).tail t)
  · rw [he]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [h.hz]))
  · rw [he]
    linarith [show 0 ≤ |(w:ℝ)|/P by positivity]

theorem Context.first_type (h : Context q P w Z) (a : ℕ) (f g : AF)
    (hf : ∀ i ∈ domain P, |f i| ≤ Z)
    (hs : ∀ i, f i ≠ 0 → (i:ℝ) ≤ fourthRoot P ^ 2)
    (hg : Monotone g) (hg' : g ⌊2*P⌋₊ ≤ Z) :
    ‖twisted q a P w (f*g)‖ ≤ P/Z := by
  have hp := h.pos
  have hz := h.zpos
  rw [twisted_mul q a hp]
  apply (norm_sum_le _ _).trans
  have hi (i : ℕ) (hm : i ∈ domain P) :
      ‖(f i:ℂ)* ∑ j ∈ slice q a P i, (g j:ℂ)*wave ((w:ℝ)/i/j)‖ ≤
      Z^2*P/Z^12 * (i:ℝ)⁻¹ := by
    by_cases he : f i = 0
    · rw [he,Complex.ofReal_zero,zero_mul,norm_zero]; positivity
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul (hf i hm)
      (h.short_sum a i ((mem_domain hp.le).mp hm).1 (hs i he) g hg hg')
      (norm_nonneg _) hz.le).trans
    exact le_of_eq (by ring)
  apply (sum_le_sum hi).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left h.harmonic (by positivity : 0 ≤ Z^2*P/Z^12)).trans
  field_simp
  nlinarith [one_le_pow₀ (by linarith [h.hz] : 1 ≤ Z) (n:=8)]

theorem cut_mu (U i : ℕ) : |cutAt U μ i| ≤ 1 := by
  have hm : |((μ i:ℤ):ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=i))
  simp only [cutAt,coe_mk,intCoe_apply]
  split
  · exact hm
  · simp

theorem param_le (hp : 0 < P) : (param P:ℝ) ≤ fourthRoot P :=
  Nat.floor_le (by positivity)

theorem Context.one_log (h : Context q P w Z) (a : ℕ) :
    ‖component q a typeIa P w‖ ≤ P/Z := by
  refine h.first_type a (cutAt (param P) μ) ArithmeticFunction.log
    (fun i _ => (cut_mu _ _).trans (by linarith [h.hz])) ?_ log_mono_nat
    (h.log_bound (last_mem h.hp))
  intro i hi
  have hl : i ≤ param P := le_of_not_gt fun he => hi (by simp [cutAt,he.not_ge])
  exact ((Nat.cast_le.mpr hl).trans (param_le h.pos)).trans
    (le_self_pow₀ (root_one h.hp) (by decide))

def shortCoeff (U : ℕ) : AF := cutAt U μ * cutAt U Λ

theorem short_bound (U i : ℕ) : |shortCoeff U i| ≤ Real.log i := by
  rw [← ArithmeticFunction.log_apply,← zeta_mul_vonMangoldt,
      shortCoeff,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x hx
  have h1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx)
  rw [natCoe_apply,zeta_apply_ne h1.ne',Nat.cast_one,one_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_right (cut_mu U x.1) (abs_nonneg _)).trans
  rw [one_mul]
  simp only [cutAt,coe_mk]
  split
  · exact (abs_of_nonneg vonMangoldt_nonneg).le
  · rw [abs_zero]; exact vonMangoldt_nonneg

theorem short_support (U i : ℕ) (hi : shortCoeff U i ≠ 0) : i ≤ U^2 := by
  by_contra h
  apply hi
  rw [shortCoeff,ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro x hx
  have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases hx₁ : x.1 ≤ U
  · have hn : ¬ x.2 ≤ U := fun hl => h (by rw [← he,pow_two]; exact Nat.mul_le_mul hx₁ hl)
    simp [cutAt,hn]
  · simp [cutAt,hx₁]

theorem Context.one_plain (h : Context q P w Z) (a : ℕ) :
    ‖component q a typeIb P w‖ ≤ P/Z := by
  have eq : typeIb (param P) = shortCoeff (param P) * ζ := by
    unfold typeIb shortCoeff
    ring
  rw [component,eq]
  refine h.first_type a _ _ (fun i hi => (short_bound _ _).trans (h.log_bound hi)) ?_ ?_ ?_
  · intro i hi
    have hl : (i:ℝ) ≤ (param P:ℝ)^2 := by exact_mod_cast short_support _ _ hi
    exact hl.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (param_le h.pos) _)
  · intro i j hij
    by_cases h0 : i = 0
    · subst i; rw [ArithmeticFunction.map_zero,natCoe_apply]; positivity
    simp only [natCoe_apply,zeta_apply_ne h0,zeta_apply_ne (show j ≠ 0 by omega),le_refl]
  · have hm := (mem_domain h.pos.le).mp (last_mem h.hp)
    rw [natCoe_apply,zeta_apply_ne (show ⌊2*P⌋₊ ≠ 0 by omega),Nat.cast_one]
    linarith [h.hz]

end Osc
end CommonPrime
