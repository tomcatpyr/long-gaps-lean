import Differences
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

def tau : ℂ := 2 * (Real.pi:ℂ) * Complex.I

theorem tau_norm : 1 ≤ ‖tau‖ ∧ ‖tau‖ ≤ 8 := by
  have hp := Real.pi_pos
  simp only [tau,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    Complex.norm_ofNat,mul_one]
  constructor <;> linarith [Real.two_le_pi,Real.pi_le_four]

theorem wave_sub (x y : ℝ) : wave (x-y) = wave x * Complex.exp (-(tau*y)) := by
  unfold wave tau
  rw [Complex.ofReal_sub,mul_sub,sub_eq_add_neg,Complex.exp_add]

theorem local_bound {x y d : ℝ} (h : x-y=d) (hd : 0 < d) (hs : 8*d ≤ 1) :
    ‖tau*wave x - ((d⁻¹:ℝ):ℂ) * (wave x - wave y)‖ ≤ 64*d := by
  have he : wave y = wave x * Complex.exp (-(tau*d)) := by
    rw [← wave_sub,← h,sub_sub_cancel]
  let z : ℂ := -(tau*d)
  have hz : ‖z‖ ≤ 8*d := by
    rw [show z = -(tau*d) by rfl,norm_neg,norm_mul,Complex.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_right tau_norm.2 hd.le
  have hx : tau*wave x - ((d⁻¹:ℝ):ℂ) * (wave x - wave y) =
      (Complex.exp z - 1 - z) * wave x / d := by
    rw [he,Complex.ofReal_inv]
    have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold z
    field_simp
    ring
  rw [hx,norm_div,norm_mul,norm_wave,mul_one,Complex.norm_of_nonneg hd.le,div_le_iff₀ hd]
  apply (Complex.norm_exp_sub_one_sub_id_le (hz.trans hs)).trans
  apply (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans
  exact le_of_eq (by ring)

def es (a b : ℕ) (f : ℕ → ℝ) := ∑ n ∈ Ico a b, wave (f n)

theorem first_bound {f : ℕ → ℝ} {a b : ℕ} {D E : ℝ} (hD : 0 < D) (hE : 0 ≤ E)
    (hsmall : 8*E ≤ 1)
    (h : ∀ n ∈ Ico a b, D ≤ step f 1 n ∧ step f 1 n ≤ E)
    (hmono : ∀ n ∈ Ico a b, 0 ≤ step f 2 n) :
    ‖es a b f‖ ≤ 2/D + 64*b*E := by
  rcases le_or_gt a b with hab|hab
  case inr =>
    rw [es,Ico_eq_empty_of_le hab.le,sum_empty,norm_zero]
    positivity
  let u (n : ℕ) : ℝ := if n < b then (step f 1 n)⁻¹ else D⁻¹
  let v (n : ℕ) := (u n:ℂ) * wave (f n)
  have hu (n : ℕ) (hn : a ≤ n) : 0 ≤ u n := by
    by_cases hl : n < b
    · rw [show u n = _ from if_pos hl]
      exact inv_nonneg.mpr (hD.le.trans (h n (mem_Ico.mpr ⟨hn,hl⟩)).1)
    · simp only [u,if_neg hl]; positivity
  have hv (n : ℕ) (hn : a ≤ n) : ‖v n‖ = u n := by
    simp only [v,norm_mul,norm_wave,mul_one,Complex.norm_of_nonneg (hu n hn)]
  have one (n : ℕ) (hn : n ∈ Ico a b) :
      ‖tau*wave (f n) + (v (n+1)-v n)‖ ≤ 64*E + (u (n+1)-u n) := by
    obtain ⟨hnl,hnu⟩ := mem_Ico.mp hn
    have ht := hD.trans_le (h n hn).1
    have hm : u n ≤ u (n+1) := by
      simp only [u,if_pos hnu]
      split
      · rename_i hn'
        have ht' := hD.trans_le (h (n+1) (mem_Ico.mpr ⟨by omega,hn'⟩)).1
        exact (inv_le_inv₀ ht ht').mpr (sub_nonneg.mp (hmono n hn))
      · exact (inv_le_inv₀ ht hD).mpr (h n hn).1
    have hw := local_bound (x:=f n) (y:=f (n+1)) (d:=step f 1 n) rfl ht
      ((mul_le_mul_of_nonneg_left (h n hn).2 (by norm_num : (0:ℝ) ≤ 8)).trans hsmall)
    have hval : u n = (step f 1 n)⁻¹ := if_pos hnu
    rw [← hval] at hw
    have eq : tau*wave (f n) + (v (n+1)-v n) =
        (tau*wave (f n) - (u n:ℂ) * (wave (f n)-wave (f (n+1)))) +
          ((u (n+1)-u n:ℝ):ℂ) * wave (f (n+1)) := by
      simp only [v,Complex.ofReal_sub]
      ring
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr hm),norm_wave,mul_one]
    exact add_le_add (hw.trans (by linarith [(h n hn).2])) le_rfl
  have hh := (norm_sum_le _ _).trans (sum_le_sum one)
  rw [sum_add_distrib,← Finset.mul_sum,sum_Ico_sub v hab,sum_add_distrib,sum_const,
      nsmul_eq_mul,sum_Ico_sub u hab] at hh
  have hev := norm_sub_le (tau * es a b f + (v b-v a)) (v b - v a)
  rw [add_sub_cancel_right,norm_mul] at hev
  have hb := norm_sub_le (v b) (v a)
  rw [hv _ hab,hv _ le_rfl] at hb
  have hub : u b = D⁻¹ := if_neg (lt_irrefl _)
  have hc : ((Ico a b).card:ℝ) ≤ b := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le b a
  change ‖tau*es a b f + _‖ ≤ _ at hh
  rw [div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_right tau_norm.1 (norm_nonneg (es a b f)),
    mul_le_mul_of_nonneg_right hc hE]

end Osc
end CommonPrime
