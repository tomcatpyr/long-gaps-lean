import Progressions
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}
open ArithmeticFunction ArithmeticFunction.vonMangoldt

theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := by
  simp [wave,Complex.norm_exp]

/-- A scalar sum with the von Mangoldt weight, including the prime powers. -/
def twisted (q a : ℕ) (P : ℝ) (w : ℤ) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ n ∈ block P, if n % q = a % q then (f n:ℂ) * wave ((w:ℝ)/n) else 0

def Negligible (S : ℝ → ℤ → ℂ) : Prop :=
  ∀ ξ B : ℝ, 0 < ξ → 0 < B → ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop, ∀ w : ℤ,
    P^ξ ≤ |(w:ℝ)| / P → |(w:ℝ)| / P ≤ P^B → ‖S P w‖ ≤ ε * P

theorem weight_upper : ∀ᶠ P : ℝ in atTop, (∑ n ∈ block P, vonMangoldt n) ≤ 6*P := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (WeakPNT.eventually (gt_mem_nhds
    (by norm_num : (1:ℝ) < 2)))
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_nat_floor_atTop (α:=ℝ)).eventually (eventually_ge_atTop B)] with P hp hb
  have h : B ≤ ⌊2*P⌋₊+1 := Nat.le_succ_of_le (hb.trans (Nat.floor_mono (by linarith)))
  have he := (div_lt_iff₀ (by positivity : (0:ℝ)< ((⌊2*P⌋₊+1:ℕ):ℝ))).mp (hB _ h)
  rw [cumsum,Nat.cast_add,Nat.cast_one] at he
  have sub : block P ⊆ Finset.range (⌊2*P⌋₊+1) := fun n hn =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)).trans
  linarith [Nat.floor_le (by linarith : 0 ≤ 2*P)]

theorem weighted_error (q a : ℕ) {δ P : ℝ} (hd : 0 < δ) (hp : 1 < P)
    (hh : Real.log 2 ≤ δ * Real.log P) (w : ℤ) :
    ‖(Real.log P:ℂ) * (∑ p ∈ dyadic q a P, wave ((w:ℝ)/p)) - twisted q a P w vonMangoldt‖ ≤
      δ * (∑ n ∈ block P, vonMangoldt n) +
      ∑ n ∈ block P, if n.Prime then 0 else residueClass (a:ZMod q) n := by
  have hP := zero_lt_one.trans hp
  have heq : dyadic q a P = (block P).filter (fun n => n.Prime ∧ n % q = a % q) := by
    ext n
    rw [mem_dyadic,Finset.mem_filter,block_iff hP.le]
    exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩
  rw [heq,Finset.sum_filter,Finset.mul_sum,twisted,← Finset.sum_sub_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hl,hu⟩ := (block_iff hP.le).mp hn
  have h0 : 0 ≤ δ * vonMangoldt n := mul_nonneg hd.le vonMangoldt_nonneg
  by_cases hm : n % q = a % q
  · by_cases h : n.Prime
    · simp only [hm,h,and_self,if_true,add_zero,← sub_mul, norm_mul,norm_wave,mul_one,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,vonMangoldt_apply_prime h]
      have hl' := Real.log_le_log hP hl.le
      have hu' := Real.log_le_log (hP.trans hl) hu
      rw [Real.log_mul (by norm_num) hP.ne'] at hu'
      rw [abs_of_nonpos (sub_nonpos.mpr hl')]
      linarith [mul_le_mul_of_nonneg_left hl' hd.le]
    · have hx := (ZMod.natCast_eq_natCast_iff' n a q).mpr hm
      simp only [hm,h,false_and,if_false,if_true,mul_zero,zero_sub,norm_neg,norm_mul,norm_wave,
        mul_one,Complex.norm_of_nonneg vonMangoldt_nonneg]
      have hr : residueClass (a:ZMod q) n = vonMangoldt n := by simp [residueClass,hx]
      rw [hr]
      exact le_add_of_nonneg_left h0
  · simp only [hm,and_false,if_false,mul_zero,sub_zero,norm_zero]
    exact add_nonneg h0 (by split; exact le_rfl; exact residueClass_nonneg _ _)

/-- On a dyadic interval the error from replacing log p by log P is negligible
    even without a uniform bound on all partial intervals. -/
theorem cancel_of_weighted {q a : ℕ} (h : Negligible (fun P w => twisted q a P w vonMangoldt)) :
    Cancel q a := by
  intro ξ B hx hb ε he
  filter_upwards [eventually_gt_atTop (1:ℝ), weight_upper,
    nonprime_weight (a:ZMod q) (by positivity : 0 < 16 * (ε/3)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.log 2 / (ε/18))),
    h ξ B hx hb (ε/3) (by positivity)] with P hp hw hn hh hs
  intro w hl hu
  have hlog := Real.log_pos hp
  have hd : 0 < ε/18 := by positivity
  have h2 : Real.log 2 ≤ ε/18 * Real.log P := (div_le_iff₀' hd).mp hh
  have herr := weighted_error q a hd hp h2 w
  let z := ∑ p ∈ dyadic q a P, wave ((w:ℝ)/p)
  rw [← mul_div_assoc,le_div_iff₀ hlog,mul_comm,← Complex.norm_of_nonneg hlog.le,← norm_mul]
  apply (norm_le_norm_sub_add ((Real.log P:ℂ) * z) (twisted q a P w vonMangoldt)).trans
  exact (add_le_add herr (hs w hl hu)).trans (by
    linarith [mul_le_mul_of_nonneg_left hw hd.le])

end CommonPrime
