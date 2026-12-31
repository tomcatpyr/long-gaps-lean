import PrimeInput
import Mathlib.NumberTheory.LSeries.PrimesInAP
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}
open ArithmeticFunction ArithmeticFunction.vonMangoldt

def block (P : ℝ) := Finset.Ico (⌊P⌋₊+1) (⌊2*P⌋₊+1)
theorem block_iff {P : ℝ} (hP : 0 ≤ P) {n : ℕ} :
    n ∈ block P ↔ P < (n:ℝ) ∧ (n:ℝ) ≤ 2*P := by
  rw [block,Finset.mem_Ico,Nat.succ_le_iff,Nat.lt_succ_iff,Nat.floor_lt hP]
  exact and_congr_right fun _ => ⟨fun h => (Nat.cast_le.mpr h).trans
    (Nat.floor_le (by positivity)),Nat.le_floor⟩

theorem dyadic_weight {f : ℕ → ℝ} {A : ℝ} (ha : 0 < A)
    (h : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, f i) / (N:ℝ)) atTop (𝓝 A)) :
    ∀ᶠ P : ℝ in atTop, A/8 * P ≤ ∑ n ∈ block P, f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually
    (Ioo_mem_nhds (by linarith : 3*A/4 < A) (by linarith : A < 5*A/4)))
  filter_upwards [eventually_ge_atTop (10:ℝ),
    (tendsto_nat_floor_atTop (α:=ℝ)).eventually (eventually_ge_atTop N)] with P hp hn
  have hP : 0 < P := by linarith
  have hm : ⌊P⌋₊ ≤ ⌊2*P⌋₊ := Nat.floor_mono (by linarith)
  have h1 := (div_lt_iff₀ (by positivity : 0 < ((⌊P⌋₊+1:ℕ):ℝ))).mp
    (hN _ (Nat.le_succ_of_le hn)).2
  have h2 := (lt_div_iff₀ (by positivity : 0 < ((⌊2*P⌋₊+1:ℕ):ℝ))).mp
    (hN _ (Nat.le_succ_of_le (hn.trans hm))).1
  rw [block,Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hm)]
  rw [Nat.cast_add,Nat.cast_one] at h1 h2
  have hu := mul_le_mul_of_nonneg_left (Nat.floor_le hP.le) ha.le
  have hl := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (2*P)) ha
  linarith [mul_le_mul_of_nonneg_left hp ha.le]

variable {q : ℕ}

theorem nonprime_weight (a : ZMod q) {A : ℝ} (ha : 0 < A) :
    ∀ᶠ P : ℝ in atTop, (∑ n ∈ block P, if n.Prime then 0 else residueClass a n) ≤ A/16 * P := by
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp (summable_residueClass_non_primes_div a)
    (A/32) (by positivity)
  filter_upwards [eventually_ge_atTop ((s.sup _root_.id : ℕ):ℝ),eventually_gt_atTop (0:ℝ)] with P hm hp
  have hdis : Disjoint (block P) s := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    have hle : n ≤ s.sup _root_.id := Finset.le_sup (f:=_root_.id) hn'
    exact not_lt.mpr ((Nat.cast_le.mpr hle).trans hm) ((block_iff hp.le).mp hn).1
  have hx := le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using
    (hs (block P) hdis).le : |∑ n ∈ block P, (if n.Prime then 0 else residueClass a n) /
      (n:ℝ)| ≤ A/32)
  rw [show A/16 * P = A/32 * (2*P) by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 2*P))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hl,hu⟩ := (block_iff hp.le).mp hn
  have hn' := hp.trans hl
  have h0 : 0 ≤ (if n.Prime then 0 else residueClass a n) := by
    split
    · exact le_rfl
    · exact residueClass_nonneg _ _
  exact le_trans (div_mul_cancel₀ _ hn'.ne').symm.le
    (mul_le_mul_of_nonneg_left hu (div_nonneg h0 hn'.le))

theorem prime_weight (a : ℕ) {P : ℝ} (hp : 2 ≤ P) :
    (∑ n ∈ block P, residueClass (a:ZMod q) n) ≤
      ((dyadic q a P).card:ℝ) * (2 * Real.log P) +
      (∑ n ∈ block P, if n.Prime then 0 else residueClass (a:ZMod q) n) := by
  have hP : 0 < P := by linarith
  have heq : dyadic q a P = (block P).filter (fun n => n.Prime ∧ n % q = a % q) := by
    ext n
    rw [mem_dyadic,Finset.mem_filter,block_iff hP.le]
    exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩
  have hlog := Real.log_pos (by linarith : 1 < P)
  rw [← nsmul_eq_mul,← Finset.sum_const,heq,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hl,hu⟩ := (block_iff hP.le).mp hn
  by_cases h : n.Prime
  · simp only [h, true_and, if_true, add_zero]
    split
    · apply (residueClass_le _ _).trans
      rw [vonMangoldt_apply_prime h]
      apply (Real.log_le_log (hP.trans hl) hu).trans
      rw [Real.log_mul (by norm_num) hP.ne']
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hp]
    · rename_i hnq
      have hnq' : (n:ZMod q) ≠ (a:ZMod q) := mt (ZMod.natCast_eq_natCast_iff' n a q).mp hnq
      simp [residueClass,hnq']
  · simp [h]

theorem lower_of_weight {a : ℕ} {A : ℝ} (ha : 0 < A)
    (h : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, residueClass (a:ZMod q) i) /
      (N:ℝ)) atTop (𝓝 A)) : Lower q a := by
  refine ⟨A/32,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),dyadic_weight ha h,nonprime_weight (a:ZMod q) ha]
    with P hp h1 h2
  rw [← mul_div_assoc,div_le_iff₀ (Real.log_pos (by linarith : 1 < P))]
  linarith [prime_weight (q:=q) a hp]

end CommonPrime
