import Progressions
import Divisors
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}

open ArithmeticFunction ArithmeticFunction.vonMangoldt

def interval (N : ℕ) := Finset.Ico (3*N+1) (4*N)
def window (N : ℕ) := (interval N).filter (fun p => p.Prime ∧ p%4=3)
def weight := residueClass (3:ZMod 4)

theorem window_weight :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)/4 ≤ ∑ n ∈ interval N, weight n := by
  have t : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, weight i) / (N:ℝ))
      atTop (𝓝 (1/2)) := by
    have h := pnt_ap ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide))
    simpa [weight,show Nat.totient 4 = 2 by decide] using h
  obtain ⟨B,hB⟩ := eventually_atTop.mp (t.eventually
    (Ioo_mem_nhds (by norm_num : (15:ℝ)/32 < 1/2) (by norm_num : (1:ℝ)/2 < 17/32)))
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop 20] with N hN hp
  have hN' : 0 < N := by omega
  have h1 := (div_lt_iff₀ (by positivity : (0:ℝ) < ((3*N+1:ℕ):ℝ))).mp
    (hB _ (show B ≤ 3*N+1 by omega)).2
  have h2 := (lt_div_iff₀ (by positivity : (0:ℝ) < ((4*N:ℕ):ℝ))).mp
    (hB _ (show B ≤ 4*N by omega)).1
  rw [interval,Finset.sum_Ico_eq_sub _ (by omega)]
  push_cast at h1 h2
  linarith [(show (20:ℝ) ≤ N by exact_mod_cast hp)]

theorem window_prime_bound (N : ℕ) (hN : 4 ≤ N) :
    (∑ n ∈ interval N, weight n) ≤
      ((window N).card:ℝ) * (2 * Real.log N) +
      (∑ n ∈ block (2*N), if n.Prime then 0 else weight n) := by
  have hN' : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have hsub : interval N ⊆ block (2*N) := by
    intro n hn
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hn
    apply (block_iff (by positivity)).mpr
    constructor
    · exact_mod_cast (by omega : 2*N < n)
    · rw [← mul_assoc, show (2:ℝ)*2 = 4 by norm_num]
      exact_mod_cast h2.le
  apply le_trans _ (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg hsub (by
    intro n _ _
    split
    · exact le_rfl
    · exact residueClass_nonneg _ _)))
  rw [← nsmul_eq_mul,← Finset.sum_const,window,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
  by_cases h : n.Prime
  · simp only [h, true_and, if_true, add_zero]
    split
    · apply (residueClass_le _ _).trans
      rw [vonMangoldt_apply_prime h]
      have hu' : (n:ℝ) ≤ 4*N := by exact_mod_cast hu.le
      apply (Real.log_le_log (by exact_mod_cast h.pos) hu').trans
      rw [Real.log_mul (by norm_num) hp.ne']
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<4) hN']
    · rename_i hnq
      have hnq' : (n:ZMod 4) ≠ ((3:ℕ):ZMod 4) := mt (ZMod.natCast_eq_natCast_iff' n 3 4).mp hnq
      norm_num at hnq'
      simp [weight,residueClass,hnq']
  · simp [h]

theorem window_many : ∀ᶠ N : ℕ in atTop,
    (N:ℝ) / (16 * Real.log N) ≤ ((window N).card:ℝ) := by
  have ht : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun N => by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,window_weight,ht.eventually
    (nonprime_weight (3:ZMod 4) (by norm_num : (0:ℝ)<1/2))] with N hn hw he
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hl := Real.log_pos (by linarith : (1:ℝ) < N)
  rw [div_le_iff₀ (by positivity)]
  change (∑ n ∈ block (2*N), if n.Prime then 0 else weight n) ≤ _ at he
  linarith [window_prime_bound N hn]

/-- A whole block of N consecutive indices shares one set of prime divisors.
    This statement has no analytic inputs. -/
theorem consecutive :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, (N:ℝ) / (16 * Real.log N) ≤ (S.card:ℝ) ∧
      ∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ 3*N < p ∧ p < 4*N ∧
        ∀ n : ℕ, 2*N ≤ n → n < 3*N →
          p ∣ n.centralBinom ∧ p ∣ catalan n ∧ p ∣ Ratio.oddMiddle n ∧
          ∀ d : ℕ, 2 ≤ d → p ∣ Ratio.multi d n := by
  filter_upwards [window_many] with N h
  refine ⟨window N,h,?_⟩
  intro p hmem
  obtain ⟨hp,hpr,h3⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hp
  refine ⟨hpr,h3,hl,hu,?_⟩
  intro n h1 h2
  have hc : p ≤ n%p + n%p := by rw [Nat.mod_eq_of_lt (by omega : n < p)]; omega
  have hb : p ∣ n.centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
    exact Ratio.carry hpr hc
  have hcat : p ∣ catalan n := by
    rw [Ratio.central_eq] at hb
    exact (hpr.dvd_mul.mp hb).resolve_left (fun hd => by
      have := Nat.le_of_dvd (Nat.succ_pos _) hd
      omega)
  refine ⟨hb,hcat,?_,fun d hd => Ratio.multi_carry hpr hd hc⟩
  rw [Ratio.oddMiddle_eq]
  exact dvd_mul_of_dvd_right hcat _

#print axioms consecutive
end CommonPrime
