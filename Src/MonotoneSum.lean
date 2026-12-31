import Residue
import Vaughan
import Mathlib.NumberTheory.Harmonic.Bounds
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

def domain (P : ℝ) := Icc 1 ⌊2*P⌋₊
theorem mem_domain {P : ℝ} (hp : 0 ≤ P) {n : ℕ} :
    n ∈ domain P ↔ 1 ≤ n ∧ (n:ℝ) ≤ 2*P := by
  rw [domain,mem_Icc]
  exact and_congr_right fun _ => ⟨fun h => (Nat.cast_le.mpr h).trans
    (Nat.floor_le (by positivity)),Nat.le_floor⟩

theorem partial_sum (s : Finset ℕ) (f : ℕ → ℂ) (g : ℕ → ℝ)
    (hg : Monotone g) (hg0 : g 0 = 0) {M : ℕ} (hM : ∀ n ∈ s, n ≤ M)
    {D : ℝ} (hs : ∀ t : ℕ, ‖∑ n ∈ s with t < n, f n‖ ≤ D) :
    ‖∑ n ∈ s, (g n:ℂ)*f n‖ ≤ g M*D := by
  have he : (∑ n ∈ s, (g n:ℂ)*f n) =
      ∑ t ∈ range M, ((g (t+1)-g t:ℝ):ℂ)*(∑ n ∈ s with t < n, f n) := by
    simp_rw [sum_filter,Finset.mul_sum]
    rw [Finset.sum_comm (s:=range M)]
    apply sum_congr rfl
    intro n hn
    simp only [mul_ite,mul_zero,← sum_filter,← Finset.sum_mul,← Complex.ofReal_sum]
    have eq : (range M).filter (fun t => t < n) = range n := by
      ext t; simp only [mem_filter,mem_range]; have := hM n hn; omega
    rw [eq,sum_range_sub,hg0,sub_zero]
  rw [he]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum (g:=fun t => (g (t+1)-g t)*D) ?_)
  · rw [← Finset.sum_mul,sum_range_sub,hg0,sub_zero]
  intro t _
  have ht := sub_nonneg.mpr (hg (Nat.le_succ t))
  rw [norm_mul, Complex.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (hs t) ht

theorem log_mono_nat : Monotone (fun n : ℕ => Real.log n) := by
  intro m n h
  rcases eq_or_ne m 0 with rfl|hm
  · simp only [Nat.cast_zero,Real.log_zero]
    rcases eq_or_ne n 0 with rfl|hn
    · simp
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

def fourthRoot (P : ℝ) := P^((1:ℝ)/4)

/-- X is the length scale of the remaining summation variable. -/
def Saving (q : ℕ) (P : ℝ) (w : ℤ) (Z : ℝ) : Prop :=
  ∀ X A : ℝ, fourthRoot P ≤ 2*X →
    |(w:ℝ)| / P ≤ Z^12 * (|A|/X) → |A|/X ≤ 2*(|(w:ℝ)| / P) →
    ∀ s : Finset ℕ, Portion q X s → ‖∑ m ∈ s, wave (A/m)‖ ≤ X/Z^12

structure Context (q : ℕ) (P : ℝ) (w : ℤ) (Z : ℝ) : Prop where
  hp : 1 ≤ P
  hz : 100 ≤ Z
  room : 2 * Z^12 ≤ fourthRoot P
  log : 1 + Real.log (2*P) ≤ Z
  divs : ∀ n ∈ domain P, (n.divisors.card:ℝ) ≤ Z
  saving : Saving q P w Z

variable {q : ℕ} {P Z : ℝ} {w : ℤ}
theorem Context.pos (h : Context q P w Z) : 0 < P := zero_lt_one.trans_le h.hp
theorem Context.zpos (h : Context q P w Z) : 0 < Z := lt_of_lt_of_le (by norm_num) h.hz

theorem Context.log_bound (h : Context q P w Z) {n : ℕ} (hn : n ∈ domain P) :
    Real.log n ≤ Z := by
  obtain ⟨hl,hu⟩ := (mem_domain h.pos.le).mp hn
  exact (Real.log_le_log (by positivity) hu).trans (by linarith [h.log])

theorem last_mem (h : 1 ≤ P) : ⌊2*P⌋₊ ∈ domain P := by
  rw [domain,mem_Icc]
  exact ⟨Nat.le_floor (by push_cast; linarith),le_rfl⟩

theorem Context.harmonic (h : Context q P w Z) :
    (∑ n ∈ domain P, (n:ℝ)⁻¹) ≤ Z := by
  have hl := (mem_domain h.pos.le).mp (last_mem h.hp)
  have hlog := Real.log_le_log (by exact_mod_cast hl.1 : (0:ℝ)< ⌊2*P⌋₊) hl.2
  have he := harmonic_le_one_add_log ⌊2*P⌋₊
  rw [harmonic_eq_sum_Icc] at he
  push_cast at he
  unfold domain
  exact he.trans ((add_le_add le_rfl hlog).trans h.log)

end Osc
end CommonPrime
