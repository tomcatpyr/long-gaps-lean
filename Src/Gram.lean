import First
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

theorem wave_diff (x y : ℝ) : wave x * conj (wave y) = wave (x-y) := by
  rw [wave_sub]
  congr 1
  unfold wave tau
  rw [← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  congr 1
  ring

def corr (s : Finset ℕ) (u v : ℕ → ℂ) := ∑ n ∈ s, u n * conj (v n)

theorem corr_comm (s : Finset ℕ) (u v : ℕ → ℂ) :
    ‖corr s u v‖ = ‖corr s v u‖ := by
  rw [← Complex.norm_conj (corr s u v)]
  simp only [corr,map_sum,map_mul,starRingEnd_self_apply]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem cs (s : Finset ℕ) (f : ℕ → ℂ) :
    ‖∑ n ∈ s, f n‖^2 ≤ (s.card:ℝ) * ∑ n ∈ s, ‖f n‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun n => ‖f n‖)

theorem gram_bound (s t : Finset ℕ) (g : ℕ → ℕ → ℂ) :
    ‖∑ i ∈ t, ∑ n ∈ s, g i n‖^2 ≤ (s.card:ℝ) *
      ∑ i ∈ t, ∑ j ∈ t, ‖corr s (g i) (g j)‖ := by
  rw [Finset.sum_comm (s:=t) (t:=s)]
  apply (cs _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (↑(∑ n ∈ s, ‖∑ i ∈ t, g i n‖^2) : ℂ) =
      ∑ i ∈ t, ∑ j ∈ t, corr s (g i) (g j) := by
    simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,
      Finset.sum_mul,corr]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [← Complex.norm_of_nonneg (by positivity : 0 ≤ ∑ n ∈ s, ‖∑ i ∈ t, g i n‖^2),he]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

def pad (a b : ℕ) (f : ℕ → ℝ) (t n : ℕ) : ℂ :=
  if n+t ∈ Ico a b then wave (f (n+t)) else 0

theorem pad_sum {a b t : ℕ} (f : ℕ → ℝ) (ht : t ≤ a) :
    ∑ n ∈ range b, pad a b f t n = es a b f := by
  unfold pad es
  rw [← Finset.sum_filter]
  apply sum_bij (fun n _ => n+t)
  · exact fun _ h => (mem_filter.mp h).2
  · intro i _ j _ he
    omega
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    exact ⟨n-t, mem_filter.mpr ⟨mem_range.mpr (by omega),
      mem_Ico.mpr (by omega)⟩, by omega⟩
  · exact fun _ _ => rfl

theorem pad_corr {a b t : ℕ} (f : ℕ → ℝ) (ht : t ≤ a) (h : ℕ) :
    corr (range b) (pad a b f t) (pad a b f (t+h)) = es a (b-h) (diff f h) := by
  have eq (n : ℕ) : pad a b f t n * conj (pad a b f (t+h) n) =
      if n+t ∈ Ico a (b-h) then wave (diff f h (n+t)) else 0 := by
    unfold pad diff
    simp only [mem_Ico,← Nat.add_assoc]
    split <;> split <;> split <;> first | omega | simp [wave_diff]
  unfold corr es
  simp_rw [eq]
  rw [← Finset.sum_filter]
  apply sum_bij (fun n _ => n+t)
  · exact fun _ hm => (mem_filter.mp hm).2
  · intro i _ j _ he
    omega
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    exact ⟨n-t, mem_filter.mpr ⟨mem_range.mpr (by omega),
      mem_Ico.mpr (by omega)⟩, by omega⟩
  · exact fun _ _ => rfl

theorem trivial_es (a b : ℕ) (f : ℕ → ℝ) : ‖es a b f‖ ≤ b := by
  apply (norm_sum_le _ _).trans
  simp only [norm_wave,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
  exact_mod_cast Nat.sub_le b a

end Osc
end CommonPrime
