import Induction
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

def Portion (q : ℕ) (X : ℝ) (s : Finset ℕ) : Prop :=
  (∀ n ∈ s, X < (n:ℝ) ∧ (n:ℝ) ≤ 2*X) ∧
  ∀ x ∈ s, ∀ y ∈ s, ∀ z : ℕ, x ≤ z → z ≤ y → z%q = x%q → z ∈ s

theorem Portion.tail {q : ℕ} {X : ℝ} {s : Finset ℕ} (hs : Portion q X s) (t : ℕ) :
    Portion q X (s.filter (fun n => t < n)) := by
  refine ⟨fun n hn => hs.1 n (mem_filter.mp hn).1,?_⟩
  intro x hx y hy z h₁ h₂ he
  exact mem_filter.mpr ⟨hs.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z h₁ h₂ he,
    lt_of_lt_of_le (mem_filter.mp hx).2 h₁⟩

theorem change_sign (s : Finset ℕ) (A : ℝ) :
    ‖∑ n ∈ s, wave (A/n)‖ = ‖∑ n ∈ s, wave (|A|/n)‖ := by
  rcases le_total 0 A with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,← Complex.norm_conj (∑ n ∈ s, wave (A/n)),map_sum]
  congr 1
  apply sum_congr rfl
  intro n _
  simpa only [wave_zero,one_mul,zero_sub,neg_div] using (wave_diff 0 (A/n))

theorem fiber_sum {q r : ℕ} {X : ℝ} {s : Finset ℕ} (A : ℝ)
    (hq : 0 < q) (hr : r < q) (hx : 1 ≤ X/(2*q)) (hs : Portion q X s)
    (hm : ∀ n ∈ s, n%q = r) (hne : s.Nonempty) :
    ∃ a b : ℕ, X/(2*q) ≤ (a:ℝ) ∧ (b:ℝ) ≤ 6*(X/(2*q)) ∧
      (∑ n ∈ s, wave (A/n)) = es a b (recip (A/q) ((r:ℝ)/q)) := by
  let x := s.min' hne
  let y := s.max' hne
  have h₁ : x ∈ s := s.min'_mem hne
  have h₂ : y ∈ s := s.max'_mem hne
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hR : (r:ℝ) < q := by exact_mod_cast hr
  have repr (n : ℕ) (hn : n ∈ s) : q*(n/q)+r = n := by
    rw [← hm n hn]; exact Nat.div_add_mod _ _
  have repr' (n : ℕ) (hn : n ∈ s) :
      (q:ℝ)*((n/q:ℕ):ℝ)+r = n := by exact_mod_cast repr n hn
  rw [le_div_iff₀ (by positivity)] at hx
  refine ⟨x/q,y/q+1,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [repr' x h₁,(hs.1 x h₁).1]
  · rw [Nat.cast_add,Nat.cast_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [repr' y h₂,(hs.1 y h₂).2,(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  symm
  unfold es
  apply sum_bij (fun j _ => q*j+r)
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    apply hs.2 x h₁ y h₂
    · exact le_trans (repr x h₁).symm.le (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)
    · exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hu)) _)
        (repr y h₂).le
    · rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hr,hm x h₁]
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel he)
  · intro n hn
    refine ⟨n/q,mem_Ico.mpr ⟨Nat.div_le_div_right (s.min'_le n hn),
      Nat.lt_succ_of_le (Nat.div_le_div_right (s.le_max' n hn))⟩,repr n hn⟩
  · intro j _
    unfold recip
    rw [Nat.cast_add,Nat.cast_mul,div_div]
    congr 2
    rw [mul_add,mul_div_cancel₀ _ hq'.ne']

theorem portion_sum (k : ℕ) {q : ℕ} {X A B : ℝ} {s : Finset ℕ}
    (hq : 0 < q) (hc : coeff k ≤ B) (hB : 10 ≤ B)
    (hx : (k:ℝ)+3 ≤ X/(2*q)) (hy : B^(cost k) ≤ X/(2*q))
    (ht : B^(cost k) ≤ 2*|A|/X)
    (hu : B^(cost k)*(2*|A|/X) ≤ (X/(2*q))^(k+1))
    (hs : Portion q X s) :
    ‖∑ n ∈ s, wave (A/n)‖ ≤ X/B := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hB' : 0 < B := by linarith
  have hx' : 1 ≤ X/(2*q) := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hX : 0 < X := by
    rw [le_div_iff₀ (by positivity)] at hx'
    linarith
  have hmap : ∀ n ∈ s, n%q ∈ range q := fun n _ => mem_range.mpr (Nat.mod_lt _ hq)
  rw [change_sign,← sum_fiberwise_of_maps_to hmap (fun n => wave (|A|/n))]
  apply (norm_sum_le _ _).trans
  have hf (r : ℕ) (hr : r ∈ range q) :
      ‖∑ n ∈ s with n%q = r, wave (|A|/n)‖ ≤ (X/(2*q))/B := by
    let t := s.filter (fun n => n%q = r)
    rcases t.eq_empty_or_nonempty with he|he
    · change ‖∑ n ∈ t, _‖ ≤ _
      rw [he,sum_empty,norm_zero]; positivity
    have ht' : Portion q X t := by
      refine ⟨fun n hn => hs.1 n (mem_filter.mp hn).1,?_⟩
      intro x hx y hy z hl hu he
      exact mem_filter.mpr ⟨hs.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z hl hu he,
        he.trans (mem_filter.mp hx).2⟩
    obtain ⟨a,b,ha,hb,heq⟩ := fiber_sum |A| hq (mem_range.mp hr) hx' ht'
      (fun _ hn => (mem_filter.mp hn).2) he
    rw [heq]
    have e : |A| / (q:ℝ) / (X/(2*q)) = 2*|A|/X := by field_simp
    apply recip_estimate k (by positivity) (by positivity)
      ((div_le_one hq').mpr (by exact_mod_cast (mem_range.mp hr).le)) hx ha hb hc hB hy
    · rwa [e]
    · rwa [e]
  apply (sum_le_sum hf).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp
  linarith

end Osc
end CommonPrime
