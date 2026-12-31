import Cover
namespace Ratio
open Finset

/-- Every residue in the prefix list is given two lifts, not all p lifts.
    At most one is forbidden by the second power. -/
def lifts (p : ℕ) (S : Finset ℕ) := S ∪ S.image (fun r => r+p)

def hits (p t s : ℕ) (S : Finset ℕ) : Prop :=
  ∃ r ∈ S, r+t ≡ s [MOD p]
instance (p t s : ℕ) (S : Finset ℕ) : Decidable (hits p t s S) := by
  unfold hits; infer_instance

theorem lift_count {p t s : ℕ} (hp : p.Prime) (S : Finset ℕ) :
    ((lifts p S).filter fun z => ¬ Obstruction p (z+t) s).card ≤
      (lifts p S).card - (if hits p t s S then 1 else 0) := by
  split
  · rename_i h
    obtain ⟨r,hr,hmod⟩ := h
    have exists_good : ∃ z ∈ lifts p S, Obstruction p (z+t) s := by
      by_cases h2 : r+t ≡ s [MOD p^2]
      · refine ⟨r+p,mem_union_right _ (mem_image_of_mem _ hr),?_⟩
        rw [show r+p+t = r+t+p by omega]
        exact transport Nat.ModEq.rfl h2.symm (obstruction_add hp)
      · exact ⟨r,mem_union_left _ hr,hmod,h2⟩
    obtain ⟨z,hz,good⟩ := exists_good
    have hlt : ((lifts p S).filter fun w => ¬ Obstruction p (w+t) s).card <
        (lifts p S).card := by
      apply card_lt_card
      exact ⟨filter_subset _ _, fun he => (mem_filter.mp (he hz)).2 good⟩
    omega
  · simpa using card_filter_le (lifts p S) (fun z => ¬ Obstruction p (z+t) s)

theorem lifts_card (p : ℕ) (S : Finset ℕ) : (lifts p S).card ≤ 2*S.card :=
  calc
    _ ≤ S.card + (S.image fun z => z+p).card := card_union_le _ _
    _ ≤ _ := by have h := card_image_le (s := S) (f := fun z => z+p); omega

/-- A hit is automatic for a prescribed prefix if the remaining sum
    is a multiple of p. No assumption on the quotient modulo p is made. -/
theorem hit_prefix {p t s r rest : ℕ} {S : Finset ℕ} (hr : r ∈ S)
    (hr' : r+t ≡ s [MOD p]) (hd : p ∣ rest) : hits p t (s+rest) S := by
  refine ⟨r,hr,?_⟩
  simpa only [add_zero] using hr'.add hd.modEq_zero_nat.symm

/-- Finite reduction of the gap problem. C enumerates all relevant (shift,
    sum) pairs. The two remaining bounds concern only cardinalities and
    sizes of primes, not the existence of the required progression. -/
theorem finite_gaps {I C : Type} [Fintype I] [Fintype C]
    (A : ℕ → Prop) (h H X L : ℕ) (p : I → ℕ) (labels : I → Finset ℕ)
    (shift total : C → ℕ) (prime : ∀ i, (p i).Prime) (h4 : ∀ i, p i%4=3)
    (inj : Function.Injective p)
    (exhaust : ∀ t < H, ∀ u : Fin h → ℕ, (∀ j, A (u j)) → (∑ j, u j) ≤ 2*X →
      ∃ c, shift c = t ∧ total c = ∑ j, u j)
    (budget : (L+1)*(∏ i, (p i)^2) + H ≤ X)
    (count : (∑ c, ∏ i, ((lifts (p i) (labels i)).card -
      (if hits (p i) (shift c) (total c) (labels i) then 1 else 0))) <
      ∏ i, (lifts (p i) (labels i)).card) :
    ∃ b M : ℕ, M = (∏ i, (p i)^2) ∧ 0 < M ∧ X ≤ b ∧ ∀ k < L, b+M*k+H ≤ 2*X ∧
      ∀ t < H, ∀ u : Fin h → ℕ, (∀ j, A (u j)) → ∀ x y : ℤ,
      (↑(b+M*k+t) : ℤ) ≠ x^2+y^2+↑(∑ j, u j) := by
  let M := ∏ i, (p i)^2
  have pos : 0 < M := prod_pos (fun i _ => pow_pos (prime i).pos 2)
  obtain ⟨b,hb,hn⟩ := sieve p prime h4 inj shift total (fun i => lifts (p i) (labels i))
    (lt_of_le_of_lt (sum_le_sum fun c _ =>
      prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => lift_count (prime i) (labels i))) count)
  change b < M at hb
  change (L+1)*M + H ≤ X at budget
  have hm := Nat.mod_lt X pos
  have hd := Nat.mod_add_div X M
  refine ⟨b+M*(X/M+1),M,rfl,pos,by rw [mul_add,mul_one]; omega,?_⟩
  intro k hk
  have hu : b+M*(X/M+1)+M*k+H ≤ 2*X := by
    have hk' := Nat.mul_le_mul_left M (show k+1 ≤ L by omega)
    rw [mul_add,mul_one] at hk'
    rw [mul_comm (L+1),mul_add,mul_one] at budget
    rw [mul_add,mul_one]
    omega
  refine ⟨hu,?_⟩
  intro t ht u ha x y
  rw [← Int.natAbs_sq x, ← Int.natAbs_sq y]
  suffices b+M*(X/M+1)+M*k+t ≠ x.natAbs^2+y.natAbs^2+∑ j, u j by exact_mod_cast this
  intro eq
  obtain ⟨c,hs,htot⟩ := exhaust t ht u ha (by omega)
  apply hn (X/M+1+k) c x.natAbs y.natAbs
  rw [hs,htot,mul_add _ (X/M+1) k,← add_assoc]
  exact eq

#print axioms finite_gaps
end Ratio
