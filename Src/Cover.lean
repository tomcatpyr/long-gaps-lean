import Basic
import Mathlib.Data.Fintype.Pi

namespace Ratio
open Finset

/-- One prime excludes the proposed addend sum s at target N. -/
def Obstruction (p N s : ℕ) : Prop := N ≡ s [MOD p] ∧ ¬ N ≡ s [MOD p^2]

theorem no_squares {p N s : ℕ} (hp : p.Prime) (h4 : p%4 = 3)
    (h : Obstruction p N s) (x y : ℕ) : N ≠ x^2+y^2+s := by
  intro he
  subst N
  have hd : p ∣ x^2+y^2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_right_cancel' s
    simpa only [zero_add] using h.1
  apply h.2
  simpa only [zero_add] using (square_factor hp h4 hd).modEq_zero_nat.add_right s

theorem transport {p N M s r : ℕ} (a : M ≡ N [MOD p^2]) (b : s ≡ r [MOD p^2])
    (h : Obstruction p N r) : Obstruction p M s := by
  have d : p ∣ p^2 := by rw [sq]; exact dvd_mul_right _ _
  exact ⟨(a.of_dvd d).trans (h.1.trans (b.symm.of_dvd d)),
    fun hm => h.2 (a.symm.trans (hm.trans b))⟩

theorem obstruction_add {p s : ℕ} (hp : p.Prime) : Obstruction p (s+p) s := by
  constructor
  · simp [Nat.ModEq]
  · intro h
    have hd : p^2 ∣ p := by
      apply Nat.modEq_zero_iff_dvd.mp
      apply Nat.ModEq.add_left_cancel' s
      simpa only [add_zero] using h
    have hlt : p < p^2 := by
      simpa [sq] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hp.pos hd)

/-- CRT with a certified positive period and the full progression of solutions. -/
theorem progression {I : Type} [Fintype I] (p a : I → ℕ)
    (prime : ∀ i, (p i).Prime) (inj : Function.Injective p) :
    ∃ b : ℕ, b < ∏ i, (p i)^2 ∧
      ∀ (k : ℕ) (i : I), b + (∏ j, (p j)^2)*k ≡ a i [MOD (p i)^2] := by
  let m := fun i => (p i)^2
  have nz : ∀ i ∈ (univ : Finset I), m i ≠ 0 := fun i _ => pow_ne_zero _ (prime i).ne_zero
  have cop : Set.Pairwise (↑(univ : Finset I)) (Function.onFun Nat.Coprime m) :=
    fun i _ j _ h => Nat.coprime_pow_primes 2 2 (prime i) (prime j) (inj.ne h)
  let c := Nat.chineseRemainderOfFinset a m univ nz cop
  refine ⟨c.val, Nat.chineseRemainderOfFinset_lt_prod a m nz cop, ?_⟩
  intro k i
  have hd : m i ∣ (∏ j, m j)*k := dvd_mul_of_dvd_left (dvd_prod_of_mem m (mem_univ i)) k
  exact ((c.property i (mem_univ i)).add hd.modEq_zero_nat).trans (by rw [add_zero])

/-- Exact finite union bound for a product of independent, not necessarily
    identically sized, sets of residue choices. -/
theorem choose_cover {I C : Type} [Fintype I] [Fintype C] (choices : I → Finset ℕ)
    (good : C → I → ℕ → Prop) [∀ c i, DecidablePred (good c i)]
    (small : (∑ c, ∏ i, ((choices i).filter fun a => ¬ good c i a).card) <
      ∏ i, (choices i).card) :
    ∃ a : I → ℕ, (∀ i, a i ∈ choices i) ∧ ∀ c, ∃ i, good c i (a i) := by
  classical
  let bad := fun c => Fintype.piFinset (fun i => (choices i).filter fun a => ¬ good c i a)
  have hlt : (univ.biUnion bad).card < (Fintype.piFinset choices).card := by
    apply lt_of_le_of_lt card_biUnion_le
    simpa only [bad, Fintype.card_piFinset] using small
  obtain ⟨a,ha,hb⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a,Fintype.mem_piFinset.mp ha,?_⟩
  intro c
  by_contra! h
  exact hb (mem_biUnion.mpr ⟨c,mem_univ c,Fintype.mem_piFinset.mpr fun i =>
    mem_filter.mpr ⟨Fintype.mem_piFinset.mp ha i,h i⟩⟩)

instance (p N s : ℕ) : Decidable (Obstruction p N s) := by unfold Obstruction; infer_instance

/-- C indexes the pairs (shift, sum). The finite sieve is exact:
    a bound on the number of failing assignments yields a simultaneous
    gap obstruction, uniformly along one progression. -/
theorem sieve {I C : Type} [Fintype I] [Fintype C] (p : I → ℕ)
    (prime : ∀ i, (p i).Prime) (h4 : ∀ i, p i % 4 = 3) (inj : Function.Injective p)
    (shift total : C → ℕ) (choices : I → Finset ℕ)
    (small : (∑ c, ∏ i, ((choices i).filter fun a =>
      ¬ Obstruction (p i) (a + shift c) (total c)).card) < ∏ i, (choices i).card) :
    ∃ b : ℕ, b < ∏ i, (p i)^2 ∧ ∀ (k : ℕ) (c : C) (x y : ℕ),
      b + (∏ i, (p i)^2)*k + shift c ≠ x^2+y^2+total c := by
  obtain ⟨a,_,ha⟩ := choose_cover choices
    (fun c i z => Obstruction (p i) (z + shift c) (total c)) small
  obtain ⟨b,hb,hr⟩ := progression p a prime inj
  refine ⟨b,hb,?_⟩
  intro k c x y
  obtain ⟨i,hi⟩ := ha c
  exact no_squares (prime i) (h4 i) (transport ((hr k i).add_right _) (Nat.ModEq.refl _) hi) x y

#print axioms sieve
end Ratio
