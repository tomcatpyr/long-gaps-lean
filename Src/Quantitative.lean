import Weights

namespace Ratio
open Finset Filter

theorem enough_hits {I : Type} [Fintype I] (p : I → ℕ) (S : I → Finset ℕ)
    (t s : ℕ) (K : ℝ) (J : Finset I) (e : ℕ)
    (he : 0 < e) (hne : ∀ i, (S i).Nonempty)
    (hit : ∀ i ∈ J, hits (p i) t s (S i) ∧ (S i).card ≤ e)
    (large : K * (2*e) < (J.card : ℝ)) :
    K < ∑ i, weight (p i) t s (S i) := by
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  calc
    K < ∑ _i ∈ J, (1:ℝ)/(2*e) := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)]
      exact large
    _ ≤ ∑ i ∈ J, weight (p i) t s (S i) := by
      apply sum_le_sum
      intro i hi
      have hs : 0 < ((S i).card:ℝ) := by exact_mod_cast (hne i).card_pos
      rw [weight, if_pos (hit i hi).1]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (hit i hi).2) (by norm_num))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro i _ _; unfold weight; split <;> positivity)

/-- The remaining finite inputs. A label set contains possible prefix sums
    minus the shift, reduced modulo the corresponding prime. No arithmetic
    progression or nonrepresentation is assumed here. -/
def Supply (A : ℕ → Prop) (h H X L q : ℕ) : Prop :=
  ∃ (m n : ℕ) (p : Fin m → ℕ) (labels : Fin m → Finset ℕ) (shift total : Fin n → ℕ),
    0 < n ∧ (∀ i, (p i).Prime) ∧ (∀ i, p i % 4 = 3) ∧ Function.Injective p ∧
    (∀ i, (labels i).Nonempty) ∧
    (∀ t < H, ∀ u : Fin h → ℕ, (∀ j, A (u j)) → (∑ j, u j) ≤ 2*X →
      ∃ c, shift c = t ∧ total c = ∑ j, u j) ∧
    (∏ i, (p i)^2).Coprime q ∧
    (q*L+1)*(∏ i, (p i)^2) + H ≤ X ∧
    (∀ c, ∃ (J : Finset (Fin m)) (e : ℕ), 0 < e ∧
      (∀ i ∈ J, hits (p i) (shift c) (total c) (labels i) ∧ (labels i).card ≤ e) ∧
      Real.log (n : ℝ) * (2*e) < (J.card : ℝ))

def GapsIn (A : ℕ → Prop) (h H X L q r : ℕ) : Prop :=
  ∃ b M : ℕ, 0 < M ∧ X ≤ b ∧ ∀ k < L, b+M*k ≡ r [MOD q] ∧ b+M*k+H ≤ 2*X ∧
    ∀ t < H, ∀ u : Fin h → ℕ, (∀ j, A (u j)) → ∀ x y : ℤ,
    (↑(b+M*k+t) : ℤ) ≠ x^2+y^2+↑(∑ j, u j)

theorem from_supply {A : ℕ → Prop} {h H X L q : ℕ} (hq : 0<q) (r : ℕ)
    (supply : Supply A h H X L q) : GapsIn A h H X L q r := by
  obtain ⟨m,n,p,S,shift,total,hn,hp,h4,hinj,hs,hcov,hco,hbd,hw⟩ := supply
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hscore : ∀ c, Real.log (Fintype.card (Fin n) : ℝ) <
      ∑ i, weight (p i) (shift c) (total c) (S i) := by
    intro c
    rw [Fintype.card_fin]
    obtain ⟨J,e,he,hj,hl⟩ := hw c
    exact enough_hits p S _ _ _ J e he hs hj hl
  obtain ⟨b,M,hM,hpos,hb,hg⟩ := finite_gaps A h H X (q*L) p S shift total hp h4 hinj hcov hbd
    (exponential_cover p S shift total hs hscore)
  have cop : M.Coprime q := hM.symm ▸ hco
  obtain ⟨j,hj,hres⟩ := align hpos hq cop b r
  refine ⟨b+M*j,M*q,Nat.mul_pos hpos hq,by omega,?_⟩
  intro k hk
  have hidx : j+q*k < q*L := by
    have hle := Nat.mul_le_mul_left q (show k+1 ≤ L by omega)
    rw [mul_add, mul_one] at hle
    omega
  have heq : b+M*j+M*q*k = b+M*(j+q*k) := by ring
  refine ⟨?_, heq.symm ▸ (hg _ hidx).1, ?_⟩
  · have hd : q ∣ M*q*k := dvd_mul_of_dvd_left (dvd_mul_left _ _) k
    simpa only [add_zero] using hres.add hd.modEq_zero_nat
  · rw [heq]; exact (hg _ hidx).2

noncomputable def gapLen (δ : ℝ) (X : ℕ) : ℕ := ⌊(Real.log (X:ℝ)) ^ δ⌋₊
noncomputable def starts (η : ℝ) (X : ℕ) : ℕ :=
  ⌈(X:ℝ) * Real.exp (-((Real.log (X:ℝ)) ^ η))⌉₊

/-- Conditional asymptotic conclusion for integral scales X.
    The analytic hypothesis is explicit and must be proved for each family. -/
theorem conditional_main (A : ℕ → Prop) (h : ℕ) (δ η : ℝ) (q r : ℕ) (hq : 0<q)
    (analytic : ∀ᶠ X : ℕ in atTop, Supply A h (gapLen δ X) X (starts η X) q) :
    ∀ᶠ X : ℕ in atTop, GapsIn A h (gapLen δ X) X (starts η X) q r :=
  analytic.mono fun _ hX => from_supply hq r hX

#print axioms from_supply
#print axioms conditional_main
end Ratio
