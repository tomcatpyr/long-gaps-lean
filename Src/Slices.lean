import Rates
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

open ArithmeticFunction

def slice (q a : ℕ) (P : ℝ) (i : ℕ) :=
  (domain P).filter fun j => i*j ∈ block P ∧ (i*j)%q = a%q

variable {q a i j : ℕ} {P : ℝ}

theorem factors (hp : 0 < P) (h : i*j ∈ block P) : i ∈ domain P ∧ j ∈ domain P := by
  have ⟨hl,hu⟩ := (block_iff hp.le).mp h
  have h0 : 0 < i*j := by exact_mod_cast hp.trans hl
  have hi : 0 < i := Nat.pos_of_mul_pos_right h0
  have hj : 0 < j := Nat.pos_of_mul_pos_left h0
  rw [mem_domain hp.le,mem_domain hp.le]
  exact ⟨⟨hi,(Nat.cast_le.mpr (Nat.le_mul_of_pos_right i hj)).trans hu⟩,
    ⟨hj,(Nat.cast_le.mpr (Nat.le_mul_of_pos_left j hi)).trans hu⟩⟩

theorem mem_slice (hp : 0 < P) : j ∈ slice q a P i ↔ i*j ∈ block P ∧ i*j%q = a%q := by
  rw [slice,mem_filter]
  exact ⟨And.right,fun h => ⟨(factors hp h.1).2,h⟩⟩

theorem flip_slice (hp : 0 < P) : j ∈ slice q a P i ↔ i ∈ slice q a P j := by
  rw [mem_slice hp,mem_slice hp,Nat.mul_comm i j]

theorem slice_portion (q a : ℕ) (hp : 0 < P) (hi : 0 < i) :
    Portion q (P/i) (slice q a P i) := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have he (j : ℕ) : j ∈ slice q a P i ↔
      (P/i < (j:ℝ) ∧ (j:ℝ) ≤ 2*(P/i)) ∧ i*j%q = a%q := by
    rw [mem_slice hp,block_iff hp.le,Nat.cast_mul,div_lt_iff₀ hi',← mul_div_assoc,
      le_div_iff₀ hi',mul_comm (j:ℝ)]
  refine ⟨fun n hn => ((he n).mp hn).1,?_⟩
  intro x hx y hy z hl hu heq
  obtain ⟨⟨h₁,_⟩,hm⟩ := (he x).mp hx
  exact (he z).mpr ⟨⟨h₁.trans_le (Nat.cast_le.mpr hl),
    (Nat.cast_le.mpr hu).trans ((he y).mp hy).1.2⟩, (Nat.ModEq.mul_left i heq).trans hm⟩

theorem rearrange (q a : ℕ) (hp : 0 < P) (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ block P with n%q = a%q, ∑ x ∈ n.divisorsAntidiagonal, F x.1 x.2) =
      ∑ i ∈ domain P, ∑ j ∈ slice q a P i, F i j := by
  let s := (block P).filter (fun n => n%q = a%q)
  let t := domain P
  let u := fun n : ℕ => n.divisorsAntidiagonal
  let v := slice q a P
  rw [← sum_sigma s u (fun x : Σ _ : ℕ, ℕ × ℕ => F x.2.1 x.2.2),
    ← sum_sigma t v (fun x : Σ _ : ℕ, ℕ => F x.1 x.2)]
  apply sum_bij (fun x _ => ⟨x.2.1,x.2.2⟩)
  · rintro ⟨n,i,j⟩ hx
    obtain ⟨hn,hd⟩ := mem_sigma.mp hx
    obtain ⟨hb,hq⟩ := mem_filter.mp hn
    have heq : i*j=n := (Nat.mem_divisorsAntidiagonal.mp hd).1
    subst n
    exact mem_sigma.mpr ⟨(factors hp hb).1,(mem_slice hp).mpr ⟨hb,hq⟩⟩
  · rintro ⟨n,i,j⟩ hx ⟨m,k,l⟩ hy he
    have h1 : i*j=n := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
    have h2 : k*l=m := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hy).2).1
    have e1 : i=k := congrArg Sigma.fst he
    have e2 : j=l := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    subst n m k l; rfl
  · rintro ⟨i,j⟩ hy
    obtain ⟨hb,hm⟩ := (mem_slice hp).mp (mem_sigma.mp hy).2
    have h0 : 0 < i*j := by exact_mod_cast hp.trans ((block_iff hp.le).mp hb).1
    exact ⟨⟨i*j,(i,j)⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨hb,hm⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,h0.ne'⟩⟩,rfl⟩
  · exact fun _ _ => rfl

theorem twisted_mul (q a : ℕ) (hp : 0 < P) (w : ℤ) (f g : AF) :
    twisted q a P w (f*g) =
      ∑ i ∈ domain P, (f i:ℂ)* ∑ j ∈ slice q a P i, (g j:ℂ)*wave ((w:ℝ)/i/j) := by
  rw [twisted,← sum_filter]
  simp only [Finset.mul_sum]
  rw [← rearrange q a hp (fun i j => (f i:ℂ)*((g j:ℂ)*wave ((w:ℝ)/i/j)))]
  apply sum_congr rfl
  intro n _
  rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro x hx
  have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
  rw [Complex.ofReal_mul, mul_assoc,div_div,← Nat.cast_mul,he]

end Osc
end CommonPrime
