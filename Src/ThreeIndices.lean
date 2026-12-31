import Unconditional
open Filter
noncomputable section
namespace CommonPrime

/-- Three independently chosen indices. The same set of primes divides
    all nine values of the three sequences at these indices. -/
theorem three_indices :
    ∀ᶠ N : ℕ in atTop, ∀ x y z : ℕ, N ≤ x → x ≤ N^2 → N ≤ y → y ≤ N^2 →
      N ≤ z → z ≤ N^2 →
      ∃ S : Finset ℕ, Real.sqrt N ≤ (S.card:ℝ) ∧ ∀ p ∈ S,
        p.Prime ∧ p%4 = 3 ∧ Real.sqrt N < (p:ℝ) ∧ p < N ∧
        ∀ n : ℕ, n=x ∨ n=y ∨ n=z →
          p ∣ n.centralBinom ∧ p ∣ catalan n ∧ p ∣ Ratio.oddMiddle n := by
  have he := sun_unconditional (Bool × Bool) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) ≤ 2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he] with N h
  intro x y z hxl hxu hyl hyu hzl hzu
  let v : Bool × Bool → ℕ := fun t => if t.1 then x else if t.2 then y else z
  have hv (t : Bool × Bool) : (N:ℝ)^((1:ℝ)) ≤ (v t:ℝ) ∧ (v t:ℝ) ≤ (N:ℝ)^(2:ℝ) := by
    have hh : N ≤ v t ∧ v t ≤ N^2 := by unfold v; split <;> first | omega | split <;> omega
    rw [Real.rpow_one,Real.rpow_two]
    exact_mod_cast hh
  obtain ⟨S,hs,hh⟩ := h v hv
  rw [← Real.sqrt_eq_rpow] at hs
  refine ⟨S,hs,?_⟩
  intro p hp
  obtain ⟨hpr,h3,hl,hu,hv'⟩ := hh p hp
  rw [← Real.sqrt_eq_rpow] at hl
  rw [Real.rpow_one] at hu
  refine ⟨hpr,h3,hl,by exact_mod_cast hu,?_⟩
  intro n hn
  rcases hn with rfl|rfl|rfl
  · exact hv' (true,true)
  · exact hv' (false,true)
  · exact hv' (false,false)

end CommonPrime
