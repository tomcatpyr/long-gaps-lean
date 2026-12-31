import TypeOne
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

theorem negligible_of_ctx {q : ℕ} (hq : 0 < q) (F : ℝ → ℤ → ℂ)
    (h : ∀ {P w Z}, Context q P w Z → ‖F P w‖ ≤ P/Z) : Negligible F := by
  intro ξ B hx _ ε he
  obtain ⟨d,hd,hctx⟩ := rates (B:=B) hq hx
  filter_upwards [hctx,(tendsto_rpow_atTop hd).eventually
    (eventually_ge_atTop (1/ε))] with P hc hP
  intro w hl hu
  have hh := hc w hl hu
  apply (h hh).trans
  rw [div_le_iff₀ hh.zpos]
  have := (div_le_iff₀' he).mp hP
  linarith [mul_le_mul_of_nonneg_right this hh.pos.le]

theorem typeIa_bound {q : ℕ} (hq : 0 < q) (a : ℕ) :
    Negligible (component q a typeIa) :=
  negligible_of_ctx hq _ fun h => h.one_log a

theorem typeIb_bound {q : ℕ} (hq : 0 < q) (a : ℕ) :
    Negligible (component q a typeIb) :=
  negligible_of_ctx hq _ fun h => h.one_plain a

#print axioms typeIa_bound
#print axioms typeIb_bound

end Osc
end CommonPrime
