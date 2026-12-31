import Dyadic
import PrimeNumberTheoremAnd.Wiener
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}

open ArithmeticFunction ArithmeticFunction.vonMangoldt

theorem pnt_ap {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, residueClass a i) / (N:ℝ))
      atTop (𝓝 (q.totient:ℝ)⁻¹) := by
  have hc : cheby (fun n => (residueClass a n:ℂ)) := by
    obtain ⟨C,hC⟩ := vonMangoldt_cheby
    refine ⟨C,fun N => le_trans ?_ (hC N)⟩
    apply Finset.sum_le_sum
    intro n _
    rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (residueClass_nonneg a n),abs_of_nonneg vonMangoldt_nonneg]
    exact residueClass_le _ _
  have hs (x : ℝ) (hx : 1 < x) : Summable (nterm (fun n => (residueClass a n:ℂ)) x) := by
    have t : LSeriesSummable (fun n => (residueClass a n:ℂ)) (x:ℂ) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re
        ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by norm_cast))
    simpa only [← nterm_eq_norm_term] using t.norm
  apply WienerIkeharaTheorem' (f:=residueClass a) (residueClass_nonneg a) hs hc
    (continuousOn_LFunctionResidueClassAux a)
  simpa only [Complex.ofReal_inv,Complex.ofReal_natCast] using eqOn_LFunctionResidueClassAux ha

/-- No asymptotic assumption: fixed-class lower bound from the proved
    Wiener–Ikehara theorem and Mathlib's Dirichlet L-series. -/
theorem lower_ap {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) : Lower q a := by
  letI : NeZero q := ⟨hq.ne'⟩
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  exact lower_of_weight (inv_pos.mpr ht) (pnt_ap ((ZMod.isUnit_iff_coprime a q).mpr ha))

theorem lower_four : Lower 4 3 := lower_ap (by decide) (by decide)

#print axioms lower_ap
#print axioms lower_four
end CommonPrime
