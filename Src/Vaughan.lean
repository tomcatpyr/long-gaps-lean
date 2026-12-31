import Weighted
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}

open ArithmeticFunction
abbrev AF := ArithmeticFunction ℝ
def cutAt (U : ℕ) (f : AF) : AF :=
  ⟨fun n => if n ≤ U then f n else 0,by simp⟩

def typeIa (U : ℕ) : AF := cutAt U μ * ArithmeticFunction.log
def typeIb (U : ℕ) : AF := cutAt U μ * ζ * cutAt U Λ
def typeII (U : ℕ) : AF := ((μ : AF) - cutAt U μ) * ζ * (Λ - cutAt U Λ)

theorem vaughan (U : ℕ) :
    Λ = typeIa U - typeIb U + cutAt U Λ + typeII U := by
  unfold typeIa typeIb typeII
  rw [← zeta_mul_vonMangoldt,sub_mul (μ : AF),coe_moebius_mul_coe_zeta]
  ring

theorem twist_add (q a : ℕ) (P : ℝ) (w : ℤ) (f g : AF) :
    twisted q a P w (f+g) = twisted q a P w f + twisted q a P w g := by
  unfold twisted
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  split <;> simp [add_mul]

theorem twist_sub (q a : ℕ) (P : ℝ) (w : ℤ) (f g : AF) :
    twisted q a P w (f-g) = twisted q a P w f - twisted q a P w g := by
  unfold twisted
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have hs : (f-g) n = f n - g n := rfl
  split <;> simp [hs, sub_mul]

def param (P : ℝ) : ℕ := ⌊P ^ ((1:ℝ)/4)⌋₊
def component (q a : ℕ) (g : ℕ → AF) (P : ℝ) (w : ℤ) :=
  twisted q a P w (g (param P))

theorem split_twist (q a : ℕ) {P : ℝ} (hp : 1 ≤ P) (w : ℤ) :
    twisted q a P w Λ = component q a typeIa P w - component q a typeIb P w +
      component q a typeII P w := by
  have hz : twisted q a P w (cutAt (param P) Λ) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hn' := ((block_iff (zero_le_one.trans hp)).mp hn).1
    have h₀ := zero_lt_one.trans_le hp
    have hu : ((param P):ℝ) ≤ P :=
      (Nat.floor_le (by positivity : 0 ≤ P^((1:ℝ)/4))).trans
        (Real.rpow_le_self_of_one_le hp (by norm_num))
    have hnu : ¬ n ≤ param P := not_le.mpr (Nat.cast_lt.mp (hu.trans_lt hn'))
    simp [cutAt,hnu]
  rw [vaughan (param P),twist_add,twist_add,twist_sub,hz,add_zero]
  rfl

/-- Analytic targets discharged in TypeTwo.lean. All three are single-frequency sums.
    The term supported on n ≤ U vanishes identically on the interval. -/
structure Bounds (q a : ℕ) : Prop where
  typeOneLog : Negligible (component q a typeIa)
  typeOne : Negligible (component q a typeIb)
  typeTwo : Negligible (component q a typeII)

theorem cancel_of_bounds {q a : ℕ} (h : Bounds q a) : Cancel q a := by
  apply cancel_of_weighted
  intro ξ B hx hb ε he
  have he' : 0 < ε/3 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),h.typeOneLog ξ B hx hb _ he',
    h.typeOne ξ B hx hb _ he', h.typeTwo ξ B hx hb _ he'] with P hp h1 h2 h3
  intro w hl hu
  rw [split_twist q a hp]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  linarith [h1 w hl hu,h2 w hl hu,h3 w hl hu]

end CommonPrime
