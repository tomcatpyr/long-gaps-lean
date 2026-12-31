import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- Exact arithmetic for equal-block multinomial coefficients and sums of two squares. -/
namespace Ratio

def multi (d n : ℕ) := (d*n).factorial / n.factorial^d

def fuss (k n : ℕ) := ((k+1)*n).choose n / (k*n+1)

private def blocks (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => ((d+1)*n).choose n * blocks n d

private theorem blocks_spec (n d : ℕ) :
    n.factorial^d * blocks n d = (d*n).factorial := by
  induction d with
  | zero => simp [blocks]
  | succ d ih =>
    rw [blocks, pow_succ, Nat.succ_mul]
    calc
      _ = (d*n+n).choose n * (n.factorial^d * blocks n d) * n.factorial := by ring
      _ = _ := by rw [ih, Nat.add_choose_mul_factorial_mul_factorial]

private theorem blocks_eq (n d : ℕ) : blocks n d = multi d n :=
  Nat.eq_div_of_mul_eq_right (pow_ne_zero d (Nat.factorial_ne_zero n)) (blocks_spec n d)

theorem multi_spec (d n : ℕ) : n.factorial^d * multi d n = (d*n).factorial := by
  rw [← blocks_eq, blocks_spec]

theorem multi_step (d n : ℕ) :
    multi (d+1) n = ((d+1)*n).choose n * multi d n := by
  rw [← blocks_eq, ← blocks_eq, blocks]

theorem blocks_choose_dvd (d n : ℕ) (hn : 0 < n) :
    d+1 ∣ ((d+1)*n).choose n := by
  cases n with
  | zero => omega
  | succ n =>
    have h := Nat.succ_mul_choose_eq (d * (n+1) + n) n
    rw [Nat.succ_mul, ← Nat.add_assoc]
    refine ⟨(d*(n+1)+n).choose n, Nat.mul_right_cancel (Nat.succ_pos n) ?_⟩
    rw [← h]
    simp only [Nat.succ_eq_add_one]
    ring

theorem factorial_dvd_multi (d n : ℕ) (hn : 0 < n) : d.factorial ∣ multi d n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, multi_step]
    exact Nat.mul_dvd_mul (blocks_choose_dvd d n hn) ih

theorem eight_dvd_multi (d n : ℕ) (hd : 4 ≤ d) (hn : 0 < n) : 8 ∣ multi d n :=
  dvd_trans (by decide : 8 ∣ Nat.factorial 4)
    ((Nat.factorial_dvd_factorial hd).trans (factorial_dvd_multi d n hn))

theorem square_factor {p x y : ℕ} (hp : p.Prime) (h4 : p % 4 = 3)
    (hd : p ∣ x^2 + y^2) : p^2 ∣ x^2 + y^2 := by
  by_cases h : x^2 + y^2 = 0
  · rw [h]; exact dvd_zero _
  have hle := (hp.dvd_iff_one_le_factorization h).mp hd
  have he := (Nat.eq_sq_add_sq_iff (n := x^2+y^2)).mp ⟨x,y,rfl⟩ hp h4
  apply (hp.pow_dvd_iff_le_factorization h).mpr
  rw [Nat.factorization_def _ hp] at hle ⊢
  obtain ⟨m,hm⟩ := he
  omega

def Allowed (D u : ℕ) : Prop := u = 0 ∨ ∃ d n : ℕ, D ≤ d ∧ u = multi d n

theorem allowed_mod (u : ℕ) (hu : Allowed 4 u) : u = 1 ∨ 8 ∣ u := by
  rcases hu with rfl | ⟨d,n,hd,rfl⟩
  · right; exact dvd_zero _
  cases n with
  | zero => left; simp [multi]
  | succ n => exact Or.inr (eight_dvd_multi _ _ hd (Nat.succ_pos n))

theorem square_mod8 (x : ℕ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  rw [sq, Nat.mul_mod]
  have h := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases x % 8 <;> decide

theorem forced_ones {x y u v N : ℕ} (hN : N % 8 = 7)
    (hu : Allowed 4 u) (hv : Allowed 4 v)
    (eq : N = x^2+y^2+u+v) : u = 1 ∧ v = 1 := by
  have su := allowed_mod u hu
  have sv := allowed_mod v hv
  rw [Nat.dvd_iff_mod_eq_zero] at su sv
  have sx := square_mod8 x
  have sy := square_mod8 y
  omega

theorem seven_iff {N : ℕ} (hN : N % 8 = 7) :
    (∃ x y u v : ℕ, Allowed 4 u ∧ Allowed 4 v ∧ N = x^2+y^2+u+v) ↔
    (∃ x y : ℕ, N-2 = x^2+y^2) := by
  constructor
  · rintro ⟨x,y,u,v,hu,hv,eq⟩
    obtain ⟨rfl,rfl⟩ := forced_ones hN hu hv eq
    exact ⟨x,y,by omega⟩
  · rintro ⟨x,y,h⟩
    have h1 : Allowed 4 1 := Or.inr ⟨4,0,le_rfl, by simp [multi]⟩
    exact ⟨x,y,1,1,h1,h1,by omega⟩

theorem two_progressions (t : ℕ) (x y : ℤ) {u v : ℕ}
    (hu : Allowed 4 u) (hv : Allowed 4 v) :
    (72*(t:ℤ)+23 ≠ x^2+y^2+u+v) ∧ (72*(t:ℤ)+71 ≠ x^2+y^2+u+v) := by
  have hn : ∀ N : ℕ, (N = 72*t+23 ∨ N = 72*t+71) →
      N ≠ x.natAbs^2+y.natAbs^2+u+v := by
    intro N hN eq
    have hmod : N % 8 = 7 := by omega
    obtain ⟨rfl,rfl⟩ := forced_ones hmod hu hv eq
    have h3 : 3 ∣ x.natAbs^2+y.natAbs^2 := by omega
    have h9 := square_factor (by decide : Nat.Prime 3) (by decide) h3
    norm_num at h9
    omega
  rw [← Int.natAbs_sq x, ← Int.natAbs_sq y]
  constructor
  · exact_mod_cast hn (72*t+23) (Or.inl rfl)
  · exact_mod_cast hn (72*t+71) (Or.inr rfl)

#print axioms factorial_dvd_multi
#print axioms seven_iff
#print axioms two_progressions
end Ratio
