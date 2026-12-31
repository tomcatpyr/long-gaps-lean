import Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Combinatorics.Enumerative.Catalan

namespace Ratio

theorem fuss_spec (k n : ℕ) : (k*n+1)*fuss k n = ((k+1)*n).choose n := by
  apply Nat.mul_div_cancel'
  cases n with
  | zero => simp
  | succ n =>
    have hc : Nat.Coprime (k * (n+1)+1) (n+1) := by simp
    apply hc.dvd_of_dvd_mul_right
    rw [Nat.choose_succ_right_eq, Nat.succ_mul, show k*(n+1)+(n+1)-n = k*(n+1)+1 by omega]
    exact Nat.dvd_mul_left _ _

theorem carry {p a b : ℕ} (hp : p.Prime) (h : p ≤ b%p + a%p) :
    p ∣ (a+b).choose b := by
  apply (hp.dvd_iff_one_le_factorization (Nat.choose_pos (by omega : b ≤ a+b)).ne').mpr
  let m := Nat.log p (a+b) + 2
  rw [Nat.factorization_choose' (b := m) hp (by unfold m; omega)]
  apply Finset.card_pos.mpr
  exact ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,by unfold m; omega⟩,
    by simpa only [pow_one] using h⟩⟩

theorem fuss_carry {p k n : ℕ} (hp : p.Prime) (h : p ≤ n%p + (k*n)%p)
    (hg : ¬p ∣ k*n+1) : p ∣ fuss k n := by
  have hc := carry hp h
  rw [← Nat.succ_mul, ← fuss_spec] at hc
  exact (hp.dvd_mul.mp hc).resolve_left hg

theorem multi_small {p n d : ℕ} (hp : p.Prime) (lt : n < p) (le : p ≤ d*n) :
    p ∣ multi d n := by
  have h := Nat.dvd_factorial hp.pos le
  rw [← multi_spec] at h
  exact (hp.dvd_mul.mp h).resolve_left (fun h0 =>
    (not_le_of_gt lt) (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h0)))

theorem multi_carry {p n d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (hc : p ≤ n%p+n%p) :
    p ∣ multi d n := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [multi_step]
    exact dvd_mul_of_dvd_left (by rw [show (1+1)*n = n+n by ring]; exact carry hp hc) _
  | succ d _ ih =>
    rw [multi_step]
    exact dvd_mul_of_dvd_right ih _

def oddMiddle (n : ℕ) := (2*n+1).choose n

theorem oddMiddle_eq (n : ℕ) : oddMiddle n = (2*n+1) * catalan n := by
  apply Nat.mul_right_cancel (Nat.succ_pos n)
  unfold oddMiddle
  rw [mul_assoc, mul_comm (catalan n), succ_mul_catalan_eq_centralBinom,
      Nat.centralBinom_eq_two_mul_choose, mul_comm (2*n+1)]
  simpa only [show 2*n+1-n = n+1 by omega] using (Nat.choose_mul_succ_eq (2*n) n).symm

theorem central_eq (n : ℕ) : n.centralBinom = (n+1)*catalan n :=
  (succ_mul_catalan_eq_centralBinom n).symm

theorem catalan_step (n : ℕ) :
    (n+2)*catalan (n+1) = (4*n+2)*catalan n := by
  apply Nat.mul_left_cancel (Nat.succ_pos n)
  rw [show n+2=n+1+1 by omega, succ_mul_catalan_eq_centralBinom, Nat.succ_mul_centralBinom_succ,
    central_eq n, Nat.succ_eq_add_one]
  ring

theorem odd_step (n : ℕ) :
    (n+2)*oddMiddle (n+1) = (4*n+6)*oddMiddle n := by
  rw [oddMiddle_eq, oddMiddle_eq, mul_left_comm (n+2), catalan_step]; ring

theorem fuss2_fac (n : ℕ) :
    fuss 2 n * n.factorial * (2*n+1).factorial = (3*n).factorial := by
  rw [Nat.factorial_succ]
  calc
    _ = ((2*n+1)*fuss 2 n) * (2*n).factorial * n.factorial := by ring
    _ = _ := by
      rw [fuss_spec, Nat.succ_mul]
      exact Nat.add_choose_mul_factorial_mul_factorial _ _

theorem fuss2_step (n : ℕ) :
    (2*(n+1)*(2*n+3))*fuss 2 (n+1) = (3*(3*n+2)*(3*n+1))*fuss 2 n := by
  have h := fuss2_fac (n+1)
  rw [show 2*(n+1)+1 = 2*n+1+1+1 by ring, show 3*(n+1) = 3*n+1+1+1 by ring,
    Nat.factorial_succ n, Nat.factorial_succ (2*n+1+1), Nat.factorial_succ (2*n+1),
    Nat.factorial_succ (3*n+1+1), Nat.factorial_succ (3*n+1), Nat.factorial_succ (3*n),
    ← fuss2_fac n] at h
  apply Nat.mul_right_cancel (show 0 < (n+1)*n.factorial*(2*n+1).factorial by positivity)
  convert h using 1 <;> ring

structure Rule (f : ℕ → ℕ) (step : ℕ → ℕ → ℕ) : Prop where
  init : f 0 = 1
  next : ∀ n, f (n+1) = step n (f n)
  mono : Monotone f

theorem of_ratio (f a b : ℕ → ℕ) (init : f 0 = 1)
    (law : ∀ n, b n * f (n+1) = a n * f n)
    (hb : ∀ n, 0 < b n) (hle : ∀ n, b n ≤ a n) :
    Rule f (fun n v => (a n * v) / b n) := by
  refine ⟨init, fun n => Nat.eq_div_of_mul_eq_right (hb n).ne' (law n), ?_⟩
  apply monotone_nat_of_le_succ
  intro n
  apply Nat.le_of_mul_le_mul_left _ (hb n)
  rw [law]
  exact Nat.mul_le_mul_right _ (hle n)

def stepB (n v : ℕ) := 2*(2*n+1)*v/(n+1)
def stepC (n v : ℕ) := (4*n+2)*v/(n+2)
def stepD (n v : ℕ) := (4*n+6)*v/(n+2)
def stepF (n v : ℕ) := 3*(3*n+2)*(3*n+1)*v/(2*(n+1)*(2*n+3))
theorem ruleB : Rule Nat.centralBinom stepB :=
  of_ratio _ (fun n => 2*(2*n+1)) (fun n => n+1) rfl Nat.succ_mul_centralBinom_succ
    (by intro; dsimp; omega) (by intro; dsimp; omega)
theorem ruleC : Rule catalan stepC :=
  of_ratio _ (fun n => 4*n+2) (fun n => n+2) catalan_zero catalan_step
    (by intro; dsimp; omega) (by intro; dsimp; omega)
theorem ruleD : Rule oddMiddle stepD :=
  of_ratio _ (fun n => 4*n+6) (fun n => n+2) rfl odd_step
    (by intro; dsimp; omega) (by intro; dsimp; omega)
theorem ruleF : Rule (fuss 2) stepF :=
  of_ratio _ (fun n => 3*(3*n+2)*(3*n+1)) (fun n => 2*(n+1)*(2*n+3)) rfl fuss2_step
    (by intro n; positivity) (by intro n; nlinarith)

#print axioms multi_carry
#print axioms fuss_carry
#print axioms ruleF
end Ratio
