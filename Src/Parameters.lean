import Spacing
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

def budget : ℕ → ℝ → ℝ
  | 0, B => B^6
  | k+1, B => 4 * (B^4 + 1) * (budget k (B^4))^2

theorem budget_ge (k : ℕ) {B : ℝ} (hB : 1 ≤ B) : 1 ≤ budget k B := by
  induction k generalizing B with
  | zero => exact one_le_pow₀ hB
  | succ k ih =>
    rw [budget]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith [show 0 ≤ B^4 by positivity]))
      (one_le_pow₀ (ih (one_le_pow₀ hB)))

theorem parameters {k : ℕ} {B Y T : ℝ} (hB : 10 ≤ B)
    (hy : budget (k+1) B ≤ Y) (ht : budget (k+1) B ≤ T)
    (hu : budget (k+1) B*T ≤ Y^(k+2)) :
    ∃ H R : ℕ, B^4 ≤ (H:ℝ) ∧ ((H*R:ℕ):ℝ) ≤ Y ∧
      ∀ r : ℕ, R ≤ r → r ≤ H*R →
        budget k (B^4) ≤ T*r/Y ∧ budget k (B^4)*(T*r/Y) ≤ Y^(k+1) := by
  let L := budget k (B^4)
  let H := ⌈B^4⌉₊
  let R := ⌈L*Y/T⌉₊
  have hB0 : 1 ≤ B := by linarith
  have hL : 1 ≤ L := budget_ge k (one_le_pow₀ hB0)
  have hL0 := zero_lt_one.trans_le hL
  have hY := (budget_ge _ hB0).trans hy
  have hY0 := zero_lt_one.trans_le hY
  have hT := zero_lt_one.trans_le ((budget_ge _ hB0).trans ht)
  have hh : (H:ℝ) ≤ B^4+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ B^4)).le
  have hr : (R:ℝ) ≤ L*Y/T + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ L*Y/T)).le
  have h₁ : 2*L^2*H ≤ budget (k+1) B := by
    rw [budget]
    change 2*L^2*H ≤ 4*(B^4+1)*L^2
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg L),mul_nonneg (sq_nonneg L)
      (Nat.cast_nonneg H : (0:ℝ) ≤ H)]
  have h₂ : 2*L*H ≤ budget (k+1) B :=
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith : 2*L ≤ 2*L^2) (Nat.cast_nonneg H)) h₁
  have h₃ : 2*(H:ℝ) ≤ Y := by
    apply le_trans _ (h₂.trans hy)
    nlinarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)]
  refine ⟨H,R,Nat.le_ceil _,?_,?_⟩
  · rw [Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg H)).trans
    have hm : (H:ℝ)*(L*Y/T) ≤ Y/2 := by
      rw [← mul_div_assoc,div_le_iff₀ hT]
      linarith [mul_le_mul_of_nonneg_right (h₂.trans ht) hY0.le]
    linarith
  intro r hl hr'
  constructor
  · have hrl : L*Y/T ≤ (r:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hl)
    rw [le_div_iff₀ hY0,mul_comm T]
    exact (div_le_iff₀ hT).mp hrl
  · have hrh : (r:ℝ) ≤ H * (L*Y/T+1) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg H))
      exact_mod_cast hr'
    have hk : Y ≤ Y^(k+1) := le_self_pow₀ hY (by omega)
    have hlt := (mul_le_mul_of_nonneg_right h₂ hT.le).trans hu
    have hly := mul_le_mul_of_nonneg_right ((h₁.trans hy).trans hk) hY0.le
    change L*(T*r/Y) ≤ _
    rw [← mul_div_assoc,div_le_iff₀ hY0,← pow_succ]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrh hT.le) hL0.le).trans
    rw [show L*(T*(H*(L*Y/T+1))) = L^2*H*Y + L*H*T by field_simp]
    rw [← pow_succ] at hly
    linarith

def cost : ℕ → ℕ
  | 0 => 6
  | k+1 => 8 * cost k + 5

theorem fourth {B : ℝ} (hb : 10 ≤ B) : B ≤ B^4 :=
  le_self_pow₀ (by linarith) (by decide)

theorem budget_le (k : ℕ) {B : ℝ} (hb : 10 ≤ B) : budget k B ≤ B^(cost k) := by
  induction k generalizing B with
  | zero => exact le_rfl
  | succ k ih =>
    have h4 := fourth hb
    have h5 : 4*(B^4+1) ≤ B^5 := by
      rw [show 5 = 4+1 by decide,pow_succ B 4]
      nlinarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ B^4)]
    rw [budget,cost]
    have h := mul_le_mul h5 (pow_le_pow_left₀
      (zero_le_one.trans (budget_ge k (by linarith : 1 ≤ B^4))) (ih (hb.trans h4)) 2)
      (sq_nonneg _) (by linarith)
    apply h.trans
    rw [← pow_mul,← pow_mul,← pow_add]
    exact le_of_eq (by congr 1; ring)

end Osc
end CommonPrime
