import Flexible
import Sequences
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type} [Fintype D] {ι : Type} {l : Filter ι}

open Ratio

theorem fract_mod (n p : ℕ) (hp : 0 < p) :
    Int.fract ((n:ℝ)/p) = ((n%p:ℕ):ℝ)/p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have eq : (n:ℝ) / p = ((n%p:ℕ):ℝ) / p + ((n/p:ℕ):ℝ) := by
    have e : ((n%p:ℕ):ℝ) + (p:ℝ)*((n/p:ℕ):ℝ) = n := by exact_mod_cast Nat.mod_add_div n p
    rw [← e,add_div,mul_div_cancel_left₀ _ hp'.ne']
  rw [eq,Int.fract_add_natCast]
  exact Int.fract_eq_self.mpr ⟨by positivity,(div_lt_one hp').mpr
    (by exact_mod_cast Nat.mod_lt n hp)⟩

def High (p n : ℕ) : Prop := n < p ∨ 1-(1:ℝ)/2 < Int.fract ((n:ℝ)/p)

theorem High.carry {p n : ℕ} (h : High p n) (hp : p.Prime) (hn : p ≤ n) :
    p < n%p + n%p := by
  have f := h.resolve_left (not_lt.mpr hn)
  rw [fract_mod n p hp.pos,lt_div_iff₀ (by exact_mod_cast hp.pos)] at f
  have he : (p:ℝ) < ((n%p:ℕ):ℝ) + ((n%p:ℕ):ℝ) := by linarith
  exact_mod_cast he

theorem High.no_dvd {p n : ℕ} (h : High p (n+1)) (hp : p.Prime) : ¬ p ∣ n+1 := by
  intro hd
  have f := h.carry hp (Nat.le_of_dvd (Nat.succ_pos _) hd)
  rw [Nat.mod_eq_zero_of_dvd hd] at f
  omega

/-- Unconditional arithmetic step. The shifted coordinates exclude all
    denominator primes without a separate count of exceptional factors. -/
theorem joint_dvd {n k p : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : High p n) (h' : High p (n+1))
    (g : High p (k*n)) (g' : High p (k*n+1)) :
    (p ≤ n → p ∣ n.centralBinom ∧ p ∣ catalan n ∧ p ∣ oddMiddle n ∧ p ∣ fuss k n) ∧
    (∀ d : ℕ, 2 ≤ d → p ≤ d*n → p ∣ multi d n) := by
  constructor
  · intro hn
    have h1 := h.carry hp hn
    have h2 := g.carry hp (hn.trans (Nat.le_mul_of_pos_left n hk))
    have hb : p ∣ n.centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
      exact Ratio.carry hp h1.le
    have hc : p ∣ catalan n := by
      have hm := hb
      rw [central_eq] at hm
      exact (hp.dvd_mul.mp hm).resolve_left (h'.no_dvd hp)
    refine ⟨hb,hc,?_,fuss_carry hp (by omega) (g'.no_dvd hp)⟩
    rw [oddMiddle_eq]
    exact dvd_mul_of_dvd_right hc _
  · intro d hd hdn
    rcases lt_or_ge n p with hnp|hnp
    · exact multi_small hp hnp hdn
    exact multi_carry hp hd (h.carry hp hnp).le

def coords (n k : D → ℕ) (t : D × Bool × Bool) : ℕ :=
  (if t.2.1 then k t.1 * n t.1 else n t.1) + (if t.2.2 then 1 else 0)

theorem common_divisors (D : Type) [Fintype D] {q a : ℕ}
    (lower : Lower q a) (cancel : Cancel q a) {α β c : ℝ}
    (ha : 0 < α) (hab : α < β) (hc : 0 < c) :
    ∀ᶠ K : ℝ in atTop, ∀ n k : D → ℕ,
      (∀ i, 0 < k i ∧ ((k i*n i:ℕ):ℝ) ≤ K^c) →
      ∃ S : Finset ℕ, K^α ≤ (S.card:ℝ) ∧ ∀ p ∈ S,
        p.Prime ∧ p % q = a % q ∧ K^α < (p:ℝ) ∧ (p:ℝ) < K^β ∧ ∀ i,
        (p ≤ n i → p ∣ (n i).centralBinom ∧ p ∣ catalan (n i) ∧
          p ∣ oddMiddle (n i) ∧ p ∣ fuss (k i) (n i)) ∧
        (∀ d : ℕ, 2 ≤ d → p ≤ d*n i → p ∣ multi d (n i)) := by
  filter_upwards [flexible (D × Bool × Bool) lower cancel (c+1) ha hab
    (by norm_num : (0:ℝ) < 1/2) (by norm_num),eventually_ge_atTop (2:ℝ)] with K hK h2
  intro n k hn
  have hu (t : D × Bool × Bool) : (coords n k t:ℝ) ≤ K^(c+1) := by
    have hle : coords n k t ≤ k t.1 * n t.1 + 1 := by
      unfold coords
      have := Nat.le_mul_of_pos_left (n t.1) (hn t.1).1
      split <;> split <;> omega
    have hj := Real.one_le_rpow (by linarith : 1 ≤ K) hc.le
    have hreal : (coords n k t:ℝ) ≤ ((k t.1*n t.1:ℕ):ℝ) + 1 := by exact_mod_cast hle
    rw [Real.rpow_add (by linarith : 0 < K),Real.rpow_one]
    nlinarith [(hn t.1).2]
  refine ⟨_,hK (coords n k) hu,?_⟩
  intro p hm
  obtain ⟨_,hp,hq,hl,hh,hf⟩ := Finset.mem_filter.mp hm
  refine ⟨hp,hq,hl,hh,?_⟩
  intro i
  exact joint_dvd hp (hn i).1 (hf (i,false,false)) (hf (i,false,true))
    (hf (i,true,false)) (hf (i,true,true))

/-- The three original sequences, with different indices allowed, in class 3 mod 4. -/
theorem three_sequences (D : Type) [Fintype D] (lower : Lower 4 3) (cancel : Cancel 4 3)
    {α β c : ℝ} (ha : 0 < α) (hab : α < β) (hbc : β ≤ c) :
    ∀ᶠ K : ℝ in atTop, ∀ n : D → ℕ, (∀ i, K^β ≤ (n i:ℝ) ∧ (n i:ℝ) ≤ K^c) →
      ∃ S : Finset ℕ, K^α ≤ (S.card:ℝ) ∧ ∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧
        K^α < (p:ℝ) ∧ (p:ℝ) < K^β ∧ ∀ i, p ∣ (n i).centralBinom ∧
          p ∣ catalan (n i) ∧ p ∣ oddMiddle (n i) := by
  filter_upwards [common_divisors D lower cancel ha hab ((ha.trans hab).trans_le hbc)] with K hK
  intro n hn
  obtain ⟨S,hs,h⟩ := hK n (fun _ => 1) (fun i => ⟨Nat.one_pos,by simpa using (hn i).2⟩)
  refine ⟨S,hs,?_⟩
  intro p hp
  obtain ⟨hp',hq,hl,hh,hf⟩ := h p hp
  refine ⟨hp',hq,hl,hh,?_⟩
  intro i
  have hpn : p ≤ n i := by exact_mod_cast hh.le.trans (hn i).1
  obtain ⟨hb,hc,hd,_⟩ := (hf i).1 hpn
  exact ⟨hb,hc,hd⟩

end CommonPrime
