import Counting
noncomputable section
namespace Ratio.Gap
open Filter Finset Real


def Divisibility (p n k : ℕ) : Prop :=
  (p ≤ n → p ∣ n.centralBinom ∧ p ∣ catalan n ∧ p ∣ oddMiddle n ∧ p ∣ fuss k n) ∧
  (∀ d : ℕ, 2 ≤ d → p ≤ d*n → p ∣ multi d n)

variable {E : ℕ → Finset ℕ} {A C K : ℝ} {v : ℕ}

lemma param_bound (hA : 0 ≤ A) (hK : 1 < K) (hC : C ≤ K)
    {n k : ℕ} (hn : (n:ℝ) ≤ K^(2:ℝ)) (hk : (k:ℝ) ≤ C*(n:ℝ)^A) :
    ((k*n:ℕ):ℝ) ≤ K^(3+2*A) := by
  have hp := zero_lt_one.trans hK
  have hu := hk.trans (mul_le_mul hC (rpow_le_rpow (by positivity) hn hA)
    (by positivity) hp.le)
  rw [Nat.cast_mul]
  apply (mul_le_mul hu hn (by positivity) (by positivity)).trans
  rw [← Real.rpow_mul hp.le, mul_comm K, ← Real.rpow_add_one hp.ne',
    ← Real.rpow_add hp]
  exact le_of_eq (by ring_nf)

lemma small_index (hA : 0 ≤ A) (hK : 1 < K) {n : ℕ} (hn : (n:ℝ) ≤ K^(2:ℝ)) :
    ((1*n:ℕ):ℝ) ≤ K^(3+2*A) := by
  rw [one_mul]; exact hn.trans (rpow_le_rpow_of_exponent_le hK.le (by linarith))

lemma witness (T : Finset ℕ) (hA : 0 ≤ A) (hK : 1 < K) (hC : C ≤ K)
    (hk : ∀ n : ℕ, 0 < n → ∀ k ∈ E n, 0 < k ∧ (k:ℝ) ≤ C*(n:ℝ)^A)
    (hv : v ∈ values T E (K^(2:ℝ))) :
    ∃ n k : ℕ, (0 < k ∧ ((k*n:ℕ):ℝ) ≤ K^(3+2*A)) ∧
      ∀ (y : ℝ) (p : ℕ), (p:ℝ) < y → v ∉ values T E y → Divisibility p n k → p ∣ v := by
  rcases mem_values.mp hv with ht|⟨n,hn,hu,hl⟩|⟨d,n,hd,hn,hu,rfl⟩
  · exact ⟨0,1,⟨by decide,small_index hA hK (by simp; positivity)⟩,fun _ _ _ hv' _ =>
      (hv' (mem_values.mpr (Or.inl ht))).elim⟩
  · have hpn : ∀ (y : ℝ) (p : ℕ), (p:ℝ) < y → v ∉ values T E y → p ≤ n := by
      intro y p hp hv'
      have hny : y < (n:ℝ) := lt_of_not_ge fun hle =>
        hv' (mem_values.mpr (Or.inr (Or.inl ⟨n,hn,hle,hl⟩)))
      exact_mod_cast (hp.trans hny).le
    rcases hl with ht|⟨k,hke,rfl⟩
    · refine ⟨n,1,⟨by decide,small_index hA hK hu⟩,?_⟩
      intro y p hp hv' hd
      obtain ⟨h1,h2,h3,_⟩ := hd.1 (hpn y p hp hv')
      rcases ht with rfl|rfl|rfl
      · exact h1
      · exact h2
      · exact h3
    · obtain ⟨hk1,hk2⟩ := hk n hn k hke
      exact ⟨n,k,⟨hk1,param_bound hA hK hC hu hk2⟩,fun y p hp hv' hd =>
        (hd.1 (hpn y p hp hv')).2.2.2⟩
  · have hle : (n:ℝ) ≤ K^(2:ℝ) :=
      (show (n:ℝ) ≤ ((d*n:ℕ):ℝ) by exact_mod_cast Nat.le_mul_of_pos_left n (by omega : 0 < d)).trans hu
    refine ⟨n,1,⟨by decide,small_index hA hK hle⟩,?_⟩
    intro y p hp hv' hdiv
    have hny : y < ((d*n:ℕ):ℝ) := lt_of_not_ge fun h =>
      hv' (mem_values.mpr (Or.inr (Or.inr ⟨d,n,hd,hn,h,rfl⟩)))
    exact hdiv.2 d hd (by exact_mod_cast (hp.trans hny).le)

def concrete (T : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, 0 < n → ((E n).card:ℝ) ≤ C*(n:ℝ)^(r-1))
    (hk : ∀ n : ℕ, 0 < n → ∀ k ∈ E n, 0 < k ∧ (k:ℝ) ≤ C*(n:ℝ)^A) :
    Data (family T E) r where
  V := values T E
  zero := fun _ => mem_values.mpr (Or.inl (mem_insert_self _ _))
  count := count T hr hC hc
  cut := cutoff T (fun n hn k hke => (hk n hn k hke).1)
  common := by
    intro h a b ha hab
    filter_upwards [CommonPrime.mixed_unconditional (Fin h) (q := 4) (a := 3)
      (by decide) (by decide) ha hab (show 0 < 3+2*A by linarith),
      eventually_gt_atTop (1:ℝ),eventually_ge_atTop C] with K hm hK hC'
    intro u hu
    choose n k hnk hdiv using fun i => witness T hA hK hC' hk (hu i)
    obtain ⟨S,hS,hp⟩ := hm n k hnk
    refine ⟨S,hS,?_⟩
    intro p hps
    obtain ⟨h1,h2,h3,h4,h5⟩ := hp p hps
    exact ⟨h1,h2,h3,h4,fun i hi => hdiv i _ p h4 hi (h5 i)⟩

end Ratio.Gap
