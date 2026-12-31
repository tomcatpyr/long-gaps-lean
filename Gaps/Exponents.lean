import Layers
import Unconditional
noncomputable section
namespace Ratio.Gap
open Filter Finset Real


open scoped Topology

structure Scale (h : ℕ) (δ η r : ℝ) where
  s : ℝ
  d : ℝ
  hr : 1 ≤ r
  hs : r < s
  hd : 0 < δ
  hδ : δ < d
  last : (s+1)^h*d < η

lemma scale_exists {h : ℕ} {δ η r : ℝ} (hr : 1 ≤ r) (hd : 0 < δ)
    (he : (r+1)^h*δ < η) : Nonempty (Scale h δ η r) := by
  have hc : Continuous (fun t : ℝ => (r+t+1)^h*(δ+t)) := by fun_prop
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, (r+t+1)^h*(δ+t) < η :=
    (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.eventually_lt_const
      (by simpa)
  obtain ⟨t,ht,hpos⟩ := (ht.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  exact ⟨⟨r+t,δ+t,hr,by linarith,hd,by linarith,ht⟩⟩

lemma log_saving (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ K : ℝ in atTop, c * log K < K^b := by
  filter_upwards [((isLittleO_log_rpow_atTop hb).const_mul_left c).bound
    (show (0:ℝ)<1/2 by norm_num),eventually_gt_atTop (0:ℝ)] with K hk hK
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hK b)] at hk
  exact (le_abs_self _).trans_lt (by linarith [Real.rpow_pos_of_pos hK b])

namespace Scale
variable {h : ℕ} {δ η r : ℝ} (z : Scale h δ η r)

def a (i : ℕ) := (z.s+1)^i*z.d
def lo (i : ℕ) := z.a i - (z.d-δ)/2

lemma dp : 0 < z.d := z.hd.trans z.hδ
lemma sp : 1 < z.s := z.hr.trans_lt z.hs
lemma mono : Monotone z.a := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [z.sp] : 1 ≤ z.s+1) hij) z.dp.le
lemma base (i : ℕ) : z.d ≤ z.a i := by simpa [a] using z.mono (Nat.zero_le i)
lemma ap (i : ℕ) : 0 < z.a i := z.dp.trans_le (z.base i)
lemma lp (i : ℕ) : 0 < z.lo i := by unfold lo; linarith [z.base i,z.dp,z.hd]
lemma gap (i : ℕ) : z.lo i < z.a i := by unfold lo; linarith [z.hδ]
lemma step (i : ℕ) : z.a (i+1) = z.a i + z.a i*z.s := by unfold a; rw [pow_succ]; ring
lemma sep {i j : ℕ} (hij : i < j) : z.a i < z.lo j := by
  have hm := z.mono (show i+1 ≤ j from hij)
  rw [z.step] at hm
  unfold lo
  nlinarith [z.sp,z.base i,z.dp,z.hd]
lemma top (i : Fin (h+1)) : z.a i ≤ z.a h := z.mono (Nat.le_of_lt_succ i.isLt)

def piece (V : ℝ → Finset ℕ) (K : ℝ) (i : ℕ) := V (K^z.a i)
lemma sums_bound (V : ℝ → Finset ℕ) {K : ℝ} (hK : 1 < K)
    (hV : ∀ i : Fin (h+1), ((z.piece V K i).card : ℝ) ≤ (K^z.a i)^z.s)
    (i : ℕ) (hi : i ≤ h) :
    ((sums (z.piece V K) i).card:ℝ) ≤ K^(z.a i-z.d) := by
  have Kp := zero_lt_one.trans hK
  induction i with
  | zero => simp [sums,a]
  | succ i ih =>
    have hv := hV ⟨i,by omega⟩
    calc
      _ ≤ ((sums (z.piece V K) i).card : ℝ) * ((z.piece V K i).card:ℝ) := by
        simp only [sums]; exact_mod_cast card_image₂_le _ _ _
      _ ≤ K^(z.a i-z.d) * (K^z.a i)^z.s :=
        mul_le_mul (ih (by omega)) hv (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_mul Kp.le, ← Real.rpow_add Kp,z.step]; ring_nf

def degree := δ + (2*z.s)*(h:ℝ)
lemma count {K : ℝ} (hK : 1 < K) (U : Finset ℕ)
    (hU : (U.card:ℝ) ≤ (K^(2:ℝ))^z.s) (H : ℕ) (hH : (H:ℝ) ≤ K^δ) :
    (Fintype.card (Cases h H U):ℝ) ≤ K^z.degree := by
  have Kp := zero_lt_one.trans hK
  simp only [Cases,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_coe,
    Nat.cast_mul,Nat.cast_pow,degree,Real.rpow_add Kp,Real.rpow_mul_natCast Kp.le,
    Real.rpow_mul Kp.le]
  exact mul_le_mul hH (pow_le_pow_left₀ (by positivity) hU _) (by positivity) (by positivity)

lemma score {K : ℝ} (hK : 1 < K)
    (hsave : (2*z.degree)*log K < K^((z.d-δ)/2))
    {N B H : ℕ} (hN : 0 < N) (hc : (N:ℝ) ≤ K^z.degree)
    (i : ℕ) (hb : (B:ℝ) ≤ K^(z.a i-z.d)) (hH : (H:ℝ) ≤ K^δ) :
    log (N:ℝ) * (2*((B*H:ℕ):ℝ)) < K^z.lo i := by
  have Kp := zero_lt_one.trans hK
  have hn := log_le_log (by positivity) hc
  rw [log_rpow Kp] at hn
  rw [Nat.cast_mul]
  calc
    _ = (2*log (N:ℝ)) * ((B:ℝ)*H) := by ring
    _ ≤ (2*log (N:ℝ)) * (K^(z.a i-z.d)*K^δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hb hH (by positivity) (by positivity))
        (mul_nonneg (by norm_num) (log_natCast_nonneg N))
    _ < K^((z.d-δ)/2)*(K^(z.a i-z.d)*K^δ) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = _ := by rw [← Real.rpow_add Kp, ← Real.rpow_add Kp]; unfold lo; ring_nf
end Scale

end Ratio.Gap
