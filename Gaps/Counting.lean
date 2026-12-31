import Values
import Mathlib.NumberTheory.Harmonic.Bounds
noncomputable section
namespace Ratio.Gap
open Filter Finset Real


lemma row_card (E : ℕ → Finset ℕ) (n : ℕ) : (row E n).card ≤ 3+(E n).card := by
  unfold row
  generalize h : (E n).image (fun k => fuss k n) = s
  have hc : s.card ≤ (E n).card := h ▸ card_image_le
  have h1 := card_insert_le (oddMiddle n) s
  have h2 := card_insert_le (catalan n) (insert (oddMiddle n) s)
  have h3 := card_insert_le n.centralBinom (insert (catalan n) (insert (oddMiddle n) s))
  omega

lemma column_card (N n : ℕ) : (column N n).card ≤ N/n := by
  apply card_image_le.trans
  rw [Nat.card_Icc]; generalize N/n = a; omega

lemma raw_count (T : Finset ℕ) (E : ℕ → Finset ℕ) (y : ℝ) :
    (values T E y).card ≤ T.card+2 +
      ∑ i ∈ range ⌊y⌋₊, (3 + (E (i+1)).card + ⌊y⌋₊/(i+1)) := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_biUnion_le.trans ?_))
  · have := card_insert_le 1 T
    have := card_insert_le 0 (insert 1 T)
    omega
  · exact sum_le_sum fun i _ => (card_union_le _ _).trans
      (Nat.add_le_add (row_card _ _) (column_card _ _))

lemma pairs (y : ℝ) (hy : 1 ≤ y) :
    (∑ i ∈ range ⌊y⌋₊, ((⌊y⌋₊/(i+1) : ℕ):ℝ)) ≤ y*(1+log y) := by
  calc
    _ ≤ ∑ i ∈ range ⌊y⌋₊, (⌊y⌋₊:ℝ) / ((i+1:ℕ):ℝ) := sum_le_sum fun _ _ => Nat.cast_div_le
    _ = (⌊y⌋₊:ℝ) * (harmonic ⌊y⌋₊:ℝ) := by
      simp [harmonic,Finset.mul_sum,div_eq_mul_inv]
    _ ≤ _ := by
      have hl := log_nonneg hy
      exact (mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log y hy)
        (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right
          (Nat.floor_le (by linarith)) (by positivity))

variable {r C : ℝ} {E : ℕ → Finset ℕ}

lemma coarse (T : Finset ℕ) (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, 0 < n → ((E n).card:ℝ) ≤ C*(n:ℝ)^(r-1))
    {y : ℝ} (hy : 1 ≤ y) :
    ((values T E y).card:ℝ) ≤ ((T.card:ℝ)+6+C+log y)*y^r := by
  have hyp : 0 < y := by linarith
  have hys := self_le_rpow_of_one_le hy hr
  have hsum : (∑ i ∈ range ⌊y⌋₊, ((3+(E (i+1)).card:ℕ):ℝ)) ≤ y*(3+C*y^(r-1)) := by
    calc
      _ ≤ ∑ _i ∈ range ⌊y⌋₊, (3+C*y^(r-1)) := by
        apply sum_le_sum
        intro i hi
        have hx : ((i+1:ℕ):ℝ) ≤ y :=
          (Nat.le_floor_iff' (Nat.succ_ne_zero i)).mp (mem_range.mp hi)
        rw [Nat.cast_add,Nat.cast_ofNat]
        exact add_le_add le_rfl ((hc _ (Nat.succ_pos i)).trans (mul_le_mul_of_nonneg_left
          (rpow_le_rpow (by positivity) hx (by linarith)) hC))
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le hyp.le) (by positivity)
  have h := (Nat.cast_le (α := ℝ)).mpr (raw_count T E y)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum] at h
  simp only [Nat.cast_add] at h hsum
  rw [sum_add_distrib] at h
  have hid : y*(3+C*y^(r-1)) = 3*y+C*y^r := by
    rw [Real.rpow_sub hyp,Real.rpow_one]; field_simp
  have hf : (T.card:ℝ)+2 ≤ ((T.card:ℝ)+2)*y^r :=
    le_mul_of_one_le_right (by positivity) (hy.trans hys)
  have hlog := mul_le_mul_of_nonneg_right hys (log_nonneg hy)
  have hpair := pairs y hy
  apply h.trans
  apply (add_le_add hf (add_le_add hsum hpair)).trans
  rw [hid]
  linarith only [hys,hlog]

lemma count (T : Finset ℕ) (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, 0 < n → ((E n).card:ℝ) ≤ C*(n:ℝ)^(r-1))
    (s : ℝ) (hs : r < s) :
    ∀ᶠ y : ℝ in atTop, ((values T E y).card:ℝ) ≤ y^s := by
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop ((T.card:ℝ)+6+C)),log_saving 2 (sub_pos.mpr hs)] with y hy hh hl
  apply (coarse T hr hC hc hy).trans
  calc
    _ ≤ y^(s-r)*y^r := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by linarith : 0 < y),sub_add_cancel]

end Ratio.Gap
