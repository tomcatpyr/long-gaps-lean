import Exponents
noncomputable section
namespace Ratio.Gap
open Filter Finset Real


lemma log_scale : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma product_bound {K a η : ℝ} (hK : 1 < K) (ha : 0 < a)
    (hsmall : 8*a*log K < K^(η-a)) {I : Type} [Fintype I]
    (p : I → ℕ) (hp : ∀ i, 0 < p i) (hinj : Function.Injective p)
    (hb : ∀ i, (p i:ℝ) < K^a) :
    ((∏ i, (p i)^2 : ℕ):ℝ) ≤ exp (K^η/2) := by
  have Kp := zero_lt_one.trans hK
  have hcard : (Fintype.card I:ℝ) ≤ 2*K^a := by
    have hsub : univ.image p ⊆ range (⌊K^a⌋₊+1) := by
      intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hb i).le))
    have h := card_le_card hsub
    rw [card_image_of_injective _ hinj,card_univ,card_range] at h
    have hh : (Fintype.card I:ℝ) ≤ (⌊K^a⌋₊:ℝ)+1 := by exact_mod_cast h
    linarith [Nat.floor_le (by positivity : 0 ≤ K^a),one_le_rpow hK.le ha.le]
  have hpos : ∀ i, 0 < (p i:ℝ) := by intro i; exact_mod_cast hp i
  push_cast
  apply (log_le_iff_le_exp (prod_pos fun i _ => pow_pos (hpos i) 2)).mp
  rw [Real.log_prod _ _ (by intro i _; exact (pow_pos (hpos i) 2).ne')]
  calc
    _ ≤ ∑ _i : I, 2*(a*log K) := by
      apply sum_le_sum
      intro i _
      rw [log_pow]
      have hl := log_le_log (hpos i) (hb i).le
      rw [log_rpow Kp] at hl
      norm_num; linarith
    _ = (Fintype.card I:ℝ) * (2*(a*log K)) := by simp
    _ ≤ (2*K^a) * (2*(a*log K)) :=
      mul_le_mul_of_nonneg_right hcard (by have := log_pos hK; positivity)
    _ ≤ K^a * K^(η-a) / 2 := by nlinarith [mul_lt_mul_of_pos_left hsmall (rpow_pos_of_pos Kp a)]
    _ = _ := by rw [← Real.rpow_add Kp,add_sub_cancel]

lemma room {X H L M q : ℕ} {y : ℝ} (hx : 0 < (X:ℝ)) (hy : y ≤ log (X:ℝ))
    (hq : 2*(2*(q:ℝ)+1) ≤ exp (y/2)) (hm : (M:ℝ) ≤ exp (y/2))
    (hl : L = ⌈(X:ℝ)*exp (-y)⌉₊) (hh : (H:ℝ) ≤ (X:ℝ)/2) :
    (q*L+1)*M + H ≤ X := by
  have hu : 1 ≤ (X:ℝ)*exp (-y) := by
    rw [← exp_log hx, ← exp_add, ← exp_zero]
    exact exp_le_exp.mpr (by linarith)
  have hl' : (L:ℝ) ≤ 2*((X:ℝ)*exp (-y)) := by
    rw [hl]; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (X:ℝ)*exp (-y))]
  have hv : (q:ℝ)*L+1 ≤ (2*(q:ℝ)+1)*((X:ℝ)*exp (-y)) := by
    nlinarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α := ℝ) q)]
  have h : ((q:ℝ)*L+1)*M ≤ (X:ℝ)/2 := by
    calc
      _ ≤ ((exp (y/2)/2)*((X:ℝ)*exp (-y)))*exp (y/2) := by
        apply mul_le_mul _ hm (by positivity) (by positivity)
        exact hv.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = (X:ℝ)/2 * (exp (-y)*exp (y/2)*exp (y/2)) := by ring
      _ = _ := by rw [← exp_add, ← exp_add, show -y+y/2+y/2=0 by ring,exp_zero,mul_one]
  exact_mod_cast (show ((q:ℝ)*L+1)*M + H ≤ X by linarith)

lemma enough_room {δ η : ℝ} (hd : 0 < δ) (hde : δ < η) :
    ∀ᶠ K : ℝ in atTop, 2*(2*(⌊K^δ⌋₊:ℝ)+1) ≤ exp (K^η/2) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hde)).eventually (eventually_ge_atTop 12)] with K hK hh
  have hp := zero_lt_one.trans hK
  have hm := mul_le_mul_of_nonneg_left hh (rpow_pos_of_pos hp δ).le
  rw [← Real.rpow_add hp,add_sub_cancel] at hm
  linarith [Real.add_one_le_exp (K^η/2),Nat.floor_le (rpow_pos_of_pos hp δ).le,one_le_rpow hK.le hd.le]

lemma budget {δ η a : ℝ} (ha : 0 < a) (hda : δ ≤ a) (hae : a < η) (he : η < 1)
    (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ (I : Type) [Fintype I] (p : I → ℕ),
      (∀ i, 0 < p i) → Function.Injective p → (∀ i, (p i:ℝ) < (log (X:ℝ))^a) →
      (gapLen δ X*starts η X+1)*(∏ i, (p i)^2) + gapLen δ X ≤ X := by
  filter_upwards [log_scale.eventually (eventually_gt_atTop 1),
    log_scale.eventually (log_saving (8*a) (sub_pos.mpr hae)),
    log_scale.eventually (enough_room hd (hda.trans_lt hae)),
    tendsto_natCast_atTop_atTop.eventually (log_saving 2 (show (0:ℝ)<1 by norm_num)),
    eventually_gt_atTop (0:ℕ)] with X hK hsave hq hlog hx
  intro I inst p hp hinj hb
  have hle : (log (X:ℝ))^η ≤ log (X:ℝ) := by
    simpa using rpow_le_rpow_of_exponent_le hK.le he.le
  refine room (by exact_mod_cast hx) hle (q := gapLen δ X) hq (product_bound hK ha hsave p hp hinj hb) rfl ?_
  rw [Real.rpow_one] at hlog
  have hkp := zero_lt_one.trans hK
  exact (Nat.floor_le (by positivity : 0 ≤ (log (X:ℝ))^δ)).trans
    ((rpow_le_rpow_of_exponent_le hK.le (hda.trans hae.le)).trans (hle.trans (by linarith)))

end Ratio.Gap
