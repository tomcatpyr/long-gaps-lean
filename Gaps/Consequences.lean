import SunGaps

noncomputable section
namespace Ratio
open Filter Finset Real Gap

/-- Every fixed length occurs arbitrarily far out, in every residue class. -/
theorem arbitrarily_long (h T N₀ q b : ℕ) (hq : 0 < q) :
    ∃ N : ℕ, N₀ ≤ N ∧ N ≡ b [MOD q] ∧
      ∀ t < T, ∀ u : Fin h → ℕ, (∀ j, sunTerms (u j)) → ∀ x y : ℤ,
        (↑(N+t) : ℤ) ≠ x^2+y^2+↑(∑ j, u j) := by
  let δ : ℝ := 1/(4*2^h)
  have hd : 0 < δ := by unfold δ; positivity
  have hη : (2:ℝ)^h*δ < 1/2 := by unfold δ; field_simp; norm_num
  obtain ⟨X,hg,hT,hX⟩ := ((sun_gaps h q hq hd hη (by norm_num)).and
    ((eventually_length hd T).and (eventually_gt_atTop N₀))).exists
  obtain ⟨a,M,_,ha,hg⟩ := hg b
  have hp : 0 < X := by omega
  have h0 : 0 < starts (1/2) X := by unfold starts; exact Nat.ceil_pos.mpr (by positivity)
  have hs := hg 0 h0
  rw [mul_zero,add_zero] at hs
  exact ⟨a,by omega,hs.1,fun t ht => hs.2.2 t (ht.trans_le hT)⟩

/-- A direct statement in terms of two independent addends; every index may repeat. -/
theorem common_blocks (T N₀ q b : ℕ) (hq : 0 < q) :
    ∃ N : ℕ, N₀ ≤ N ∧ N ≡ b [MOD q] ∧ ∀ t < T, ∀ u v : ℕ,
      sunTerms u → sunTerms v → ∀ x y : ℤ, (↑(N+t):ℤ) ≠ x^2+y^2+u+v := by
  obtain ⟨N,hN,hb,hh⟩ := arbitrarily_long 2 T N₀ q b hq
  refine ⟨N,hN,hb,?_⟩
  intro t ht u v hu hv x y
  have h := hh t ht ![u,v] (by intro j; fin_cases j <;> assumption) x y
  simpa [Fin.sum_univ_two,add_assoc] using h

lemma near_linear {η ε : ℝ} (he : η < 1) (hp : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^(1-ε) ≤ (starts η X:ℝ) := by
  filter_upwards [log_scale.eventually
    ((tendsto_rpow_atTop (sub_pos.mpr he)).eventually (eventually_ge_atTop (1/ε))),
    log_scale.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ)] with X hK hl hx
  have hX : 0 < (X:ℝ) := by positivity
  have h1 := (div_le_iff₀ hp).mp hK
  have h2 := mul_le_mul_of_nonneg_right h1 (rpow_pos_of_pos hl η).le
  rw [one_mul,mul_right_comm,← Real.rpow_add hl,sub_add_cancel,Real.rpow_one] at h2
  apply le_trans _ (Nat.le_ceil ((X:ℝ)*exp (-((log (X:ℝ))^η))))
  rw [Real.rpow_def_of_pos hX]
  nth_rw 2 [← Real.exp_log hX]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

theorem many_blocks (h : ℕ) {δ ε : ℝ} (hd : 0 < δ) (hδ : (2:ℝ)^h*δ < 1) (hp : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ gapLen δ X → ∀ b : ℕ,
      Separated sunTerms h (gapLen δ X) X ⌈(X:ℝ)^(1-ε)⌉₊ q b := by
  obtain ⟨η,hde,he⟩ := exists_between hδ
  filter_upwards [sun_uniform h hd hde he,near_linear he hp] with X hg hl
  intro q hq hq' b
  obtain ⟨a,M,hm,hx,h⟩ := hg q hq hq' b
  exact ⟨a,M,hm,hx,fun k hk => h k (hk.trans_le (Nat.ceil_le.mpr hl))⟩

theorem squares_parameter (h : ℕ) {δ η : ℝ}
    (hd : 0 < δ) (hde : (2:ℝ)^h*δ < η) (he : η < 1) :
    ∀ᶠ X : ℕ in atTop, Grid (family ∅ (fun n => {n^2})) h (gapLen δ X) X (starts η X) := by
  refine mixed_grid _ _ (r := 1) (A := 2) (C := 1)
    le_rfl (by norm_num) (by norm_num) ?_ ?_ h hd (by norm_num; exact hde) he
  · intro n _; simp
  · intro n hn k hk
    rw [mem_singleton] at hk; subst k
    exact ⟨by positivity,by simp⟩

theorem all_parameters_to_n (h : ℕ) {δ η : ℝ}
    (hd : 0 < δ) (hde : (3:ℝ)^h*δ < η) (he : η < 1) :
    ∀ᶠ X : ℕ in atTop, Grid (family ∅ (fun n => Icc 1 n)) h (gapLen δ X) X (starts η X) := by
  refine mixed_grid _ _ (r := 2) (A := 1) (C := 1)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ h hd (by norm_num; exact hde) he
  · intro n _; simp [Nat.card_Icc,show (2:ℝ)-1=1 by norm_num]
  · intro n _ k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    exact ⟨h1,by simpa using h2⟩

#print axioms arbitrarily_long
#print axioms common_blocks
#print axioms many_blocks
#print axioms squares_parameter
#print axioms all_parameters_to_n
end Ratio
