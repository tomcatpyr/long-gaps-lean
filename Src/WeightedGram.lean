import Row
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

theorem weighted_cs {s : Finset ℕ} (hs : ∀ m ∈ s, 0 < m) (g : ℕ → ℝ) (v : ℕ → ℂ) :
    ‖∑ m ∈ s, (g m:ℂ)*v m‖^2 ≤
      (∑ m ∈ s, |g m|^2/(m:ℝ)) * ∑ m ∈ s, (m:ℝ)*‖v m‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have he : (∑ m ∈ s, ‖(g m:ℂ)*v m‖) =
      ∑ m ∈ s, (|g m|/Real.sqrt m)*(Real.sqrt m*‖v m‖) := by
    apply sum_congr rfl
    intro m hm
    have hp := Real.sqrt_pos_of_pos (by exact_mod_cast hs m hm : (0:ℝ) < m)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  rw [he]
  simpa only [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using
    sum_mul_sq_le_sq_mul_sq s (fun m => |g m|/Real.sqrt m) (fun m => Real.sqrt m*‖v m‖)

def entry (q a : ℕ) (P : ℝ) (w : ℤ) (i m : ℕ) :=
  if m ∈ active q a P i then wave ((w:ℝ)/i/m) else 0
def column (q a : ℕ) (P : ℝ) (w : ℤ) (f : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ longSet P, (f i:ℂ) * entry q a P w i m

theorem weighted_pair (q a : ℕ) (P : ℝ) (w : ℤ) (i j : ℕ) :
    (∑ m ∈ domain P, (m:ℂ)*entry q a P w i m*conj (entry q a P w j m)) =
    pairSum q a P w i j := by
  have he : overlap q a P i j = (domain P).filter (fun m => m ∈ overlap q a P i j) := by
    ext m
    rw [mem_filter]
    exact ⟨fun h => ⟨active_dom (mem_inter.mp h).1,h⟩,And.right⟩
  rw [pairSum,he,sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hi : m ∈ active q a P i <;> by_cases hj : m ∈ active q a P j <;>
    simp [overlap,entry,hi,hj,mul_assoc,wave_diff,phase,sub_div]

theorem expansion (q a : ℕ) (P : ℝ) (w : ℤ) (f : ℕ → ℝ) :
    (↑(∑ m ∈ domain P, (m:ℝ)*‖column q a P w f m‖^2) : ℂ) =
      ∑ i ∈ longSet P, ∑ j ∈ longSet P, (f i:ℂ)*f j*pairSum q a P w i j := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.sq_norm,
    ← Complex.mul_conj,column,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← weighted_pair, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {q : ℕ} {P Z : ℝ} {w : ℤ}
theorem Context.energy (h : Context q P w Z) (a : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ domain P, |f i| ≤ Z) :
    ∑ m ∈ domain P, (m:ℝ)*‖column q a P w f m‖^2 ≤ Z^2*(32*P^2/Z^12)*Z := by
  have hz := h.zpos
  rw [← Complex.norm_of_nonneg (by positivity :
    0 ≤ ∑ m ∈ domain P, (m:ℝ)*‖column q a P w f m‖^2),expansion]
  apply (norm_sum_le _ _).trans
  have hi (i : ℕ) (hm : i ∈ longSet P) :
      ‖∑ j ∈ longSet P, (f i:ℂ)*f j*pairSum q a P w i j‖ ≤
      Z^2*(32*P^2/Z^12)*(i:ℝ)⁻¹ := by
    apply (norm_sum_le _ _).trans
    rw [mul_assoc (Z^2)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.row a hm) (sq_nonneg Z))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hf i (mem_filter.mp hm).1)
      (hf j (mem_filter.mp hj).1) (abs_nonneg _) hz.le) (norm_nonneg _)
  apply (sum_le_sum hi).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
    h.harmonic

theorem Context.bilinear (h : Context q P w Z) (a : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ i ∈ domain P, |f i| ≤ Z) (hg : ∀ i ∈ domain P, |g i| ≤ Z) :
    ‖∑ m ∈ domain P, (g m:ℂ)*column q a P w f m‖ ≤ P/Z := by
  have hz := h.zpos
  have hp := h.pos
  have outer : (∑ m ∈ domain P, |g m|^2/(m:ℝ)) ≤ Z^2 * Z := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h.harmonic (sq_nonneg Z))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro m hm
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hg m hm) _) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  apply (weighted_cs (fun m hm => ((mem_domain hp.le).mp hm).1) g (column q a P w f)).trans
  apply (mul_le_mul outer (h.energy a f hf) (by positivity) (by positivity)).trans
  have h4 : 32 ≤ Z^4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) h.hz 4
    linarith
  field_simp
  linarith

end Osc
end CommonPrime
