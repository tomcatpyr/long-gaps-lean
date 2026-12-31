import FirstResults
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CommonPrime
namespace Osc

def longSet (P : ℝ) := (domain P).filter fun i => param P < i
def active (q a : ℕ) (P : ℝ) (i : ℕ) :=
  (slice q a P i).filter fun m => param P < m
def overlap (q a : ℕ) (P : ℝ) (i j : ℕ) := active q a P i ∩ active q a P j
def phase (w : ℤ) (i j : ℕ) := (w:ℝ)/i - (w:ℝ)/j
def pairSum (q a : ℕ) (P : ℝ) (w : ℤ) (i j : ℕ) :=
  ∑ m ∈ overlap q a P i j, (m:ℂ)*wave (phase w i j / m)

variable {q a i j m : ℕ} {P Z : ℝ} {w : ℤ}
theorem active_dom (h : m ∈ active q a P i) : m ∈ domain P :=
  (mem_filter.mp (mem_filter.mp h).1).1

theorem large_of_long (hp : 0 < P) (hi : param P < i) : fourthRoot P < (i:ℝ) :=
  (Nat.floor_lt (by unfold fourthRoot; positivity : 0 ≤ fourthRoot P)).mp hi

theorem overlap_portion (q a : ℕ) (hp : 0 < P) (hi : 0 < i) (hj : 0 < j) :
    Portion q (P/i) (overlap q a P i j) := by
  have h₁ := (slice_portion q a hp hi).tail (param P)
  have h₂ := (slice_portion q a hp hj).tail (param P)
  refine ⟨fun _ hm => h₁.1 _ (mem_inter.mp hm).1,?_⟩
  intro x hx y hy z h₃ h₄ he
  exact mem_inter.mpr ⟨h₁.2 x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 z h₃ h₄ he,
    h₂.2 x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 z h₃ h₄ he⟩

theorem overlap_sizes (hp : 0 < P) (hm : m ∈ overlap q a P i j) :
    j ≤ 2*i ∧ i ≤ 2*j ∧ fourthRoot P ≤ 2*(P/i) := by
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hm
  have hi := (mem_slice hp).mp (mem_filter.mp h₁).1
  have hj := (mem_slice hp).mp (mem_filter.mp h₂).1
  have he := (block_iff hp.le).mp hi.1
  have hf := (block_iff hp.le).mp hj.1
  have hm' : (0:ℝ) < m := by
    exact_mod_cast (show 0 < m from ((mem_domain hp.le).mp (active_dom h₁)).1)
  rw [Nat.cast_mul] at he hf
  have hi' : (0:ℝ) < i := by
    exact_mod_cast (show 0 < i from ((mem_domain hp.le).mp (factors hp hi.1).1).1)
  refine ⟨?_,?_,?_⟩
  · have : (j:ℝ) ≤ 2*i := (mul_le_mul_iff_left₀ hm').mp (by linarith)
    exact_mod_cast this
  · have : (i:ℝ) ≤ 2*j := (mul_le_mul_iff_left₀ hm').mp (by linarith)
    exact_mod_cast this
  · apply (large_of_long hp (mem_filter.mp h₁).2).le.trans
    rw [← mul_div_assoc,le_div_iff₀ hi',mul_comm]
    exact he.2

theorem phase_ratio (w : ℤ) (hp : 0 < P) (hi : 0 < i) (hj : 0 < j) :
    |phase w i j|/(P/i) = (|(w:ℝ)|/P) * (|(j:ℝ)-i|/j) := by
  have he : phase w i j = (w:ℝ)*(j-(i:ℝ))/(i*j) := by
    unfold phase
    field_simp
  rw [he,abs_div,abs_mul,abs_of_pos (by positivity : 0 < (i:ℝ)*j)]
  field_simp

theorem pair_trivial (hp : 0 < P) (hi : 0 < i) (hj : 0 < j) :
    ‖pairSum q a P w i j‖ ≤ (2*(P/i))^2 := by
  have hd := (overlap_portion q a hp hi hj).1
  have hs : overlap q a P i j ⊆ Icc 1 ⌊2*(P/i)⌋₊ := by
    intro m hm
    exact mem_Icc.mpr ⟨((mem_domain hp.le).mp (active_dom (mem_inter.mp hm).1)).1,
      Nat.le_floor (hd m hm).2⟩
  have hc : ((overlap q a P i j).card:ℝ) ≤ 2*(P/i) := by
    have hh := card_le_card hs
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => 2*(P/i)) _).trans
  · rw [sum_const,nsmul_eq_mul,pow_two]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  intro m hm
  rw [norm_mul,Complex.norm_natCast,norm_wave,mul_one]
  exact (hd m hm).2

theorem Context.far (h : Context q P w Z) (hi : 0 < i) (hj : 0 < j)
    (hn : (overlap q a P i j).Nonempty)
    (hd : 2*(i:ℝ) < Z^12 * |(j:ℝ)-i|) :
    ‖pairSum q a P w i j‖ ≤ (2*(P/i))^2/Z^12 := by
  obtain ⟨m,hm⟩ := hn
  have hp := h.pos
  have hz := h.zpos
  obtain ⟨h₁,h₂,hl⟩ := overlap_sizes hp hm
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have h₁' : (j:ℝ) ≤ 2*i := by exact_mod_cast h₁
  have h₂' : (i:ℝ) ≤ 2*j := by exact_mod_cast h₂
  have hlo : |(w:ℝ)|/P ≤ Z^12*(|phase w i j|/(P/i)) := by
    rw [phase_ratio w hp hi hj,mul_left_comm]
    apply le_mul_of_one_le_right (by positivity)
    rw [← mul_div_assoc,one_le_div hj']
    exact h₁'.trans hd.le
  have hhi : |phase w i j|/(P/i) ≤ 2*(|(w:ℝ)|/P) := by
    rw [phase_ratio w hp hi hj,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hj').mpr (abs_sub_le_iff.mpr
      ⟨by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)],by linarith⟩)) (by positivity)
  have hs := overlap_portion q a hp hi hj
  have ht := partial_sum (overlap q a P i j) (fun n => wave (phase w i j / n))
    (fun n => (n:ℝ)) (fun _ _ hle => Nat.cast_le.mpr hle) Nat.cast_zero
    (fun n hmem => Nat.le_floor (hs.1 n hmem).2)
    (fun t => h.saving _ _ hl hlo hhi _ (hs.tail t))
  simp only [Complex.ofReal_natCast] at ht
  apply ht.trans
  apply (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ 2*(P/i)))
    (by positivity : 0 ≤ P/i/Z^12)).trans
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg (P/(i:ℝ))]

end Osc
end CommonPrime
