import Quantitative
noncomputable section
namespace Ratio.Gap
open Filter Finset Real


/-- All admissible sums from the first i layers. -/
def sums (V : ℕ → Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | i+1 => image₂ (· + ·) (sums V i) (V i)

lemma zero_mem (V : ℕ → Finset ℕ) (hz : ∀ i, 0 ∈ V i) (i : ℕ) : 0 ∈ sums V i := by
  induction i with
  | zero => simp [sums]
  | succ i ih => exact mem_image₂.mpr ⟨0,ih,0,hz i,rfl⟩

/-- Remove one admissible term at a time. No sorting or distinctness condition. -/
lemma split_terms {h : ℕ} (u : Fin h → ℕ) (V : ℕ → Finset ℕ) :
    ∃ (i : Fin (h+1)) (v : ℕ) (s : Finset (Fin h)), v ∈ sums V i ∧
      (∑ j, u j) = v + ∑ j ∈ s, u j ∧ ∀ j ∈ s, u j ∉ V i := by
  suffices ∀ s : Finset (Fin h), ∀ i v, i + s.card = h → v ∈ sums V i →
      (∑ j, u j) = v + ∑ j ∈ s, u j →
      ∃ (k : Fin (h+1)) (w : ℕ) (t : Finset (Fin h)), w ∈ sums V k ∧
        (∑ j, u j) = w + ∑ j ∈ t, u j ∧ ∀ j ∈ t, u j ∉ V k from
    this univ 0 0 (by simp) (by simp [sums]) (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro i v hi hv he
    by_cases hj : ∃ j ∈ s, u j ∈ V i
    · obtain ⟨j,hjs,hjv⟩ := hj
      refine ih (s.erase j) (erase_ssubset hjs) (i+1) (v+u j) ?_
        (mem_image₂.mpr ⟨v,hv,u j,hjv,rfl⟩) ?_
      · rw [card_erase_of_mem hjs]
        have := card_pos.mpr ⟨j,hjs⟩
        omega
      · rw [he, ← sum_erase_add s u hjs]; ac_rfl
    · exact ⟨⟨i,by omega⟩, v, s, hv, he, fun j hjs hjv => hj ⟨j,hjs,hjv⟩⟩

def marks (U : Finset ℕ) (p H : ℕ) :=
  (U ×ˢ range H).image (fun z => z.1+p*z.2-z.2)

lemma mark_bound (U : Finset ℕ) (p H : ℕ) : (marks U p H).card ≤ U.card * H := by
  apply card_image_le.trans
  rw [card_product,card_range]

lemma mark_hit {U : Finset ℕ} {p H v t w : ℕ} (hv : v ∈ U) (ht : t < H)
    (hp : 0 < p) (hw : p ∣ w) : hits p t (v+w) (marks U p H) := by
  refine ⟨v+p*t-t, mem_image.mpr ⟨(v,t),mem_product.mpr ⟨hv,mem_range.mpr ht⟩,rfl⟩,?_⟩
  have ht' : t ≤ p*t := Nat.le_mul_of_pos_left t hp
  rw [Nat.sub_add_cancel (by omega)]
  exact (Nat.ModEq.refl v).add ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p t)).trans
    (Nat.modEq_zero_iff_dvd.mpr hw).symm)

abbrev Cases (h H : ℕ) (U : Finset ℕ) := Fin H × (Fin h → ↥U)

/-- One progression works for *all* moduli through H. Its step exceeds H. -/
def Grid (A : ℕ → Prop) (h H X L : ℕ) : Prop :=
  ∃ b M : ℕ, H < M ∧ X ≤ b ∧ (∀ q : ℕ, 0 < q → q ≤ H → M.Coprime q) ∧
    ∀ k < H*L, b+M*k+H ≤ 2*X ∧
      ∀ t < H, ∀ u : Fin h → ℕ, (∀ j, A (u j)) → ∀ x y : ℤ,
      (↑(b+M*k+t) : ℤ) ≠ x^2+y^2+↑(∑ j, u j)

def Separated (A : ℕ → Prop) (h H X L q r : ℕ) : Prop :=
  ∃ b M : ℕ, H < M ∧ X ≤ b ∧ ∀ k < L, b+M*k ≡ r [MOD q] ∧ b+M*k+H ≤ 2*X ∧
    ∀ t < H, ∀ u : Fin h → ℕ, (∀ j, A (u j)) → ∀ x y : ℤ,
    (↑(b+M*k+t) : ℤ) ≠ x^2+y^2+↑(∑ j, u j)

lemma Separated.forget {A : ℕ → Prop} {h H X L q r : ℕ}
    (hg : Separated A h H X L q r) : GapsIn A h H X L q r := by
  obtain ⟨b,M,hm,hb,h⟩ := hg
  exact ⟨b,M,by omega,hb,h⟩

lemma Grid.select {A : ℕ → Prop} {h H X L q : ℕ} (hg : Grid A h H X L)
    (hq : 0 < q) (hqh : q ≤ H) (r : ℕ) : Separated A h H X L q r := by
  obtain ⟨b,M,hM,hb,hco,hg⟩ := hg
  obtain ⟨j,hj,hres⟩ := align (by omega : 0<M) hq (hco q hq hqh) b r
  refine ⟨b+M*j,M*q,hM.trans_le (Nat.le_mul_of_pos_right _ hq),by omega,?_⟩
  intro k hk
  have hidx : j+q*k < H*L := by
    have hle := Nat.mul_le_mul hqh (show k+1 ≤ L by omega)
    rw [mul_add, mul_one] at hle
    omega
  have heq : b+M*j+M*q*k = b+M*(j+q*k) := by ring
  refine ⟨?_, heq.symm ▸ (hg _ hidx).1, ?_⟩
  · have hd : q ∣ M*q*k := dvd_mul_of_dvd_left (dvd_mul_left _ _) k
    simpa only [add_zero] using hres.add hd.modEq_zero_nat
  · rw [heq]; exact (hg _ hidx).2

lemma finish {A : ℕ → Prop} {h H X L : ℕ}
    {I C : Type} [Fintype I] [Fintype C] [Nonempty C]
    (p : I → ℕ) (S : I → Finset ℕ) (shift total : C → ℕ)
    (hp : ∀ i, (p i).Prime) (h4 : ∀ i, p i % 4 = 3) (hinj : Function.Injective p)
    (hs : ∀ i, (S i).Nonempty)
    (hcov : ∀ t < H, ∀ u : Fin h → ℕ, (∀ j, A (u j)) → (∑ j, u j) ≤ 2*X →
      ∃ c, shift c = t ∧ total c = ∑ j, u j)
    (hgt : ∀ i, H < p i)
    (hbd : (H*L+1)*(∏ i, (p i)^2) + H ≤ X)
    (hw : ∀ c, ∃ (J : Finset I) (e : ℕ), 0 < e ∧
      (∀ i ∈ J, hits (p i) (shift c) (total c) (S i) ∧ (S i).card ≤ e) ∧
      Real.log (Fintype.card C : ℝ) * (2*e) < (J.card : ℝ)) :
    Grid A h H X L := by
  have hscore : ∀ c, Real.log (Fintype.card C : ℝ) <
      ∑ i, weight (p i) (shift c) (total c) (S i) := by
    intro c
    obtain ⟨J,e,he,hj,hl⟩ := hw c
    exact enough_hits p S _ _ _ J e he hs hj hl
  obtain ⟨b,M,hM,hpos,hb,hg⟩ := finite_gaps A h H X (H*L) p S shift total hp h4 hinj hcov hbd
    (exponential_cover p S shift total hs hscore)
  refine ⟨b,M,?_,hb,?_,hg⟩
  · obtain ⟨c⟩ := (inferInstance : Nonempty C)
    obtain ⟨J,e,_,_,hl⟩ := hw c
    have hj : 0 < (J.card:ℝ) := lt_of_le_of_lt
      (mul_nonneg (log_natCast_nonneg _) (by positivity)) hl
    obtain ⟨i,_⟩ := Finset.card_pos.mp (by exact_mod_cast hj : 0 < J.card)
    have hdiv : p i ∣ M := by
      rw [hM]; exact dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))
        (dvd_prod_of_mem _ (mem_univ i))
    exact (hgt i).trans_le (Nat.le_of_dvd hpos hdiv)
  · intro q hq hqh
    rw [hM,Nat.coprime_prod_left_iff]
    intro i _
    exact Nat.Coprime.pow_left 2 ((hp i).coprime_iff_not_dvd.mpr fun hd =>
      (hqh.trans_lt (hgt i)).not_ge (Nat.le_of_dvd hq hd))

end Ratio.Gap
