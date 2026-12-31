import Witnesses

noncomputable section
namespace Ratio
open Filter Finset Real Gap

/-- Extra parameters are arbitrary finite sets at each positive index. -/
theorem mixed_grid (T : Finset ℕ) (E : ℕ → Finset ℕ) {r A C δ η : ℝ}
    (hr : 1 ≤ r) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, 0 < n → ((E n).card:ℝ) ≤ C*(n:ℝ)^(r-1))
    (hk : ∀ n : ℕ, 0 < n → ∀ k ∈ E n, 0 < k ∧ (k:ℝ) ≤ C*(n:ℝ)^A)
    (h : ℕ) (hd : 0 < δ) (hde : (r+1)^h*δ < η) (he : η < 1) :
    ∀ᶠ X : ℕ in atTop, Grid (family T E) h (gapLen δ X) X (starts η X) :=
  Gap.grids (concrete T hr hA hC hc hk) hr h hd hde he

theorem mixed_gaps (T : Finset ℕ) (E : ℕ → Finset ℕ) {r A C δ η : ℝ}
    (hr : 1 ≤ r) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, 0 < n → ((E n).card:ℝ) ≤ C*(n:ℝ)^(r-1))
    (hk : ∀ n : ℕ, 0 < n → ∀ k ∈ E n, 0 < k ∧ (k:ℝ) ≤ C*(n:ℝ)^A)
    (h q : ℕ) (hq : 0 < q) (hd : 0 < δ) (hde : (r+1)^h*δ < η) (he : η < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ,
      GapsIn (family T E) h (gapLen δ X) X (starts η X) q b :=
  Gap.main (concrete T hr hA hC hc hk) hr h q hq hd hde he

theorem GapsIn.restrict {A B : ℕ → Prop} {h H X L q b : ℕ}
    (hg : GapsIn A h H X L q b) (hb : ∀ v, B v → A v) : GapsIn B h H X L q b := by
  obtain ⟨a,M,hm,hx,h⟩ := hg
  exact ⟨a,M,hm,hx,fun k hk => ⟨(h k hk).1,(h k hk).2.1,
    fun t ht u hu => (h k hk).2.2 t ht u (fun j => hb _ (hu j))⟩⟩

/-- Unrestricted d in the multinomial family and finitely many fixed Fuss parameters. -/
theorem fixed_grid (T F : Finset ℕ) (hF : ∀ k ∈ F, 0 < k)
    (h : ℕ) {δ η : ℝ}
    (hd : 0 < δ) (hde : (2:ℝ)^h*δ < η) (he : η < 1) :
    ∀ᶠ X : ℕ in atTop, Grid (family T (fun _ => F)) h (gapLen δ X) X (starts η X) := by
  let C : ℝ := (F.card:ℝ) + (∑ k ∈ F, (k:ℝ))
  refine mixed_grid T _ (r := 1) (A := 0) (C := C) le_rfl le_rfl
    (by unfold C; positivity) ?_ ?_ h hd (by norm_num; exact hde) he
  · intro n _
    simp only [sub_self,rpow_zero,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  · intro n _ k hk
    refine ⟨hF k hk,?_⟩
    rw [rpow_zero,mul_one]
    exact (single_le_sum (f := fun i : ℕ => (i:ℝ)) (fun i _ => Nat.cast_nonneg i) hk).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem fixed_gaps (T F : Finset ℕ) (hF : ∀ k ∈ F, 0 < k)
    (h q : ℕ) (hq : 0 < q) {δ η : ℝ}
    (hd : 0 < δ) (hde : (2:ℝ)^h*δ < η) (he : η < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ,
      GapsIn (family T (fun _ => F)) h (gapLen δ X) X (starts η X) q b := by
  filter_upwards [fixed_grid T F hF h hd hde he,eventually_length hd q] with X hg hq'
  exact fun b => (hg.select hq hq' b).forget

def sunTerms (v : ℕ) := v=0 ∨ ∃ n : ℕ,
  v = (2*n).choose n ∨ v = (2*n).choose n / (n+1) ∨ v = (2*n+1).choose n

lemma sun_subset (T : Finset ℕ) (E : ℕ → Finset ℕ) (v : ℕ)
    (hv : sunTerms v) : family T E v := by
  rcases hv with rfl | ⟨n,hn⟩
  · exact Or.inl (by simp)
  by_cases hp : n=0
  · subst n
    simp at hn
    exact Or.inl (by simp [hn])
  have hc : (2*n).choose n / (n+1) = catalan n := by
    rw [← Nat.centralBinom_eq_two_mul_choose,central_eq,Nat.mul_div_cancel_left _ (by omega)]
  rw [hc] at hn
  exact Or.inr (Or.inl ⟨n,by omega,Or.inl hn⟩)

theorem sun_grid (h : ℕ) {δ η : ℝ}
    (hd : 0 < δ) (hde : (2:ℝ)^h*δ < η) (he : η < 1) :
    ∀ᶠ X : ℕ in atTop, Grid sunTerms h (gapLen δ X) X (starts η X) := by
  filter_upwards [fixed_grid ∅ ∅ (by simp) h hd hde he] with X hg
  obtain ⟨b,M,hm,hb,hc,hg⟩ := hg
  exact ⟨b,M,hm,hb,hc,fun k hk => ⟨(hg k hk).1,
    fun t ht u hu => (hg k hk).2 t ht u (fun j => sun_subset _ _ _ (hu j))⟩⟩

/-- First fix X. Both the modulus q and the target residue b can then be chosen. -/
theorem sun_uniform (h : ℕ) {δ η : ℝ}
    (hd : 0 < δ) (hde : (2:ℝ)^h*δ < η) (he : η < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ gapLen δ X → ∀ b : ℕ,
      Separated sunTerms h (gapLen δ X) X (starts η X) q b := by
  filter_upwards [sun_grid h hd hde he] with X hg
  exact fun _ hq hq' b => hg.select hq hq' b

/-- The same intervals exclude arbitrary mixtures and repetitions of B,C,D,
    with zero padding. The threshold is uniform in the residue b. -/
theorem sun_gaps (h q : ℕ) (hq : 0 < q) {δ η : ℝ}
    (hd : 0 < δ) (hde : (2:ℝ)^h*δ < η) (he : η < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ,
      GapsIn sunTerms h (gapLen δ X) X (starts η X) q b := by
  filter_upwards [fixed_gaps ∅ ∅ (by simp) h q hq hd hde he] with X hg
  exact fun b => (hg b).restrict (sun_subset _ _)

theorem two_terms (q : ℕ) (hq : 0 < q) {δ η : ℝ}
    (hd : 0 < δ) (hde : 4*δ < η) (he : η < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ,
      ∃ a M : ℕ, gapLen δ X < M ∧ X ≤ a ∧ ∀ k < starts η X,
        a+M*k ≡ b [MOD q] ∧ a+M*k+gapLen δ X ≤ 2*X ∧
        ∀ t < gapLen δ X, ∀ u v : ℕ, sunTerms u → sunTerms v → ∀ x y : ℤ,
          (↑(a+M*k+t):ℤ) ≠ x^2+y^2+u+v := by
  filter_upwards [sun_uniform 2 hd (by norm_num; exact hde) he,eventually_length hd q] with X hg hqX
  intro b
  obtain ⟨a,M,hm,hx,h⟩ := hg q hq hqX b
  refine ⟨a,M,hm,hx,?_⟩
  intro k hk
  refine ⟨(h k hk).1,(h k hk).2.1,?_⟩
  intro t ht u v hu hv x y
  have hh := (h k hk).2.2 t ht ![u,v] (by intro j; fin_cases j <;> assumption) x y
  simpa [Fin.sum_univ_two,add_assoc] using hh

#print axioms mixed_grid
#print axioms fixed_grid
#print axioms sun_grid
#print axioms sun_uniform
#print axioms mixed_gaps
#print axioms fixed_gaps
#print axioms sun_gaps
#print axioms two_terms
end Ratio
