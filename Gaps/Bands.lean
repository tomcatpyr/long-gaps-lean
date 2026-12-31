import Modulus
noncomputable section
namespace Ratio.Gap
open Filter Finset Real


/-- The only family-specific input to the covering argument. -/
structure Data (A : ℕ → Prop) (r : ℝ) where
  V : ℝ → Finset ℕ
  zero : ∀ y, 0 ∈ V y
  count : ∀ s : ℝ, r < s → ∀ᶠ y : ℝ in atTop, ((V y).card:ℝ) ≤ y^s
  cut : ∀ᶠ X : ℕ in atTop, ∀ v, A v → v ≤ 2*X → v ∈ V ((log (X:ℝ))^(2:ℝ))
  common : ∀ (h : ℕ) (a b : ℝ), 0 < a → a < b →
    ∀ᶠ K : ℝ in atTop, ∀ u : Fin h → ℕ, (∀ j, u j ∈ V (K^(2:ℝ))) →
      ∃ S : Finset ℕ, K^a ≤ (S.card:ℝ) ∧ ∀ p ∈ S,
        Nat.Prime p ∧ p%4=3 ∧ K^a < (p:ℝ) ∧ (p:ℝ) < K^b ∧
        ∀ j, u j ∉ V (K^b) → p ∣ u j

namespace Scale
variable {h : ℕ} {δ η r : ℝ} (z : Scale h δ η r)

def band (K : ℝ) (q : ℕ) (i : Fin (h+1)) :=
  (range (⌊K^z.a i⌋₊+1)).filter fun p => Nat.Prime p ∧ p%4=3 ∧ q<p ∧
    K^z.lo i < (p:ℝ) ∧ (p:ℝ) < K^z.a i

abbrev Ix (K : ℝ) (q : ℕ) := Σ i : Fin (h+1), ↥(z.band K q i)
variable {K : ℝ} {q : ℕ}
def prime (x : z.Ix K q) : ℕ := x.2.val
lemma spec (x : z.Ix K q) :
    Nat.Prime (z.prime x) ∧ z.prime x%4=3 ∧ q<z.prime x ∧
    K^z.lo x.1 < (z.prime x:ℝ) ∧ (z.prime x:ℝ) < K^z.a x.1 :=
  (mem_filter.mp x.2.property).2

lemma ordered (hK : 1 < K) (x y : z.Ix K q) (hxy : x.1 < y.1) :
    z.prime x < z.prime y := by
  have ht := rpow_le_rpow_of_exponent_le hK.le (z.sep (show x.1.val < y.1.val from hxy)).le
  exact_mod_cast (((z.spec x).2.2.2.2.trans_le ht).trans (z.spec y).2.2.2.1)

lemma inj (hK : 1 < K) : Function.Injective (fun x : z.Ix K q => z.prime x) := by
  intro x y he
  have hi : x.1 = y.1 := le_antisymm
    (le_of_not_gt fun hy => (z.ordered hK y x hy).ne he.symm)
    (le_of_not_gt fun hx => (z.ordered hK x y hx).ne he)
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  change i=j at hi
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext he)

lemma cop (hq : 0 < q) :
    (∏ x : z.Ix K q, (z.prime x)^2).Coprime q := by
  apply Nat.coprime_prod_left_iff.mpr
  intro x _
  apply Nat.Coprime.pow_left
  exact (z.spec x).1.coprime_iff_not_dvd.mpr fun hdiv =>
    (z.spec x).2.2.1.not_ge (Nat.le_of_dvd hq hdiv)

def Good (V : ℝ → Finset ℕ) (K : ℝ) (q : ℕ) (i : Fin (h+1)) : Prop :=
  ∀ u : Fin h → ℕ, (∀ j, u j ∈ V (K^(2:ℝ))) →
    ∃ J : Finset (z.Ix K q), K^z.lo i ≤ (J.card:ℝ) ∧
      ∀ x ∈ J, x.1=i ∧ ∀ j, u j ∉ z.piece V K i → z.prime x ∣ u j

lemma good {A : ℕ → Prop} (D : Data A r) (q : ℕ) (i : Fin (h+1)) :
    ∀ᶠ K : ℝ in atTop, z.Good D.V K q i := by
  classical
  filter_upwards [D.common h _ _ (z.lp i) (z.gap i),
    (tendsto_rpow_atTop (z.lp i)).eventually (eventually_gt_atTop (q:ℝ))] with K hs hq
  intro u hu
  obtain ⟨S,hS,hp⟩ := hs u hu
  let J := univ.filter fun x : z.Ix K q => x.1=i ∧ z.prime x ∈ S
  refine ⟨J, ?_, ?_⟩
  · have hsub : S ⊆ J.image z.prime := by
      intro p hps
      obtain ⟨h1,h2,h3,h4,_⟩ := hp p hps
      have hm : p ∈ z.band K q i := mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h4.le)),h1,h2,
          by exact_mod_cast hq.trans h3,h3,h4⟩
      exact mem_image.mpr ⟨⟨i,⟨p,hm⟩⟩,mem_filter.mpr ⟨mem_univ _,rfl,hps⟩,rfl⟩
    exact hS.trans (by exact_mod_cast (card_le_card hsub).trans card_image_le)
  · intro x hx
    obtain ⟨hi,hp'⟩ := (mem_filter.mp hx).2
    exact ⟨hi,(hp _ hp').2.2.2.2⟩
end Scale

end Ratio.Gap
