import Growth
noncomputable section
namespace Ratio.Gap
open Filter Finset Real


/-- B, C, D at a common index. -/
def trio (n v : ℕ) := v = n.centralBinom ∨ v = catalan n ∨ v = oddMiddle n

def line (E : ℕ → Finset ℕ) (n v : ℕ) :=
  trio n v ∨ ∃ k ∈ E n, v = fuss k n

/-- T is any fixed set of exceptions. All equal-block coefficients are allowed. -/
def family (T : Finset ℕ) (E : ℕ → Finset ℕ) (v : ℕ) :=
  v ∈ insert 0 (insert 1 T) ∨ (∃ n, 0 < n ∧ line E n v) ∨
    ∃ d n, 2 ≤ d ∧ 0 < n ∧ v = multi d n

def row (E : ℕ → Finset ℕ) (n : ℕ) :=
  insert n.centralBinom (insert (catalan n) (insert (oddMiddle n)
    ((E n).image fun k => fuss k n)))

def column (N n : ℕ) :=
  (Icc 2 (N/n)).image fun d => multi d n

def values (T : Finset ℕ) (E : ℕ → Finset ℕ) (y : ℝ) :=
  insert 0 (insert 1 T) ∪ ((range ⌊y⌋₊).biUnion fun i =>
    row E (i+1) ∪ column ⌊y⌋₊ (i+1))

variable {T : Finset ℕ} {E : ℕ → Finset ℕ} {y : ℝ} {n v d : ℕ}

lemma mem_row : v ∈ row E n ↔ line E n v := by
  simp only [row,mem_insert,mem_image,line,trio,or_assoc]
  simp [eq_comm]

lemma mem_values : v ∈ values T E y ↔
    v ∈ insert 0 (insert 1 T) ∨
    (∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ y ∧ line E n v) ∨
    ∃ d n : ℕ, 2 ≤ d ∧ 0 < n ∧ ((d*n:ℕ):ℝ) ≤ y ∧ v = multi d n := by
  rw [values,mem_union]
  apply or_congr_right
  constructor
  · intro hv
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hv
    have hi' : i+1 ≤ ⌊y⌋₊ := mem_range.mp hi
    rcases mem_union.mp hm with hr|hc
    · exact Or.inl ⟨i+1, by omega, (Nat.le_floor_iff' (by omega)).mp hi',mem_row.mp hr⟩
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
      obtain ⟨hd,hb⟩ := mem_Icc.mp hd
      have hx := (Nat.le_div_iff_mul_le (Nat.succ_pos i)).mp hb
      exact Or.inr ⟨d,i+1,hd,by omega,(Nat.le_floor_iff' (by positivity)).mp hx,rfl⟩
  · rintro (⟨n,hn,hn',hl⟩ | ⟨d,n,hd,hn,hn',rfl⟩)
    · cases n with
      | zero => omega
      | succ i =>
        exact mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.le_floor hn'),mem_union_left _ (mem_row.mpr hl)⟩
    · cases n with
      | zero => omega
      | succ i =>
        have hle := Nat.le_floor hn'
        have hi : i+1 ≤ ⌊y⌋₊ := (Nat.le_mul_of_pos_left _ (by omega : 0 < d)).trans hle
        exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_union_right _
          (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hd,(Nat.le_div_iff_mul_le (Nat.succ_pos i)).mpr hle⟩,rfl⟩)⟩

lemma line_growth (hpos : ∀ n, 0 < n → ∀ k ∈ E n, 0 < k)
    (hn : 0 < n) (hl : line E n v) : 2^n ≤ 2*v := by
  have hm : catalan n ≤ v := by
    rcases hl with (rfl|rfl|rfl)|⟨k,hk,rfl⟩
    · rw [central_eq]; exact Nat.le_mul_of_pos_left _ (by omega)
    · exact le_rfl
    · rw [oddMiddle_eq]; exact Nat.le_mul_of_pos_left _ (by omega)
    · exact cat_le_fuss (hpos n hn k hk) n
  exact (cat_growth n).trans (Nat.mul_le_mul_left _ hm)

lemma cutoff (T : Finset ℕ) (hpos : ∀ n, 0 < n → ∀ k ∈ E n, 0 < k) :
    ∀ᶠ X : ℕ in atTop, ∀ v, family T E v → v ≤ 2*X →
      v ∈ values T E ((log (X:ℝ))^(2:ℝ)) := by
  filter_upwards [index_bound] with X hx
  intro v hv hv'
  rw [mem_values]
  rcases hv with ht|⟨n,hn,hl⟩|⟨d,n,hd,hn,rfl⟩
  · exact Or.inl ht
  · have hg := line_growth hpos hn hl
    have hu := hx n (by omega)
    exact Or.inr (Or.inl ⟨n,hn,by linarith [Nat.cast_nonneg (α := ℝ) n],hl⟩)
  · exact Or.inr (Or.inr ⟨d,n,hd,hn,multi_index hx hd hv',rfl⟩)

end Ratio.Gap
