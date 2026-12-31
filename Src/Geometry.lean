import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
open Filter Set UnitAddTorus
open scoped Topology
noncomputable section
namespace CommonPrime
attribute [local instance] Real.fact_zero_lt_one

variable {D : Type} [Fintype D]
abbrev T (D : Type) := UnitAddTorus D

def dot (m : D → ℤ) (x : D → ℝ) : ℝ := ∑ i, (m i : ℝ) * x i

def wave (r : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]
theorem wave_continuous : Continuous wave := by unfold wave; fun_prop

def proj (x : D → ℝ) : T D := fun i => (x i : UnitAddCircle)

theorem char_proj (m : D → ℤ) (x : D → ℝ) :
    mFourier m (proj x) = wave (dot m x) := by
  simp only [mFourier, proj, ContinuousMap.coe_mk, fourier_coe_apply, wave, dot,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_one, div_one,
    Finset.mul_sum, Complex.exp_sum, mul_assoc]

theorem char_translate (m : D → ℤ) (x y : T D) :
    mFourier m (x + y) = mFourier m x * mFourier m y := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, Pi.add_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

def box (D : Type) (ρ : ℝ) : Set (T D) :=
  {z | ∀ i, z i ∈ (fun x : ℝ => (x : UnitAddCircle)) '' Ioo (1-ρ) 1}

theorem box_open (ρ : ℝ) : IsOpen (box D ρ) := by
  unfold box
  simp only [setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  have ho : IsOpen ((fun x : ℝ => (x : UnitAddCircle)) '' Ioo (1-ρ) 1) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  exact ho.preimage (continuous_apply i)

omit [Fintype D] in
theorem mem_box_iff {ρ : ℝ} (hr : ρ ≤ 1) (x : D → ℝ) :
    proj x ∈ box D ρ ↔ ∀ i, 1-ρ < Int.fract (x i) ∧ Int.fract (x i) < 1 := by
  constructor
  · intro h i
    obtain ⟨y,⟨hy,hz⟩,he⟩ := h i
    have ha : y ∈ Ico (0:ℝ) (0+1) := ⟨by linarith, by linarith⟩
    have hb : Int.fract (x i) ∈ Ico (0:ℝ) (0+1) := by
      rw [zero_add]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have ey : y = Int.fract (x i) := (AddCircle.coe_eq_coe_iff_of_mem_Ico ha hb).mp
      (he.trans (AddCircle.coe_fract (x i)).symm)
    exact ey ▸ And.intro hy hz
  · intro h i
    exact ⟨Int.fract (x i), h i, AddCircle.coe_fract _⟩

/-- All slow relations at once, even when there are infinitely many.
    The image of A is finite dimensional. A linear section on that image
    is continuous for the product topology, so the correction tends to 0. -/
theorem positive_kernel {ι : Type} {l : Filter ι} [l.NeBot]
    (L : Set (D → ℤ)) (u : ι → D → ℝ)
    (large : ∀ᶠ j in l, ∀ i, 1 ≤ u j i)
    (slow : ∀ m ∈ L, Tendsto (fun j => dot m (u j)) l (𝓝 0)) :
    ∃ v : D → ℝ, (∀ i, 0 < v i) ∧ ∀ m ∈ L, dot m v = 0 := by
  let A : (D → ℝ) →ₗ[ℝ] (L → ℝ) :=
    { toFun := fun x m => dot m.val x
      map_add' := by intro x y; ext m; simp [dot,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x; ext m
        simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  have hs : LinearMap.range A.rangeRestrict = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective hs
  have hu : Tendsto (fun j => A.rangeRestrict (u j)) l (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro m
    exact slow m.val m.property
  have hg0 : Tendsto (fun j => g (A.rangeRestrict (u j))) l (𝓝 0) := by
    simpa only [Function.comp_def,map_zero] using
      (g.continuous_of_finiteDimensional.tendsto 0).comp hu
  have hsmall : ∀ᶠ j in l, ∀ i, g (A.rangeRestrict (u j)) i < 1 :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp hg0 i).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨j,hj,hj'⟩ := (large.and hsmall).exists
  refine ⟨u j - g (A.rangeRestrict (u j)),fun i => sub_pos.mpr ((hj' i).trans_le (hj i)),?_⟩
  intro m hm
  have he : A (g (A.rangeRestrict (u j))) = A (u j) :=
    congrArg Subtype.val (LinearMap.congr_fun hg (A.rangeRestrict (u j)))
  change A _ ⟨m,hm⟩ = 0
  rw [map_sub,he,sub_self]; rfl

theorem positive_point {L : Set (D → ℤ)} {ρ : ℝ} (hr : 0 < ρ)
    (v : D → ℝ) (hv : ∀ i, 0 < v i) (hz : ∀ m ∈ L, dot m v = 0) :
    ∃ z ∈ box D ρ, ∀ m ∈ L, mFourier m z = 1 := by
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, t * v i < ρ := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun t : ℝ => t * v i) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_id.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).mul_const (v i)
    exact ht.eventually (gt_mem_nhds hr)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h⟩ := (hp.and hs).exists
  change 0 < t at ht
  refine ⟨proj (fun i => -(t*v i)), ?_, ?_⟩
  · intro i
    exact ⟨-(t*v i)+1, ⟨by linarith [h i],by linarith [mul_pos ht (hv i)]⟩,
      AddCircle.coe_add_period 1 _⟩
  · intro m hm
    rw [char_proj, show dot m (fun i => -(t*v i)) = -t * dot m v from ?_, hz m hm,
      mul_zero,wave_zero]
    unfold dot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end CommonPrime
