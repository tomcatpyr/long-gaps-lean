import Bands
noncomputable section
namespace Ratio.Gap
open Filter Finset Real


namespace Scale
variable {h : ℕ} {δ η r : ℝ} (z : Scale h δ η r)

include z in
lemma all_grids {A : ℕ → Prop} (D : Data A r) (he : η < 1) :
    ∀ᶠ X : ℕ in atTop, Grid A h (gapLen δ X) X (starts η X) := by
  classical
  have hm : ∀ᶠ K : ℝ in atTop, ∀ i : Fin (h+1), z.Good D.V K 1 i :=
    eventually_all.mpr (z.good D 1)
  have hv : ∀ᶠ K : ℝ in atTop, ∀ i : Fin (h+1),
      ((z.piece D.V K i).card : ℝ) ≤ (K^z.a i)^z.s :=
    eventually_all.mpr fun i => (tendsto_rpow_atTop (z.ap i)).eventually (D.count z.s z.hs)
  filter_upwards [D.cut, log_scale.eventually (eventually_gt_atTop 1),
    log_scale.eventually hm, log_scale.eventually hv,
    log_scale.eventually ((tendsto_rpow_atTop (show (0:ℝ)<2 by norm_num)).eventually
      (D.count z.s z.hs)),
    log_scale.eventually (log_saving (2*z.degree) (show 0 < (z.d-δ)/2 by linarith [z.hδ])),
    budget (z.ap h) (z.hδ.le.trans (z.base h)) z.last he z.hd] with X hcut hK hg hV hU hs hbd
  let K := log (X:ℝ)
  let U := D.V (K^(2:ℝ))
  let V := z.piece D.V K
  let H := gapLen δ X
  let I := z.Ix K 1
  let S := fun x : z.Ix K 1 => marks (sums V x.1) (z.prime x) H
  have hz : ∀ i, 0 ∈ sums V i := zero_mem V (fun i => D.zero _)
  have hH : 0 < H := Nat.floor_pos.mpr (one_le_rpow hK.le z.hd.le)
  have hp : 0 < K := zero_lt_one.trans hK
  have hH' : (H:ℝ) ≤ K^δ := Nat.floor_le (by positivity)
  letI : Nonempty (Cases h H U) := ⟨(⟨0,hH⟩,fun _ => ⟨0,D.zero _⟩)⟩
  refine finish (fun x : z.Ix K 1 => z.prime x) S
    (fun c : Cases h H U => c.1.val) (fun c => ∑ j, (c.2 j).val)
    (fun x => (z.spec x).1) (fun x => (z.spec x).2.1) (z.inj hK) ?_ ?_ ?_ ?_ ?_
  · intro x
    exact ⟨_, mem_image.mpr ⟨(0,0),mem_product.mpr ⟨hz _,mem_range.mpr hH⟩,rfl⟩⟩
  · intro t ht u hu hsum
    have hall : ∀ j, u j ∈ U := fun j => hcut _ (hu j)
      ((single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hsum)
    exact ⟨(⟨t,ht⟩,fun j => ⟨u j,hall j⟩),rfl,rfl⟩
  · intro x
    have hlo : δ ≤ z.lo x.1 := by unfold lo; linarith [z.base x.1,z.hδ]
    exact_mod_cast (hH'.trans (rpow_le_rpow_of_exponent_le hK.le hlo)).trans_lt (z.spec x).2.2.2.1
  · refine hbd I z.prime (fun x => (z.spec x).1.pos) (z.inj hK) ?_
    intro x
    exact (z.spec x).2.2.2.2.trans_le (rpow_le_rpow_of_exponent_le hK.le (z.top x.1))
  · intro c
    let u : Fin h → ℕ := fun j => (c.2 j).val
    obtain ⟨i,v,s,hv',heq,hlarge⟩ := split_terms u V
    obtain ⟨J,hJ,hj⟩ := hg i u (fun j => (c.2 j).property)
    refine ⟨J,(sums V i).card * H,Nat.mul_pos (card_pos.mpr ⟨0,hz i⟩) hH,?_,?_⟩
    · intro x hx
      obtain ⟨hxi,hdiv⟩ := hj x hx
      change hits (z.prime x) c.1.val (∑ j, u j) (marks (sums V x.1) (z.prime x) H) ∧
        (marks (sums V x.1) (z.prime x) H).card ≤ _
      rw [hxi,heq]
      exact ⟨mark_hit hv' c.1.isLt (z.spec x).1.pos
        (Finset.dvd_sum fun j hjs => hdiv j (hlarge j hjs)),mark_bound _ _ _⟩
    · exact (z.score hK hs Fintype.card_pos (z.count hK U hU H hH') i
        (z.sums_bound D.V hK hV i (Nat.le_of_lt_succ i.isLt)) hH').trans_le hJ
end Scale

theorem grids {A : ℕ → Prop} {r δ η : ℝ} (D : Data A r) (hr : 1 ≤ r)
    (h : ℕ) (hd : 0 < δ) (hde : (r+1)^h*δ < η) (he : η < 1) :
    ∀ᶠ X : ℕ in atTop, Grid A h (gapLen δ X) X (starts η X) := by
  obtain ⟨z⟩ := scale_exists hr hd hde
  exact z.all_grids D he

lemma eventually_length {δ : ℝ} (hd : 0 < δ) (q : ℕ) :
    ∀ᶠ X : ℕ in atTop, q ≤ gapLen δ X := by
  filter_upwards [log_scale.eventually
    ((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (q:ℝ)))] with X hx
  exact Nat.le_floor hx

theorem main {A : ℕ → Prop} {r δ η : ℝ} (D : Data A r) (hr : 1 ≤ r)
    (h q : ℕ) (hq : 0 < q) (hd : 0 < δ) (hde : (r+1)^h*δ < η) (he : η < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ, GapsIn A h (gapLen δ X) X (starts η X) q b := by
  filter_upwards [grids D hr h hd hde he,eventually_length hd q] with X hg hq'
  exact fun b => (hg.select hq hq' b).forget

#print axioms main

end Ratio.Gap
