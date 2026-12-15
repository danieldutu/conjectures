import Data
namespace Pinwheel

theorem at81 : Feasible (boundary 81) := by
  apply mono (cycle_ok (atlas.word 0) (every_spec.mp cycles 0 (by decide)))
  intro i
  exact Nat.le_of_eq (of_decide_eq_true (jobs_spec.mp special i)).1

theorem below81 {d : Vec} (le : ∀ i, d i ≤ boundary 80 i) : ¬ Feasible d := by
  apply exclude (atlas.neg 379) (every_spec.mp ranks 379 (by decide))
  intro i _
  rw [(of_decide_eq_true (jobs_spec.mp special i)).2]
  exact le i

theorem other (g : Nat) (i : Job) (h : i ≠ 6) : boundary g i = boundary 81 i := by
  have cases7 : ∀ j : Job, j ≠ 6 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  rcases cases7 i h with e|e|e|e|e|e <;> subst i <;> rfl

@[simp] theorem last (g : Nat) : boundary g 6 = g := by rfl

theorem exception_or_72 {d : Vec} (sd : Sorted d) (hd : Feasible d) :
    Feasible (clip 72 d) ∨ ∃ g, 81 ≤ g ∧ d = boundary g := by
  by_cases big : 72 ≤ d 6
  · have box : Inside d (fun _ => 1) (fun _ => 81) := by
      intro i _
      obtain ⟨w,hw⟩ := hd
      obtain ⟨k,hk,_⟩ := hw 0 i
      dsimp
      omega
    rcases cover atlas (every_spec.mp cycles) (every_spec.mp ranks) sd hd big _ _ _ _ box tree with ok|eq
    · exact Or.inl ok
    right
    refine ⟨d 6, ?_, ?_⟩
    · apply Classical.byContradiction
      intro h
      apply below81 _ hd
      intro i
      by_cases e : i = 6
      · subst i; rw [last]; omega
      rw [eq i e, other 80 i e]; exact Nat.le_refl _
    · funext i
      by_cases e : i = 6
      · subst i; rfl
      rw [eq i e, other (d 6) i e]
  · left
    apply mono hd
    intro i
    have := sd i 6 ((by decide : ∀ j : Job, j ≤ 6) i)
    unfold clip
    omega

theorem clipped_mono {d : Vec} {k l : Nat} (h : Feasible (clip k d)) (le : k ≤ l) :
    Feasible (clip l d) := mono h fun i => by unfold clip; omega

theorem cap81 {d : Vec} (sd : Sorted d) : Feasible (clip 81 d) ↔ Feasible d := by
  constructor
  · exact fun h => mono h fun i => Nat.min_le_right _ _
  intro h
  rcases exception_or_72 sd h with ok|⟨g,hg,rfl⟩
  · exact clipped_mono ok (by decide)
  apply mono at81
  intro i
  unfold clip
  have small : ∀ j, boundary 81 j ≤ 81 := by decide
  by_cases e : i = 6
  · subst i; rw [last,last]; omega
  rw [other g i e, Nat.min_eq_right (small i)]; exact Nat.le_refl _

theorem loses {k g : Nat} (hk : k < 81) (hg : 81 ≤ g) :
    Feasible (boundary g) ∧ ¬ Feasible (clip k (boundary g)) := by
  constructor
  · apply mono at81
    intro i
    by_cases e : i = 6
    · subst i; exact hg
    rw [other g i e]; exact Nat.le_refl _
  apply below81
  intro i
  unfold clip
  by_cases e : i = 6
  · subst i; rw [last,last]; omega
  rw [other g i e, other 80 i e]
  exact Nat.min_le_right _ _

theorem exceptions {d : Vec} (sd : Sorted d) {k : Nat} (lo : 72 ≤ k) (hi : k < 81) :
    (Feasible d ∧ ¬ Feasible (clip k d)) ↔ ∃ g, 81 ≤ g ∧ d = boundary g := by
  constructor
  · rintro ⟨h,no⟩
    exact (exception_or_72 sd h).resolve_left fun yes => no (clipped_mono yes lo)
  · rintro ⟨g,hg,rfl⟩
    exact loses hi hg

theorem sharp (k : Nat) :
    (∀ d, Sorted d → Feasible d → Feasible (clip k d)) ↔ 81 ≤ k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro lt
    exact (loses (by omega : k < 81) (Nat.le_refl 81)).2
      (h _ (by unfold Sorted; decide) at81)
  · exact fun le _ sd hd => clipped_mono ((cap81 sd).mpr hd) le

#print axioms sharp
#print axioms exceptions
end Pinwheel

namespace Pinwheel

def Permutes (p : Job → Job) : Prop :=
  ∃ u : Job → Job, (∀ i, u (p i) = i) ∧ (∀ i, p (u i) = i)

theorem relabel {p : Job → Job} (hp : Permutes p) (d : Vec) :
    Feasible (d ∘ p) ↔ Feasible d := by
  obtain ⟨u,l,r⟩ := hp
  constructor
  · rintro ⟨w,h⟩
    refine ⟨p ∘ w, fun t i => ?_⟩
    obtain ⟨k,hk,eq⟩ := h t (u i)
    simp only [Function.comp_apply,r] at hk
    exact ⟨k,hk,by simp [eq,r]⟩
  · rintro ⟨w,h⟩
    refine ⟨u ∘ w, fun t i => ?_⟩
    obtain ⟨k,hk,eq⟩ := h t (p i)
    exact ⟨k,hk,by simp [eq,l]⟩

theorem order (d : Vec) : ∃ p, Permutes p ∧ Sorted (d ∘ p) := by
  let cmp := fun i j : Job => decide (d i ≤ d j)
  let xs := (List.finRange 7).mergeSort cmp
  have pm : xs.Perm (List.finRange 7) := List.mergeSort_perm _ _
  have len : xs.length = 7 := pm.length_eq.trans (by decide)
  let p : Job → Job := fun i => xs[i.val]'(by rw [len]; exact i.isLt)
  have ne := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp
    (pm.nodup_iff.mpr (by decide)))
  have inj (i j : Job) (e : p i = p j) : i = j := by
    apply Fin.ext
    have a : i.val < xs.length := by rw [len]; exact i.isLt
    have b : j.val < xs.length := by rw [len]; exact j.isLt
    have h1 : ¬ i.val < j.val := fun h => ne _ _ a b h e
    have h2 : ¬ j.val < i.val := fun h => ne _ _ b a h e.symm
    omega
  have onto (i : Job) : ∃ j, p j = i := by
    have mem : i ∈ xs := pm.mem_iff.mpr ((by decide : ∀ j : Job, j ∈ List.finRange 7) i)
    obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
    exact ⟨⟨k,by omega⟩,eq⟩
  let u := fun i => Classical.choose (onto i)
  have hu : ∀ i, p (u i) = i := fun i => Classical.choose_spec (onto i)
  refine ⟨p, ⟨u, fun i => inj _ _ (hu _),hu⟩, ?_⟩
  have sorted : xs.Pairwise (fun i j => cmp i j = true) :=
    List.sorted_mergeSort (le := cmp) (by simp [cmp]; intros; omega)
      (by simp [cmp]; intros; omega) _
  intro i j le
  by_cases e : i = j
  · subst i; exact Nat.le_refl _
  have lt : i.val < j.val := Nat.lt_of_le_of_ne le (fun h => e (Fin.ext h))
  exact of_decide_eq_true (List.pairwise_iff_getElem.mp sorted i.val j.val
    (by omega) (by omega) lt)

theorem universal (k : Nat) :
    (∀ d, Feasible (clip k d) ↔ Feasible d) ↔ 81 ≤ k := by
  constructor
  · exact fun h => (sharp k).mp fun d _ => (h d).mpr
  intro le d
  obtain ⟨p,hp,sd⟩ := order d
  exact ⟨fun h => mono h fun i => Nat.min_le_right _ _, fun h =>
    (relabel hp (clip k d)).mp ((sharp k).mpr le _ sd ((relabel hp d).mpr h))⟩

theorem unique_family (d : Vec) {k : Nat} (lo : 72 ≤ k) (hi : k < 81) :
    (Feasible d ∧ ¬ Feasible (clip k d)) ↔
      ∃ (p : Job → Job) (g : Nat), Permutes p ∧ 81 ≤ g ∧ d ∘ p = boundary g := by
  constructor
  · rintro ⟨h,no⟩
    obtain ⟨p,hp,sd⟩ := order d
    obtain ⟨g,hg,e⟩ := (exceptions sd lo hi).mp
      ⟨(relabel hp d).mpr h, fun c => no ((relabel hp (clip k d)).mp c)⟩
    exact ⟨p,g,hp,hg,e⟩
  · rintro ⟨p,g,hp,hg,e⟩
    have h := loses hi hg
    rw [← e] at h
    exact ⟨(relabel hp d).mp h.1,fun c => h.2 ((relabel hp (clip k d)).mpr c)⟩

#print axioms universal
#print axioms unique_family
end Pinwheel
