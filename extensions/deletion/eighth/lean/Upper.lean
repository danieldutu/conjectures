import Finite
namespace Packing

theorem enumerate (w : Word) : w ∈ wordsOfLen w.length := by
  suffices ∀ u : Word, u.reverse ∈ wordsOfLen u.reverse.length by
    simpa using this w.reverse
  intro u
  induction u with
  | nil => simp [wordsOfLen]
  | cons b t ih =>
    rw [List.reverse_cons,List.length_append,List.length_singleton,wordsOfLen]
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def Legal (n : Nat) (C : List Word) :=
  (∀ w ∈ C, w.length = n ∧ wsum w ≤ n+8) ∧
  C.Pairwise (fun a b => ∀ z ∈ delBall a, z ∉ delBall b)

theorem upper (n : Nat) (lo : 7 ≤ n) (hi : n ≤ 15) (C : List Word) (h : Legal n C) :
    C.length ≤ limit n := by
  have t := List.all_eq_true.mp dataOK (n-7) (List.mem_range.mpr (by omega))
  rw [show 7+(n-7) = n by omega] at t
  simp only [test,Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at t
  let gs := groups n
  let small := gs.take (cut n)
  let rest := gs.drop (cut n)
  have hc : Cliques gs := t.1.1.2
  have sub : ∀ g ∈ small, g ∈ gs := fun _ h => List.mem_of_mem_take h
  have hh : Cliques small := fun g hg => hc g (sub g hg)
  have full : ∀ x, x ∈ rest ++ small ↔ x ∈ gs := by
    intro x
    rw [List.mem_append, or_comm, ← List.mem_append]
    unfold small rest
    rw [List.take_append_drop]
  have cv : Covers (rest ++ small) (C.map (val n)) := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    have mem := enumerate w
    rw [(h.1 w hw).1] at mem
    have ht := t.1.1.1 w mem (h.1 w hw).2
    obtain ⟨g,hg,e⟩ := List.mem_flatten.mp ht
    refine ⟨g.map (val n), (full _).mpr ?_, List.mem_map.mpr ⟨w,e,rfl⟩⟩
    exact List.mem_map.mpr ⟨g,hg,rfl⟩
  have hw : (C.map (val n)).Pairwise free :=
    List.pairwise_map.mpr (h.2.imp fun hab => disjoint hab _)
  have he : Cliques (rest ++ small) := fun g hg => hc g ((full _).mp hg)
  have bound := addGroups rest small (limit n - rest.length)
    (fun _ cov pair => sound hh cov pair t.2) he _ cv hw
  rw [List.length_map,Nat.sub_add_cancel t.1.2] at bound
  exact bound

#print axioms upper
end Packing
