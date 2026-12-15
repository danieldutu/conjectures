import Upper
namespace Packing

theorem uniqueWords (n : Nat) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    rw [wordsOfLen,List.nodup_append]
    refine ⟨List.pairwise_map.mpr (ih.imp ?_),List.pairwise_map.mpr (ih.imp ?_),?_⟩
    · intro a b h; simp [h]
    · intro a b h; simp [h]
    intro a ha b hb eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    have := congrArg List.reverse eq
    simp at this

theorem distinct {n : Nat} (hn : 7 ≤ n) : (code n).Nodup := by
  rw [code,List.nodup_cons,List.nodup_append]
  refine ⟨?_,List.Nodup.sublist (List.filter_sublist) (uniqueWords n),?_,?_⟩
  · intro h
    rcases List.mem_append.mp h with l|r
    · have := of_decide_eq_true (List.mem_filter.mp l).2
      rw [wsum_replicate_false] at this; omega
    · have := (specials_mem hn r).2.1
      rw [wsum_replicate_false] at this; omega
  · simp [specials]
  · intro a ha b hb eq
    subst b
    have hl := of_decide_eq_true (List.mem_filter.mp ha).2
    have hs := (specials_mem hn hb).2.1
    omega

theorem construction (n : Nat) (hn : 7 ≤ n) :
    Legal n (code n) ∧ (code n).length = q (n+8)-14 := by
  refine ⟨⟨?_,?_⟩,code_length hn⟩
  · intro w hw
    rcases mem_code hn hw with rfl|⟨l,s⟩|⟨l,s,_⟩
    · simp [wsum_replicate_false]
    · exact ⟨l,by omega⟩
    · exact ⟨l,by omega⟩
  · exact (distinct hn).imp_of_mem (fun {x y} hx hy ne => code_packing hn x hx y hy ne)

theorem sizes : ((List.range 9).all fun i =>
    decide ((code (7+i)).length = limit (7+i))) = true := by native_decide

theorem exactFinite (n : Nat) (lo : 7 ≤ n) (hi : n ≤ 15) :
    ∃ C, Legal n C ∧ C.length = q (n+8)-14 ∧ ∀ D, Legal n D → D.length ≤ C.length := by
  have t := List.all_eq_true.mp sizes (n-7) (List.mem_range.mpr (by omega))
  rw [show 7+(n-7) = n by omega] at t
  exact ⟨code n,(construction n lo).1,code_length lo,
    fun D h => (of_decide_eq_true t).symm ▸ upper n lo hi D h⟩

#print axioms construction
#print axioms exactFinite
end Packing
