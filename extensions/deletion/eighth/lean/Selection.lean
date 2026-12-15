import Injection
namespace Packing

def Good (n : Nat) (z : Word) : Prop :=
  z.length = n+8 ∧ wsum z = n+8 ∧ 2 ≤ weight (z.take (n+1))

def Sel (n : Nat) (f : Word → Option Word) : Prop :=
  (∀ z x, f z = some x → x.length = n ∧ 2 ≤ weight x ∧
    x ++ List.replicate 7 false ∈ delBall z) ∧
  (∀ z t x y, z ≠ t → f z = some x → f t = some y →
    ∀ u ∈ delBall x, u ∉ delBall y)

def selLink (n : Nat) (z x : Word) : Prop :=
  z.length = n+8 ∧ wsum z = n+8 ∧ x ++ List.replicate 7 false ∈ delBall z

theorem sel_existsLink {n : Nat} {x : Word} (len : x.length = n)
    (h : wsum x ≤ n+8) : ∃ z, selLink n z x := by
  let w := x ++ List.replicate 7 false
  have lw : w.length = n+7 := by simp [w, len]
  have sw : wsum w = wsum x := by
    simp only [w, wsum_append, weight_replicate_false, wsum_replicate_false,
      Nat.mul_zero, Nat.add_zero]
  obtain ⟨p, b, hp, e⟩ := increments w (n+8-wsum x) (by rw [lw]; omega)
  refine ⟨ins p b w, by rw [length_ins hp, lw],
    by rw [wsum_ins hp, sw, e]; omega, ?_⟩
  have hlt : p < (ins p b w).length := by rw [length_ins hp, lw]; omega
  exact List.mem_map.mpr ⟨p, List.mem_range.mpr hlt, undo w p b hp⟩

theorem selLink_parent {n : Nat} {x z : Word} (h : selLink n z x)
    (lx : x.length = n) : Parent n x z := by
  obtain ⟨hzlen, hzsum, hmem⟩ := h
  rw [delBall, List.mem_map] at hmem
  obtain ⟨p, hp, hpe⟩ := hmem
  rw [List.mem_range] at hp
  refine ⟨hzlen, hzsum, min p n, Nat.min_le_right _ _, ?_⟩
  have ht := truncate n p z
  rw [hpe] at ht
  have htake : (x ++ List.replicate 7 false).take n = x := by
    rw [← lx]; exact List.take_left
  rw [htake] at ht
  exact ht.symm

theorem selLink_unique {n : Nat} {x z t : Word}
    (hz : selLink n z x) (ht : selLink n t x) : z = t := by
  obtain ⟨p, b, hp, hze⟩ := exists_ins_of_mem_delBall hz.2.2
  obtain ⟨q, b', hq, hte⟩ := exists_ins_of_mem_delBall ht.2.2
  have hsum := ins_eq_of_wsum_eq hp hq (by rw [← hze, ← hte, hz.2.1, ht.2.1])
  rw [hze, hte]; exact hsum

theorem sel_disjoint {n : Nat} {C : List Word} (h : Legal n C) {x y : Word}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ∀ u ∈ delBall x, u ∉ delBall y := by
  induction C with
  | nil => simp at hx
  | cons a s ih =>
    obtain ⟨hlen, hpair⟩ := h
    rw [List.pairwise_cons] at hpair
    obtain ⟨hhead, htail⟩ := hpair
    have hs : Legal n s :=
      ⟨fun w hw => hlen w (List.mem_cons_of_mem a hw), htail⟩
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact False.elim (hxy rfl)
      · exact hhead y hy
    · rcases hy with rfl | hy
      · intro u hu huy
        exact hhead x hx u huy hu
      · exact ih hs hx hy

open scoped Classical in
noncomputable def sel_fun (n : Nat) (C : List Word) (z : Word) : Option Word :=
  if h : ∃ x, x ∈ C ∧ 2 ≤ weight x ∧ selLink n z x then
    some (Classical.choose h)
  else
    none

theorem sel_fun_spec {n : Nat} {C : List Word} {z x : Word}
    (h : sel_fun n C z = some x) :
    x ∈ C ∧ 2 ≤ weight x ∧ selLink n z x := by
  by_cases hP : ∃ x, x ∈ C ∧ 2 ≤ weight x ∧ selLink n z x
  · have hs := Classical.choose_spec hP
    rw [sel_fun, dif_pos hP] at h
    have he : Classical.choose hP = x := Option.some.inj h
    rwa [he] at hs
  · rw [sel_fun, dif_neg hP] at h
    simp at h

theorem sel_fun_isNone_false {n : Nat} {C : List Word} {z : Word}
    (h : ∃ x, x ∈ C ∧ 2 ≤ weight x ∧ selLink n z x) :
    (sel_fun n C z).isNone = false := by
  rw [sel_fun, dif_pos h]
  rfl

theorem sel_mem_labelsAll {n : Nat} {z : Word}
    (hl : z.length = n+8) (hs : wsum z = n+8) :
    z ∈ (wordsOfLen (n+8)).filter (fun z => decide (wsum z = n+8)) := by
  have mem := enumerate z
  rw [hl] at mem
  exact List.mem_filter.mpr ⟨mem, decide_eq_true hs⟩

theorem sel_filter_length_add {A U : List Word} (hA : A.Nodup)
    (hU : U.Nodup) (hsub : ∀ z ∈ U, z ∈ A) :
    (A.filter (fun z => decide (z ∉ U))).length + U.length = A.length := by
  induction A generalizing U with
  | nil =>
    have h0 : U.length = 0 := by
      cases U with
      | nil => rfl
      | cons a t =>
        have hm := hsub a (by simp)
        simp at hm
    simp [h0]
  | cons a t ih =>
    obtain ⟨hat, htnod⟩ := List.nodup_cons.mp hA
    by_cases ha : a ∈ U
    · have hf : (a :: t).filter (fun z => decide (z ∉ U)) =
          t.filter (fun z => decide (z ∉ U)) := by simp [ha]
      have hsub' : ∀ z ∈ U.erase a, z ∈ t := by
        intro z hz
        have hzU : z ∈ U := List.mem_of_mem_erase hz
        have hzne : z ≠ a := (hU.mem_erase_iff.mp hz).1
        have hzA := hsub z hzU
        rw [List.mem_cons] at hzA
        rcases hzA with e | e
        · exact absurd e hzne
        · exact e
      have hEq : t.filter (fun z => decide (z ∉ U)) =
          t.filter (fun z => decide (z ∉ U.erase a)) := by
        apply filter_congr_mem
        intro y hy
        have hyne : y ≠ a := by
          intro e; subst e; exact hat hy
        by_cases hyU : y ∈ U
        · have hyE : y ∈ U.erase a := (List.mem_erase_of_ne hyne).mpr hyU
          simp [hyU, hyE]
        · have hyE : y ∉ U.erase a :=
            fun hm => hyU (List.mem_of_mem_erase hm)
          simp [hyU, hyE]
      have hU' : (U.erase a).Nodup := List.Nodup.erase a hU
      have ih' := ih htnod hU' hsub'
      rw [hf, hEq]
      simp only [List.length_cons]
      have hpos : 0 < U.length := List.length_pos_of_mem ha
      have herase := List.length_erase_of_mem ha
      omega
    · have hf : (a :: t).filter (fun z => decide (z ∉ U)) =
          a :: t.filter (fun z => decide (z ∉ U)) := by simp [ha]
      have hsub' : ∀ z ∈ U, z ∈ t := by
        intro z hz
        have hzA := hsub z hz
        rw [List.mem_cons] at hzA
        rcases hzA with e | e
        · subst e; exact absurd hz ha
        · exact e
      have ih' := ih htnod hU hsub'
      rw [hf]
      simp only [List.length_cons]
      omega

theorem selection {n : Nat} (hn : 7 ≤ n) (C : List Word) (h : Legal n C)
    (big : q (n+8) < C.length + 14) :
    ∃ f, Sel n f ∧ ∀ L : List Word, L.Nodup → (∀ z ∈ L, Good n z) →
      (L.filter (fun z => (f z).isNone)).length ≤ 7 := by
  refine ⟨sel_fun n C, ⟨?_, ?_⟩, ?_⟩
  · intro z x hf
    obtain ⟨hxC, hxw, hlink⟩ := sel_fun_spec hf
    exact ⟨(h.1 x hxC).1, hxw, hlink.2.2⟩
  · intro z t x y hzt hf1 hf2 u hu
    obtain ⟨hxC, -, hzlink⟩ := sel_fun_spec hf1
    obtain ⟨hyC, -, htlink⟩ := sel_fun_spec hf2
    have hxy : x ≠ y := by
      intro e; subst e; exact hzt (selLink_unique hzlink htlink)
    exact sel_disjoint h hxC hyC hxy u hu
  · intro L hLnod hLgood
    generalize hUdef : L.filter (fun z => (sel_fun n C z).isNone) = U
    have hUnod : U.Nodup := by rw [← hUdef]; exact hLnod.filter _
    have hUgood : ∀ z ∈ U, Good n z := by
      intro z hz
      rw [← hUdef] at hz
      exact hLgood z (List.mem_filter.mp hz).1
    have hAllsub : ∀ z ∈ U,
        z ∈ (wordsOfLen (n+8)).filter (fun z => decide (wsum z = n+8)) :=
      fun z hz => sel_mem_labelsAll (hUgood z hz).1 (hUgood z hz).2.1
    have hAnod :
        ((wordsOfLen (n+8)).filter (fun z => decide (wsum z = n+8))).Nodup :=
      (uniqueWords (n+8)).filter _
    have hlenAdd := sel_filter_length_add hAnod hUnod hAllsub
    have hq : ((wordsOfLen (n+8)).filter
        (fun z => decide (wsum z = n+8))).length = q (n+8) := rfl
    have hbad : ∀ i < 7, exceptional n i ∈
        ((wordsOfLen (n+8)).filter (fun z => decide (wsum z = n+8))).filter
          (fun z => decide (z ∉ U)) := by
      intro i hi
      obtain ⟨hl, hs, -, hw⟩ := exceptional_ok hn hi
      have hnot : exceptional n i ∉ U := by
        intro hm
        have hg := hUgood _ hm
        have hg2 : 2 ≤ weight ((exceptional n i).take (n+1)) := hg.2.2
        omega
      exact List.mem_filter.mpr
        ⟨sel_mem_labelsAll hl hs, by simp [hnot]⟩
    have hcv : ∀ x ∈ C, ((true : Bool) = true ∧ weight x ≤ 1) ∨
        ∃ z ∈ ((wordsOfLen (n+8)).filter
            (fun z => decide (wsum z = n+8))).filter
            (fun z => decide (z ∉ U)),
          Parent n x z ∧ 1 < weight (z.take (n+1)) := by
      intro x hx
      by_cases hxw : weight x ≤ 1
      · exact Or.inl ⟨rfl, hxw⟩
      · have hxw2 : 2 ≤ weight x := by omega
        obtain ⟨z, hzlink⟩ :=
          sel_existsLink (h.1 x hx).1 (h.1 x hx).2
        have hpar : Parent n x z := selLink_parent hzlink (h.1 x hx).1
        have hpref : 1 < weight (z.take (n+1)) := by
          by_cases hle : weight (z.take (n+1)) ≤ 1
          · have hx1 := low hpar hle
            omega
          · omega
        have hznotU : z ∉ U := by
          intro hm
          rw [← hUdef] at hm
          have hnone := (List.mem_filter.mp hm).2
          have hsome := sel_fun_isNone_false
            (⟨x, hx, hxw2, hzlink⟩ :
              ∃ x, x ∈ C ∧ 2 ≤ weight x ∧ selLink n z x)
          rw [hsome] at hnone
          simp at hnone
        have hzlabels : z ∈
            ((wordsOfLen (n+8)).filter
              (fun z => decide (wsum z = n+8))).filter
              (fun z => decide (z ∉ U)) :=
          List.mem_filter.mpr
            ⟨sel_mem_labelsAll hzlink.1 hzlink.2.1, by simp [hznotU]⟩
        exact Or.inr ⟨z, hzlabels, hpar, hpref⟩
    have hpool := poolBound hn C
      (((wordsOfLen (n+8)).filter (fun z => decide (wsum z = n+8))).filter
        (fun z => decide (z ∉ U))) true h hbad hcv
    have hpool1 : C.length + 7 ≤
        (((wordsOfLen (n+8)).filter (fun z => decide (wsum z = n+8))).filter
          (fun z => decide (z ∉ U))).length + 1 := hpool
    omega

#print axioms selection
end Packing
