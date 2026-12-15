import Bounds
namespace Packing

theorem increments (w : Word) (k : Nat) (hk : k ≤ w.length+1) :
    ∃ p b, p ≤ w.length ∧ inc p b w = k := by
  induction w generalizing k with
  | nil =>
    simp at hk
    exact ⟨0,decide (k=1),Nat.le_refl _,by simp [inc,weight]; split <;> omega⟩
  | cons a t ih =>
    simp only [List.length_cons] at hk ⊢
    have le := weight_le_length t
    cases a with
    | false =>
      by_cases h : k = weight t+1
      · exact ⟨0,true,by omega,by simp [inc,weight]; omega⟩
      by_cases low : k ≤ weight t
      · obtain ⟨p,b,hp,e⟩ := ih k (by omega)
        cases b with
        | false => exact ⟨p+1,false,by omega,by simpa [inc] using e⟩
        | true =>
          have := weight_le_length (t.take p)
          have eq := weight_append (t.take p) (t.drop p)
          rw [List.take_append_drop] at eq
          simp [inc] at e
          rw [List.length_take] at this
          omega
      obtain ⟨p,b,hp,e⟩ := ih (k-1) (by omega)
      have hd := weight_append (t.take p) (t.drop p)
      rw [List.take_append_drop] at hd
      cases b
      · simp [inc] at e; omega
      · exact ⟨p+1,true,by omega,by simp [inc] at *; omega⟩
    | true =>
      by_cases h : k = weight t+1
      · exact ⟨0,false,by omega,by simp [inc,weight]; omega⟩
      by_cases low : k ≤ weight t
      · obtain ⟨p,b,hp,e⟩ := ih k (by omega)
        cases b with
        | false => exact ⟨p+1,false,by omega,by simpa [inc] using e⟩
        | true =>
          have := weight_le_length (t.take p)
          have eq := weight_append (t.take p) (t.drop p)
          rw [List.take_append_drop] at eq
          simp [inc] at e
          rw [List.length_take] at this
          omega
      obtain ⟨p,b,hp,e⟩ := ih (k-1) (by omega)
      have hd := weight_append (t.take p) (t.drop p)
      rw [List.take_append_drop] at hd
      cases b
      · simp [inc] at e; omega
      · exact ⟨p+1,true,by omega,by simp [inc] at *; omega⟩

theorem undo (w : Word) (p : Nat) (b : Bool) (hp : p ≤ w.length) :
    del p (ins p b w) = w := by
  induction w generalizing p with
  | nil => simp at hp; simp [hp,ins,del]
  | cons a t ih =>
    cases p with
    | zero => rfl
    | succ p => simp [ins,del,ih p (by simp at hp; omega)]

theorem commute (w : Word) (i j : Nat) (lt : i < j) :
    del i (del j w) = del (j-1) (del i w) := by
  induction w generalizing i j with
  | nil => simp [del]
  | cons a t ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => rfl
      | succ i =>
        cases j with
        | zero => omega
        | succ j => simp [del,ih i (j+1) (by omega)]

theorem truncate (n p : Nat) (w : Word) :
    (del p w).take n = del (min p n) (w.take (n+1)) := by
  induction n generalizing p w with
  | zero => cases w <;> simp [del]
  | succ n ih =>
    cases w with
    | nil => simp [del]
    | cons a t =>
      cases p with
      | zero => simp [del]
      | succ p =>
        rw [show min (p+1) (n+1) = min p n + 1 by omega]
        simp [del,ih]

def Parent (n : Nat) (x z : Word) :=
  z.length = n+8 ∧ wsum z = n+8 ∧ ∃ i ≤ n, del i (z.take (n+1)) = x

theorem existsParent {n : Nat} {x : Word} (len : x.length = n) (h : wsum x ≤ n+8) :
    ∃ z, Parent n x z := by
  let w := x ++ List.replicate 7 false
  have lw : w.length = n+7 := by simp [w,len]
  have sw : wsum w = wsum x := by simp only [w,wsum_append,weight_replicate_false,wsum_replicate_false,Nat.mul_zero,Nat.add_zero]
  obtain ⟨p,b,hp,e⟩ := increments w (n+8-wsum x) (by omega)
  refine ⟨ins p b w, by rw [length_ins hp,lw],by rw [wsum_ins hp,sw,e]; omega,
    min p n, Nat.min_le_right _ _, ?_⟩
  rw [← truncate,undo _ _ _ hp]
  simp [w,← len]

theorem shared {n : Nat} (hn : 0 < n) {x y z : Word}
    (a : Parent n x z) (b : Parent n y z) (lx : x.length = n) (ly : y.length = n) :
    ∃ u ∈ delBall x, u ∈ delBall y := by
  obtain ⟨i,hi,e⟩ := a.2.2
  obtain ⟨j,hj,f⟩ := b.2.2
  by_cases lt : i < j
  · have eq := commute (z.take (n+1)) i j lt
    rw [e,f] at eq
    exact ⟨del i y,List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),eq.symm⟩,
      List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩⟩
  by_cases gt : j < i
  · have eq := commute (z.take (n+1)) j i gt
    rw [e,f] at eq
    exact ⟨del j x,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩,
      List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),eq.symm⟩⟩
  have : i = j := by omega
  subst j
  rw [e] at f
  subst y
  have h : del 0 x ∈ delBall x := List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩
  exact ⟨_,h,h⟩


def single (n i : Nat) : Word :=
  if i = 0 then List.replicate n false
  else List.replicate (i-1) false ++ [true] ++ List.replicate (n-i) false

theorem single_ok {n i : Nat} (h : i ≤ n) :
    (single n i).length = n ∧ wsum (single n i) = i ∧ weight (single n i) ≤ 1 := by
  unfold single
  split
  · simp [*,wsum_replicate_false,weight_replicate_false]
  · simp [wsum_append,weight_append,wsum_replicate_false,weight_replicate_false,weight,wsum]
    omega

def exceptional (n i : Nat) := single (n+1) i ++ single 7 (7-i)

theorem exceptional_ok {n i : Nat} (hn : 7 ≤ n) (hi : i < 7) :
    (exceptional n i).length = n+8 ∧ wsum (exceptional n i) = n+8 ∧
    wsum ((exceptional n i).take (n+1)) = i ∧
    weight ((exceptional n i).take (n+1)) ≤ 1 := by
  obtain ⟨hl,hs,hw⟩ := single_ok (n:=n+1) (i:=i) (by omega)
  obtain ⟨al,asum,_⟩ := single_ok (n:=7) (i:=7-i) (by omega)
  have aw : weight (single 7 (7-i)) = 1 := by
    have chk : ∀ j : Fin 7, weight (single 7 (7-j.val)) = 1 := by decide
    exact chk ⟨i,hi⟩
  have t : (exceptional n i).take (n+1) = single (n+1) i := by
    have e : (exceptional n i).take (single (n+1) i).length = single (n+1) i := List.take_left
    rwa [hl] at e
  rw [t]
  unfold exceptional
  rw [List.length_append,wsum_append,hl,al,hs,asum,aw,Nat.mul_one]
  omega

theorem zero_hit (x : Word) (pos : 0 < x.length) (h : weight x ≤ 1) :
    List.replicate (x.length-1) false ∈ delBall x := by
  induction x with
  | nil => contradiction
  | cons a t ih =>
    by_cases hz : weight t = 0
    · have eq : t = List.replicate t.length false := by
        exact (List.eq_replicate_iff.mpr ⟨rfl,weight_eq_zero_all_false hz⟩)
      exact List.mem_map.mpr ⟨0,List.mem_range.mpr pos,by simpa [del] using eq⟩
    have pt : 0 < t.length := by have := weight_le_length t; omega
    have ea : a = false := by cases a <;> simp [weight] at h ⊢; omega
    subst a
    simp [weight] at h
    obtain ⟨p,hp,e⟩ := List.mem_map.mp (ih pt h)
    refine List.mem_map.mpr ⟨p+1,List.mem_range.mpr (by simp at hp ⊢; omega),?_⟩
    rw [del,e,List.length_cons,Nat.add_sub_cancel]
    exact (List.replicate_succ (n := t.length-1) (a := false) ▸ by
      rw [Nat.sub_add_cancel pt])

theorem low {n : Nat} {x z : Word} (p : Parent n x z)
    (h : weight (z.take (n+1)) ≤ 1) : weight x ≤ 1 := by
  obtain ⟨i,_,e⟩ := p.2.2
  rw [← e]
  suffices ∀ (w : Word) j, weight (del j w) ≤ weight w from
    Nat.le_trans (this _ _) h
  intro w
  induction w with
  | nil => intro j; simp [del]
  | cons a t ih =>
    intro j
    cases j with
    | zero => simp [del,weight]
    | succ j => simp only [del,weight]; exact Nat.add_le_add_left (ih j) _


theorem poolBound {n : Nat} (hn : 7 ≤ n) (C labels : List Word) (spare : Bool)
    (legal : Legal n C)
    (bad : ∀ i < 7, exceptional n i ∈ labels)
    (cv : ∀ x ∈ C, (spare = true ∧ weight x ≤ 1) ∨
      ∃ z ∈ labels, Parent n x z ∧ 1 < weight (z.take (n+1))) :
    C.length + 7 ≤ labels.length + spare.toNat := by
  induction C generalizing labels spare with
  | nil =>
    have hlen : ∀ k ≤ 7, ∀ ls : List Word, (∀ i < k, exceptional n i ∈ ls) → k ≤ ls.length := by
      intro k
      induction k with
      | zero => intros; omega
      | succ k ih =>
        intro hk ls hall
        have h := hall k (by omega)
        have aux := ih (by omega) (ls.erase (exceptional n k)) (by
          intro i hi
          apply (List.mem_erase_of_ne _).mpr (hall i (by omega))
          intro eq
          have a := (exceptional_ok hn (by omega : i < 7)).2.2.1
          rw [eq,(exceptional_ok hn (by omega : k < 7)).2.2.1] at a
          omega)
        rw [List.length_erase_of_mem h] at aux
        have := List.length_pos_of_mem h
        omega
    have := hlen 7 (by omega) labels bad
    simp only [List.length_nil]; omega
  | cons x xs ih =>
    obtain ⟨len,sep⟩ := legal
    have lx := (len x (by simp)).1
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp sep
    have rest : Legal n xs := ⟨fun y hy => len y (by simp [hy]),tail⟩
    rw [List.length_cons]
    rcases cv x (by simp) with ⟨rfl,lxw⟩ | ⟨z,hz,px,high⟩
    · have h := ih labels false rest bad (by
        intro y hy
        rcases cv y (by simp [hy]) with lowY|py
        · have ly := (rest.1 y hy).1
          have a := zero_hit x (by omega) lxw
          have b := zero_hit y (by omega) lowY.2
          rw [lx] at a; rw [ly] at b
          exact False.elim (apart y hy _ a b)
        exact Or.inr py)
      simp at h ⊢; omega
    · have b : ∀ i < 7, exceptional n i ∈ labels.erase z := by
        intro i hi
        apply (List.mem_erase_of_ne _).mpr (bad i hi)
        intro e
        have t := (exceptional_ok hn hi).2.2.2
        rw [e] at t
        omega
      have h := ih (labels.erase z) spare rest b (by
        intro y hy
        rcases cv y (by simp [hy]) with lowY|⟨u,hu,py,highY⟩
        · exact Or.inl lowY
        have ne : u ≠ z := by
          intro e; subst u
          obtain ⟨v,vx,vy⟩ := shared (by omega) px py lx (rest.1 y hy).1
          exact apart y hy v vx vy
        exact Or.inr ⟨u,(List.mem_erase_of_ne ne).mpr hu,py,highY⟩)
      rw [List.length_erase_of_mem hz] at h
      have := List.length_pos_of_mem hz
      omega

theorem upperAll (n : Nat) (hn : 7 ≤ n) (C : List Word) (h : Legal n C) :
    C.length + 6 ≤ q (n+8) := by
  let labels := (wordsOfLen (n+8)).filter fun z => decide (wsum z = n+8)
  have incl (z : Word) (l : z.length = n+8) (s : wsum z = n+8) : z ∈ labels := by
    have mem := enumerate z
    rw [l] at mem
    exact List.mem_filter.mpr ⟨mem,decide_eq_true s⟩
  have b := poolBound hn C labels true h (by
    intro i hi
    have ok := exceptional_ok hn hi
    exact incl _ ok.1 ok.2.1) (by
    intro x hx
    obtain ⟨z,p⟩ := existsParent (h.1 x hx).1 (h.1 x hx).2
    by_cases small : weight (z.take (n+1)) ≤ 1
    · exact Or.inl ⟨rfl,low p small⟩
    exact Or.inr ⟨z,incl _ p.1 p.2.1,p,by omega⟩)
  change C.length + 6 ≤ labels.length
  simp at b; omega

#print axioms upperAll
end Packing
