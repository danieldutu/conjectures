import Scan
namespace Packing.Scan

theorem bitWord {u : Nat} {ds : List Word} {w : Word} :
    w ∈ unpack ds u ↔ ∃ j : Nat, ds[j]? = some w ∧ u.testBit j = true := by
  induction ds generalizing u with
  | nil => simp [unpack]
  | cons a t ih =>
    rw [unpack]
    constructor
    · intro h
      by_cases zero : u.testBit 0
      · rw [if_pos zero,List.mem_cons] at h
        rcases h with rfl|h
        · exact ⟨0,rfl,zero⟩
        obtain ⟨j,hj,b⟩ := (ih.mp h)
        exact ⟨j+1,by simpa using hj,by simpa [Nat.testBit_shiftRight,Nat.add_comm] using b⟩
      rw [if_neg zero] at h
      obtain ⟨j,hj,b⟩ := ih.mp h
      exact ⟨j+1,by simpa using hj,by simpa [Nat.testBit_shiftRight,Nat.add_comm] using b⟩
    · rintro ⟨j,hj,b⟩
      cases j with
      | zero => simp [b,show a = w by simpa using hj]
      | succ j =>
        have e := (ih (u:=u >>> 1)).mpr ⟨j,by simpa using hj,by
          simpa [Nat.testBit_shiftRight,Nat.add_comm] using b⟩
        split <;> simp [e]

theorem testMask (ys ds : List Word) (i : Nat) :
    (mask ys ds).testBit i = true ↔ ∃ w ∈ ys, ds[i]? = some w := by
  induction ds generalizing i with
  | nil => simp [mask]
  | cons a t ih =>
    cases i with
    | zero => by_cases h : a ∈ ys <;> simp [mask,h]
    | succ i =>
      have one : Nat.testBit 1 (i+1) = false := by rw [Nat.testBit_succ]; simp
      simp only [mask,Nat.testBit_or,Nat.testBit_shiftLeft, List.getElem?_cons_succ]
      split <;> simp [one,ih]

theorem unmask {ys ds : List Word} {w : Word} (h : w ∈ unpack ds (mask ys ds)) : w ∈ ys := by
  obtain ⟨i,hi,b⟩ := bitWord.mp h
  obtain ⟨v,hv,e⟩ := (testMask _ _ _).mp b
  rw [hi] at e
  exact Option.some.inj e ▸ hv

theorem reduceMask {ds : List Word} {u k : Nat} {w : Word}
    (h : w ∈ unpack ds (u &&& k)) : w ∈ unpack ds u := by
  obtain ⟨j,hj,b⟩ := bitWord.mp h
  exact bitWord.mpr ⟨j,hj,(Bool.and_eq_true _ _ |>.mp (by rwa [Nat.testBit_and] at b)).1⟩

theorem mergeMask {ds : List Word} {u v : Nat} {w : Word}
    (h : w ∈ unpack ds (u ||| v)) : w ∈ unpack ds u ∨ w ∈ unpack ds v := by
  obtain ⟨j,hj,b⟩ := bitWord.mp h
  rw [Nat.testBit_or,Bool.or_eq_true] at b
  exact b.imp (fun e => bitWord.mpr ⟨j,hj,e⟩) (fun e => bitWord.mpr ⟨j,hj,e⟩)

theorem compatible {ds ys : List Word} {u : Nat}
    (h : ∀ w ∈ unpack ds u, w ∉ ys) : u &&& mask ys ds = 0 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,b⟩ := Nat.exists_testBit_of_ne_zero ne
  rw [Nat.testBit_and,Bool.and_eq_true] at b
  obtain ⟨w,hw,e⟩ := (testMask _ _ _).mp b.2
  exact h w (bitWord.mpr ⟨j,e,b.1⟩) hw

theorem restrictMask {ds extra : List Word} {u v : Nat} (sub : v &&& u = v)
    {w : Word} (h : w ∈ unpack ds v) : w ∈ unpack (ds ++ extra) u := by
  obtain ⟨i,hi,b⟩ := bitWord.mp h
  have lt : i < ds.length := by
    apply Nat.lt_of_not_ge
    intro h
    simp [List.getElem?_eq_none h] at hi
  rw [← sub,Nat.testBit_and,Bool.and_eq_true] at b
  exact bitWord.mpr ⟨i,by rwa [List.getElem?_append_left lt],b.2⟩

theorem keepState {xs : List State} {s : State} (h : s ∈ xs) : s ∈ dedup xs := by
  unfold dedup
  rw [Std.HashSet.mem_toList,Std.HashSet.mem_ofList]
  simpa using h

end Packing.Scan
